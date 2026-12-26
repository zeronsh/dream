use bytemuck::{Pod, Zeroable, bytes_of, cast_slice};
use frames::{Card, first, number, stored};
use std::time::Instant;
use wgpu::*;

type V = [f32; 3];

#[repr(C)]
#[derive(Clone, Copy, Pod, Zeroable)]
struct Object { at: V, size: f32, speed: V, color: u32 }

#[repr(C)]
#[derive(Clone, Copy, Pod, Zeroable)]
struct Moved { eye: [[f32; 4]; 3], sides: [f32; 4], sun: [[f32; 4]; 2], step: f32, far: f32, shade: f32, count: u32 }

#[repr(C)]
#[derive(Clone, Copy, Pod, Zeroable)]
struct Drawn { eye: [[f32; 4]; 3], lens: [f32; 4], sun: [[f32; 4]; 3], down: V, texel: f32 }

const DEEP: TextureFormat = TextureFormat::Depth32Float;
const SHADES: u32 = 2048;
const FAR: f32 = 400.0;
const WIDE: f32 = 60.0;

fn dot(a: V, b: V) -> f32 { a[0] * b[0] + a[1] * b[1] + a[2] * b[2] }
fn cross(a: V, b: V) -> V { [a[1] * b[2] - a[2] * b[1], a[2] * b[0] - a[0] * b[2], a[0] * b[1] - a[1] * b[0]] }
fn unit(a: V) -> V { a.map(|x| x / dot(a, a).sqrt()) }
fn row(axis: V, from: V, by: f32, shift: f32) -> [f32; 4] { [axis[0] * by, axis[1] * by, axis[2] * by, shift - dot(axis, from) * by] }

fn balls(corners: &mut Vec<[f32; 4]>, indices: &mut Vec<u32>, n: u32) -> [u32; 2] {
    let first = indices.len() as u32;
    for face in 0..8u32 {
        let sign = |bit: u32| if face & bit != 0 { -1.0 } else { 1.0 };
        let start = corners.len() as u32;
        for i in 0..=n {
            for j in 0..=n - i {
                let p = unit([i as f32 * sign(1), j as f32 * sign(2), (n - i - j) as f32 * sign(4)]);
                corners.push([p[0], p[1], p[2], 0.0]);
            }
        }
        let turns = (face ^ face >> 1 ^ face >> 2) & 1 == 1;
        for i in 0..n {
            for j in 0..n - i {
                let (row, next) = (start + i * (2 * n + 3 - i) / 2, start + (i + 1) * (2 * n + 2 - i) / 2);
                let (a, b, c, d) = (row + j, next + j, row + j + 1, next + j + 1);
                indices.extend(if turns { [a, c, b] } else { [a, b, c] });
                if j + 1 < n - i {
                    indices.extend(if turns { [b, c, d] } else { [b, d, c] });
                }
            }
        }
    }
    [first, indices.len() as u32 - first]
}

fn next(seed: &mut u32) -> f32 {
    *seed ^= *seed << 13;
    *seed ^= *seed >> 17;
    *seed ^= *seed << 5;
    (*seed >> 8) as f32 / 16777216.0
}

fn main() {
    let (count, width, height, frames) = (number(1, 100000), number(2, 1920), number(3, 1080), number(4, 600));
    let begun = Instant::now();
    let Some(mut card) = Card::open(Features::INDIRECT_FIRST_INSTANCE) else { return println!("skipped: this machine has no GPU") };

    let (mut corners, mut indices) = (vec![], vec![]);
    let meshes = [8, 4, 2, 1].map(|n| balls(&mut corners, &mut indices, n));
    let mut seed = 88172645;
    let mut things = Vec::with_capacity(count as usize);
    for _ in 0..count {
        let mut n = || next(&mut seed);
        let at = [(n() * 2.0 - 1.0) * 120.0, (n() * 2.0 - 1.0) * 20.0, (n() * 2.0 - 1.0) * 120.0];
        let size = 0.3 + 0.9 * n();
        let speed = [(n() * 2.0 - 1.0) * 6.0, (n() * 2.0 - 1.0) * 6.0, (n() * 2.0 - 1.0) * 6.0];
        things.push(Object { at, size, speed, color: (n() * 16777215.0) as u32 });
    }
    let draw = |k: usize, i: u32| [meshes[k][1], 0, meshes[k][0], 0, i * count];
    let near: Vec<_> = (0..4).map(|i| draw(i, i as u32)).collect();
    let dark: Vec<_> = (0..2).map(|i| draw(i + 2, i as u32)).collect();

    use BufferUsages as B;
    let corners = card.buffer(cast_slice(&corners), B::STORAGE);
    let indices = card.buffer(cast_slice(&indices), B::INDEX);
    let objects = card.buffer(cast_slice(&things), B::STORAGE);
    let (near_first, dark_first) = (card.buffer(cast_slice(&near), B::COPY_SRC), card.buffer(cast_slice(&dark), B::COPY_SRC));
    let near = card.zeros(80, B::STORAGE | B::INDIRECT | B::COPY_DST);
    let dark = card.zeros(40, B::STORAGE | B::INDIRECT | B::COPY_DST);
    let seen = card.zeros(count as u64 * 16, B::STORAGE);
    let cast = card.zeros(count as u64 * 8, B::STORAGE);
    let picture = card.picture(width, height, TextureFormat::Bgra8Unorm, TextureUsages::RENDER_ATTACHMENT | TextureUsages::COPY_SRC);
    let depths = card.picture(width, height, DEEP, TextureUsages::RENDER_ATTACHMENT);
    let shades = card.picture(SHADES, SHADES, DEEP, TextureUsages::RENDER_ATTACHMENT | TextureUsages::TEXTURE_BINDING);
    let [picture_view, depths_view, shades_view] = [&picture, &depths, &shades].map(|t| t.create_view(&Default::default()));
    let compares = card.device.create_sampler(&SamplerDescriptor { mag_filter: FilterMode::Linear, min_filter: FilterMode::Linear, compare: Some(CompareFunction::LessEqual), ..Default::default() });

    let shaders = card.shaders(include_str!("../../../scene/scene.wgsl"));
    let step_places = card.places(ShaderStages::COMPUTE, &[stored(false); 5]);
    let draw_places = card.places(ShaderStages::VERTEX, &[stored(true); 3]);
    let shade_places = card.places(ShaderStages::FRAGMENT, &[BindingType::Texture { sample_type: TextureSampleType::Depth, view_dimension: TextureViewDimension::D2, multisampled: false }, BindingType::Sampler(SamplerBindingType::Comparison)]);
    let step_given = card.given(&step_places, &[objects.as_entire_binding(), near.as_entire_binding(), dark.as_entire_binding(), seen.as_entire_binding(), cast.as_entire_binding()]);
    let ball_given = card.given(&draw_places, &[corners.as_entire_binding(), seen.as_entire_binding(), objects.as_entire_binding()]);
    let cast_given = card.given(&draw_places, &[corners.as_entire_binding(), cast.as_entire_binding(), objects.as_entire_binding()]);
    let shade_given = card.given(&shade_places, &[BindingResource::TextureView(&shades_view), BindingResource::Sampler(&compares)]);
    let step = card.kernel(&card.layout(&[&step_places], size_of::<Moved>() as u32), &shaders, "step");
    let cast_layout = card.layout(&[&draw_places], size_of::<Drawn>() as u32);
    let draw_layout = card.layout(&[&draw_places, &shade_places], size_of::<Drawn>() as u32);
    let drawing = |layout, name, topology, culls: bool, is_lit: bool| {
        card.device.create_render_pipeline(&RenderPipelineDescriptor {
            label: None,
            layout: Some(layout),
            vertex: VertexState { module: &shaders, entry_point: Some(name), compilation_options: Default::default(), buffers: &[] },
            primitive: PrimitiveState { topology, cull_mode: culls.then_some(Face::Back), ..Default::default() },
            depth_stencil: Some(DepthStencilState { format: DEEP, depth_write_enabled: Some(true), depth_compare: Some(CompareFunction::Less), stencil: Default::default(), bias: Default::default() }),
            multisample: Default::default(),
            fragment: is_lit.then_some(FragmentState { module: &shaders, entry_point: Some("lit"), compilation_options: Default::default(), targets: &[Some(TextureFormat::Bgra8Unorm.into())] }),
            multiview_mask: None,
            cache: None,
        })
    };
    let casting = drawing(&cast_layout, "shadow", PrimitiveTopology::TriangleList, true, false);
    let balling = drawing(&draw_layout, "ball", PrimitiveTopology::TriangleList, true, true);
    let grounding = drawing(&draw_layout, "ground", PrimitiveTopology::TriangleStrip, false, true);

    let flat = 0.5;
    let lens = [1.5 * height as f32 / width as f32, 1.5, FAR / (FAR - flat), -FAR * flat / (FAR - flat)];
    let (across, high) = ((1.0 + lens[0] * lens[0]).sqrt(), (1.0 + lens[1] * lens[1]).sqrt());
    for frame in 0..frames {
        let u = (frame % 240) as f32 / 240.0;
        let from = [-60.0 + 120.0 * u, 12.0, 60.0 - 30.0 * u];
        let ahead = unit([0.0 - from[0], -4.0 - from[1], 0.0 - from[2]]);
        let right = unit(cross(ahead, [0.0, 1.0, 0.0]));
        let up = cross(right, ahead);
        let down = unit([0.5, -0.8, 0.3]);
        let side = unit(cross(down, [0.0, 1.0, 0.0]));
        let top = cross(side, down);
        let middle = [from[0] + ahead[0] * 50.0, from[1] + ahead[1] * 50.0, from[2] + ahead[2] * 50.0];
        let eye = [row(right, from, 1.0, 0.0), row(up, from, 1.0, 0.0), row(ahead, from, 1.0, 0.0)];
        let sun = [row(side, middle, 1.0 / WIDE, 0.0), row(top, middle, 1.0 / WIDE, 0.0), row(down, middle, 1.0 / 300.0, 0.5)];
        let moved = Moved { eye, sides: [lens[0] / across, 1.0 / across, lens[1] / high, 1.0 / high], sun: [sun[0], sun[1]], step: 1.0 / 60.0, far: FAR, shade: 1.0 / WIDE, count };
        let drawn = Drawn { eye, lens, sun, down, texel: 1.0 / SHADES as f32 };

        let mut list = card.device.create_command_encoder(&Default::default());
        list.copy_buffer_to_buffer(&near_first, 0, &near, 0, 80);
        list.copy_buffer_to_buffer(&dark_first, 0, &dark, 0, 40);
        let mut work = list.begin_compute_pass(&Default::default());
        work.set_pipeline(&step);
        work.set_bind_group(0, &step_given, &[]);
        work.set_immediates(0, bytes_of(&moved));
        work.dispatch_workgroups(count.div_ceil(64), 1, 1);
        drop(work);
        let mut pass = list.begin_render_pass(&RenderPassDescriptor {
            depth_stencil_attachment: Some(RenderPassDepthStencilAttachment { view: &shades_view, depth_ops: Some(Operations { load: LoadOp::Clear(1.0), store: StoreOp::Store }), stencil_ops: None }),
            ..Default::default()
        });
        pass.set_pipeline(&casting);
        pass.set_bind_group(0, &cast_given, &[]);
        pass.set_immediates(0, bytes_of(&drawn));
        pass.set_index_buffer(indices.slice(..), IndexFormat::Uint32);
        pass.multi_draw_indexed_indirect(&dark, 0, 2);
        drop(pass);
        let mut pass = list.begin_render_pass(&RenderPassDescriptor {
            color_attachments: &[Some(RenderPassColorAttachment { view: &picture_view, depth_slice: None, resolve_target: None, ops: Operations { load: LoadOp::Clear(Color { r: 0.4, g: 0.6, b: 0.9, a: 1.0 }), store: StoreOp::Store } })],
            depth_stencil_attachment: Some(RenderPassDepthStencilAttachment { view: &depths_view, depth_ops: Some(Operations { load: LoadOp::Clear(1.0), store: StoreOp::Discard }), stencil_ops: None }),
            ..Default::default()
        });
        pass.set_pipeline(&balling);
        pass.set_bind_group(0, &ball_given, &[]);
        pass.set_bind_group(1, &shade_given, &[]);
        pass.set_immediates(0, bytes_of(&drawn));
        pass.set_index_buffer(indices.slice(..), IndexFormat::Uint32);
        pass.multi_draw_indexed_indirect(&near, 0, 4);
        pass.set_pipeline(&grounding);
        pass.draw(0..4, 0..1);
        drop(pass);
        card.send(list);
        if frame == 0 {
            card.wait();
            first(begun);
        }
    }
    card.wait();
    if let Some(file) = std::env::args().nth(5) {
        card.save(&picture, &file);
    }
}
