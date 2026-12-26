use bytemuck::{Pod, Zeroable, bytes_of, cast_slice};
use frames::{Card, first, number, stored};
use std::time::Instant;
use wgpu::*;

const SIDE: u32 = 512;
const CELLS: u32 = SIDE * SIDE;
const PART: u32 = 1024;

#[repr(C)]
#[derive(Clone, Copy, Pod, Zeroable)]
struct Moved { count: u32, step: f32 }

fn next(seed: &mut u32) -> f32 {
    *seed ^= *seed << 13;
    *seed ^= *seed >> 17;
    *seed ^= *seed << 5;
    (*seed >> 8) as f32 / 16777216.0
}

fn main() {
    let (count, width, height, frames) = (number(1, 1000000), number(2, 1920), number(3, 1080), number(4, 600));
    let begun = Instant::now();
    let Some(mut card) = Card::open(Features::empty()) else { return println!("skipped: this machine has no GPU") };
    let mut seed = 88172645;
    let all: Vec<[f32; 4]> = (0..count).map(|_| [next(&mut seed) * SIDE as f32, next(&mut seed) * SIDE as f32, 0.0, 0.0]).collect();

    use BufferUsages as B;
    let particles = card.buffer(cast_slice(&all), B::STORAGE);
    drop(all);
    let others = card.zeros(count as u64 * 16, B::STORAGE);
    let seats = card.zeros(count as u64 * 8, B::STORAGE);
    let counts = card.zeros(CELLS as u64 * 4, B::STORAGE | B::COPY_DST);
    let starts = card.zeros(CELLS as u64 * 4, B::STORAGE);
    let sums = card.zeros((CELLS / PART) as u64 * 4, B::STORAGE);
    let before = card.zeros((CELLS / PART) as u64 * 4, B::STORAGE);
    let picture = card.picture(width, height, TextureFormat::Bgra8Unorm, TextureUsages::RENDER_ATTACHMENT | TextureUsages::COPY_SRC);
    let picture_view = picture.create_view(&Default::default());

    let text = include_str!("../../../swarm/swarm.wgsl");
    let shaders = if card.has_subgroups { card.shaders(&[text, include_str!("../../../swarm/near.wgsl")].concat()) } else { card.shaders(text) };
    let [summed, added, spread] = if card.has_subgroups { ["summed_near", "added_near", "spread_near"] } else { ["summed", "added", "spread"] };
    let kernel = |name, held: &[(&Buffer, bool)], groups: u32| {
        let kinds: Vec<_> = held.iter().map(|h| stored(!h.1)).collect();
        let places = card.places(ShaderStages::COMPUTE, &kinds);
        let rooms: Vec<_> = held.iter().map(|h| h.0.as_entire_binding()).collect();
        (card.kernel(&card.layout(&[&places], size_of::<Moved>() as u32), &shaders, name), card.given(&places, &rooms), groups)
    };
    let each = count.div_ceil(64);
    let kernels = [
        kernel("seated", &[(&particles, false), (&seats, true), (&counts, true)], each),
        kernel(summed, &[(&counts, false), (&sums, true)], CELLS / PART),
        kernel(added, &[(&sums, false), (&before, true)], CELLS / PART / 256),
        kernel(spread, &[(&counts, false), (&before, false), (&starts, true)], CELLS / PART),
        kernel("sorted", &[(&particles, false), (&seats, false), (&starts, false), (&others, true)], each),
        kernel("pushed", &[(&others, false), (&counts, false), (&starts, false), (&particles, true)], each),
    ];
    let draw_places = card.places(ShaderStages::VERTEX, &[stored(true)]);
    let draw_given = card.given(&draw_places, &[particles.as_entire_binding()]);
    let one = BlendComponent { src_factor: BlendFactor::One, dst_factor: BlendFactor::One, operation: BlendOperation::Add };
    let sparks = card.device.create_render_pipeline(&RenderPipelineDescriptor {
        label: None,
        layout: Some(&card.layout(&[&draw_places], 16)),
        vertex: VertexState { module: &shaders, entry_point: Some("spark"), compilation_options: Default::default(), buffers: &[] },
        primitive: Default::default(),
        depth_stencil: None,
        multisample: Default::default(),
        fragment: Some(FragmentState { module: &shaders, entry_point: Some("glow"), compilation_options: Default::default(), targets: &[Some(ColorTargetState { format: TextureFormat::Bgra8Unorm, blend: Some(BlendState { color: one, alpha: one }), write_mask: ColorWrites::ALL })] }),
        multiview_mask: None,
        cache: None,
    });

    let (w, h) = (width as f32, height as f32);
    let view = [(h / w).min(1.0), (w / h).min(1.0), 2.0 / w, 2.0 / h];
    let moved = Moved { count, step: 1.0 / 120.0 };
    for frame in 0..frames {
        let mut list = card.device.create_command_encoder(&Default::default());
        list.clear_buffer(&counts, 0, None);
        let mut work = list.begin_compute_pass(&Default::default());
        for (i, (kernel, given, groups)) in kernels.iter().enumerate() {
            work.set_pipeline(kernel);
            work.set_bind_group(0, given, &[]);
            if i == 0 {
                work.set_immediates(0, bytes_of(&moved));
            }
            work.dispatch_workgroups(*groups, 1, 1);
        }
        drop(work);
        let mut pass = list.begin_render_pass(&RenderPassDescriptor {
            color_attachments: &[Some(RenderPassColorAttachment { view: &picture_view, depth_slice: None, resolve_target: None, ops: Operations { load: LoadOp::Clear(Color::BLACK), store: StoreOp::Store } })],
            ..Default::default()
        });
        pass.set_pipeline(&sparks);
        pass.set_bind_group(0, &draw_given, &[]);
        pass.set_immediates(0, bytes_of(&view));
        pass.draw(0..count * 3, 0..1);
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
