use bytemuck::{Pod, Zeroable, bytes_of, cast_slice};
use frames::{Card, first, number, stored};
use std::time::Instant;
use wgpu::*;

const TILE: u32 = 32;
const CLIPS: u32 = 256;

#[repr(C)]
#[derive(Clone, Copy, Pod, Zeroable)]
struct Shape { at: [f32; 2], half: [f32; 2], radius: f32, clip: u32, color: u32, unused: u32 }

#[repr(C)]
#[derive(Clone, Copy, Pod, Zeroable)]
struct Clip { at: [f32; 2], half: [f32; 2] }

#[repr(C)]
#[derive(Clone, Copy, Pod, Zeroable)]
struct Piece { shape: u32, tile: u32 }

struct Sheet { across: u32, down: u32, tiles: Vec<Vec<u32>>, marks: Vec<u32>, now: u32, changed: Vec<u32> }

impl Sheet {
    fn change(&mut self, index: u32, s: &Shape, is_new: bool) {
        let place = |at: f32, count: u32| ((at.max(0.0) / TILE as f32) as u32).min(count - 1);
        let (left, right) = (place(s.at[0] - s.half[0] - 1.0, self.across), place(s.at[0] + s.half[0] + 1.0, self.across));
        let (top, bottom) = (place(s.at[1] - s.half[1] - 1.0, self.down), place(s.at[1] + s.half[1] + 1.0, self.down));
        for y in top..=bottom {
            for x in left..=right {
                let tile = (y * self.across + x) as usize;
                let list = &mut self.tiles[tile];
                let at = list.partition_point(|&i| i < index);
                if is_new {
                    list.insert(at, index);
                } else {
                    list.remove(at);
                }
                if self.marks[tile] != self.now {
                    self.marks[tile] = self.now;
                    self.changed.push(tile as u32);
                }
            }
        }
    }
    fn again(&mut self) {
        self.now += 1;
        self.changed.clear();
    }
    fn pieces(&self, all: &mut Vec<Piece>) {
        all.clear();
        for &at in &self.changed {
            let tile = at % self.across | at / self.across << 16;
            all.push(Piece { shape: u32::MAX, tile });
            all.extend(self.tiles[at as usize].iter().map(|&shape| Piece { shape, tile }));
        }
    }
}

fn next(seed: &mut u32) -> f32 {
    *seed ^= *seed << 13;
    *seed ^= *seed >> 17;
    *seed ^= *seed << 5;
    (*seed >> 8) as f32 / 16777216.0
}

fn main() {
    let (count, width, height, frames, moves) = (number(1, 40000), number(2, 1920), number(3, 1080), number(4, 600), number(6, 40));
    let begun = Instant::now();
    let Some(mut card) = Card::open(Features::empty()) else { return println!("skipped: this machine has no GPU") };
    let (w, h) = (width as f32, height as f32);
    let mut seed = 88172645;
    let mut next = || next(&mut seed);
    let clips: Vec<_> = (0..CLIPS).map(|_| Clip { at: [next() * w, next() * h], half: [60.0 + next() * 200.0, 60.0 + next() * 200.0] }).collect();
    let (across, down) = (width.div_ceil(TILE), height.div_ceil(TILE));
    let tiles = (across * down) as usize;
    let mut sheet = Sheet { across, down, tiles: vec![vec![]; tiles], marks: vec![0; tiles], now: 1, changed: vec![] };
    let mut all = Vec::with_capacity(count as usize);
    for i in 0..count {
        let clip = (next() * CLIPS as f32) as u32;
        let k = clips[clip as usize];
        let at = [k.at[0] + (next() * 2.0 - 1.0) * k.half[0], k.at[1] + (next() * 2.0 - 1.0) * k.half[1]];
        let half = [3.0 + next() * 12.0, 3.0 + next() * 12.0];
        let radius = next() * half[0].min(half[1]);
        let color = (next() * 16777215.0) as u32 | (100 + i % 156) << 24;
        let shape = Shape { at, half, radius, clip, color, unused: 0 };
        sheet.change(i, &shape, true);
        all.push(shape);
    }
    let mut pieces = vec![];
    sheet.pieces(&mut pieces);

    use BufferUsages as B;
    let shapes = card.buffer(cast_slice(&all), B::STORAGE | B::COPY_DST);
    let held = card.buffer(cast_slice(&clips), B::STORAGE);
    let picture = card.picture(width, height, TextureFormat::Bgra8Unorm, TextureUsages::RENDER_ATTACHMENT | TextureUsages::COPY_SRC);
    let picture_view = picture.create_view(&Default::default());
    let shaders = card.shaders(include_str!("../../../damage/damage.wgsl"));
    let places = card.places(ShaderStages::VERTEX_FRAGMENT, &[stored(true); 3]);
    let room = |card: &Card, bytes: u64| {
        let made = card.zeros(bytes, B::STORAGE | B::COPY_DST);
        let given = card.given(&places, &[made.as_entire_binding(), shapes.as_entire_binding(), held.as_entire_binding()]);
        (made, given)
    };
    let mut taken = room(&card, size_of_val(&pieces[..]) as u64);
    let drawn = card.device.create_render_pipeline(&RenderPipelineDescriptor {
        label: None,
        layout: Some(&card.layout(&[&places], 8)),
        vertex: VertexState { module: &shaders, entry_point: Some("piece"), compilation_options: Default::default(), buffers: &[] },
        primitive: PrimitiveState { topology: PrimitiveTopology::TriangleStrip, ..Default::default() },
        depth_stencil: None,
        multisample: Default::default(),
        fragment: Some(FragmentState { module: &shaders, entry_point: Some("colored"), compilation_options: Default::default(), targets: &[Some(ColorTargetState { format: TextureFormat::Bgra8Unorm, blend: Some(BlendState::ALPHA_BLENDING), write_mask: ColorWrites::ALL })] }),
        multiview_mask: None,
        cache: None,
    });

    let scale = [2.0 / w, 2.0 / h];
    for frame in 0..frames {
        if frame > 0 {
            sheet.again();
            for _ in 0..moves {
                let i = (next() * count as f32) as u32;
                let s = &mut all[i as usize];
                sheet.change(i, s, false);
                s.at[0] += (next() * 2.0 - 1.0) * 20.0;
                s.at[1] += (next() * 2.0 - 1.0) * 20.0;
                s.color = (next() * 16777215.0) as u32 | s.color & 0xff000000;
                sheet.change(i, s, true);
                card.queue.write_buffer(&shapes, i as u64 * size_of::<Shape>() as u64, bytes_of(s));
            }
            sheet.pieces(&mut pieces);
        }
        let bytes = size_of_val(&pieces[..]) as u64;
        if bytes > taken.0.size() {
            taken = room(&card, bytes * 2);
        }
        card.queue.write_buffer(&taken.0, 0, cast_slice(&pieces));
        let mut list = card.device.create_command_encoder(&Default::default());
        let mut pass = list.begin_render_pass(&RenderPassDescriptor {
            color_attachments: &[Some(RenderPassColorAttachment { view: &picture_view, depth_slice: None, resolve_target: None, ops: Operations { load: LoadOp::Load, store: StoreOp::Store } })],
            ..Default::default()
        });
        pass.set_pipeline(&drawn);
        pass.set_bind_group(0, &taken.1, &[]);
        pass.set_immediates(0, bytes_of(&scale));
        pass.draw(0..4, 0..pieces.len() as u32);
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
