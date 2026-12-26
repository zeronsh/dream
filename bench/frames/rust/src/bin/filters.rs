use bytemuck::bytes_of;
use frames::{Card, first, number};
use std::time::Instant;
use wgpu::*;

const LEVELS: usize = 5;
const SPAN: u32 = 30;
const PHOTO: u32 = 1024;
const WIDE: TextureFormat = TextureFormat::Rgba16Float;

struct Filters { card: Card, places: [BindGroupLayout; 4], kernels: [ComputePipeline; 4], near: Sampler, source: TextureView }
struct Step { kernel: usize, given: BindGroup, groups: [u32; 2] }
struct Set { steps: Vec<Step>, shown: Texture }

impl Filters {
    fn set(&self, width: u32, height: u32) -> Set {
        let made = |level: u32| {
            let usage = TextureUsages::STORAGE_BINDING | TextureUsages::TEXTURE_BINDING;
            let t = self.card.picture((width >> level).max(1), (height >> level).max(1), WIDE, usage);
            (t.create_view(&Default::default()), [t.width().div_ceil(8), t.height().div_ceil(8)])
        };
        let full = made(0);
        let down: [_; LEVELS] = std::array::from_fn(|i| made(i as u32 + 1));
        let up: [_; LEVELS - 1] = std::array::from_fn(|i| made(i as u32 + 1));
        let shown = self.card.picture(width, height, TextureFormat::Rgba8Unorm, TextureUsages::STORAGE_BINDING | TextureUsages::COPY_SRC);
        let shown_view = shown.create_view(&Default::default());
        let step = |kernel: usize, from: &TextureView, other: Option<&TextureView>, to: &TextureView, groups| {
            let mut all = vec![BindingResource::TextureView(from), BindingResource::Sampler(&self.near), BindingResource::TextureView(to)];
            all.extend(other.map(BindingResource::TextureView));
            Step { kernel, given: self.card.given(&self.places[kernel], &all), groups }
        };
        let mut steps = vec![step(0, &self.source, None, &full.0, full.1), step(1, &full.0, None, &down[0].0, down[0].1)];
        steps.extend((1..LEVELS).map(|i| step(1, &down[i - 1].0, None, &down[i].0, down[i].1)));
        steps.extend((0..LEVELS - 1).rev().map(|i| step(2, if i == LEVELS - 2 { &down[i + 1].0 } else { &up[i + 1].0 }, Some(&down[i].0), &up[i].0, up[i].1)));
        steps.push(step(3, &up[0].0, Some(&full.0), &shown_view, full.1));
        Set { steps, shown }
    }
}

fn next(seed: &mut u32) -> f32 {
    *seed ^= *seed << 13;
    *seed ^= *seed >> 17;
    *seed ^= *seed << 5;
    (*seed >> 8) as f32 / 16777216.0
}

fn photo(card: &Card) -> TextureView {
    let mut seed = 88172645;
    let mut all = Vec::with_capacity((PHOTO * PHOTO * 4) as usize);
    for y in 0..PHOTO {
        for x in 0..PHOTO {
            let grain = next(&mut seed) * 40.0;
            let base = if (x / 64 + y / 64) % 5 == 0 { 200.0 } else { 40.0 };
            let (u, v) = (x as f32 / PHOTO as f32, y as f32 / PHOTO as f32);
            all.extend([(base * (1.0 - u) + grain) as u8, (base * v + grain) as u8, (base * u + grain) as u8, 255]);
        }
    }
    let made = card.picture(PHOTO, PHOTO, TextureFormat::Bgra8Unorm, TextureUsages::TEXTURE_BINDING | TextureUsages::COPY_DST);
    card.queue.write_texture(made.as_image_copy(), &all, TexelCopyBufferLayout { offset: 0, bytes_per_row: Some(PHOTO * 4), rows_per_image: None }, made.size());
    made.create_view(&Default::default())
}

fn main() {
    let (width, height, frames) = (number(1, 1920), number(2, 1080), number(3, 600));
    let begun = Instant::now();
    let Some(card) = Card::open(Features::empty()) else { return println!("skipped: this machine has no GPU") };
    let source = photo(&card);
    let near = card.device.create_sampler(&SamplerDescriptor { mag_filter: FilterMode::Linear, min_filter: FilterMode::Linear, ..Default::default() });
    let shaders = card.shaders(include_str!("../../../filters/filters.wgsl"));
    let read = BindingType::Texture { sample_type: TextureSampleType::Float { filterable: true }, view_dimension: TextureViewDimension::D2, multisampled: false };
    let painted = |format| BindingType::StorageTexture { access: StorageTextureAccess::WriteOnly, format, view_dimension: TextureViewDimension::D2 };
    let near_kind = BindingType::Sampler(SamplerBindingType::Filtering);
    let places = [
        card.places(ShaderStages::COMPUTE, &[read, near_kind, painted(WIDE)]),
        card.places(ShaderStages::COMPUTE, &[read, near_kind, painted(WIDE)]),
        card.places(ShaderStages::COMPUTE, &[read, near_kind, painted(WIDE), read]),
        card.places(ShaderStages::COMPUTE, &[read, near_kind, painted(TextureFormat::Rgba8Unorm), read]),
    ];
    let names = ["lifted", "halved", "joined", "finished"];
    let kernels = std::array::from_fn(|i| card.kernel(&card.layout(&[&places[i]], if i == 0 { 16 } else { 0 }), &shaders, names[i]));
    let mut filters = Filters { card, places, kernels, near, source };

    let mut now = filters.set(width, height);
    for frame in 0..frames {
        if frame > 0 && frame % SPAN == 0 {
            let parts = [4, 3, 2, 3][(frame / SPAN % 4) as usize];
            now = filters.set(width * parts / 4, height * parts / 4);
        }
        let t = (frame % 240) as f32 / 240.0;
        let mut list = filters.card.device.create_command_encoder(&Default::default());
        let mut work = list.begin_compute_pass(&Default::default());
        let mut last = None;
        for step in &now.steps {
            if last != Some(step.kernel) {
                work.set_pipeline(&filters.kernels[step.kernel]);
                last = Some(step.kernel);
            }
            work.set_bind_group(0, &step.given, &[]);
            if step.kernel == 0 {
                work.set_immediates(0, bytes_of(&[t * 0.25, 0.25 - t * 0.25, 0.75, 0.0]));
            }
            work.dispatch_workgroups(step.groups[0], step.groups[1], 1);
        }
        drop(work);
        filters.card.send(list);
        if frame == 0 {
            filters.card.wait();
            first(begun);
        }
    }
    filters.card.wait();
    if let Some(file) = std::env::args().nth(4) {
        filters.card.save(&now.shown, &file);
    }
}
