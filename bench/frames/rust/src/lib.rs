use std::collections::VecDeque;
use std::time::Instant;
use wgpu::*;

pub struct Card {
    pub device: Device,
    pub queue: Queue,
    pub has_subgroups: bool,
    sent: VecDeque<SubmissionIndex>,
}

impl Card {
    pub fn open(features: Features) -> Option<Card> {
        let instance = Instance::new(InstanceDescriptor { backends: Backends::VULKAN | Backends::METAL, flags: InstanceFlags::empty(), ..InstanceDescriptor::new_without_display_handle() });
        let adapter = pollster::block_on(instance.request_adapter(&RequestAdapterOptions { power_preference: PowerPreference::HighPerformance, ..Default::default() })).ok()?;
        let about = adapter.get_info();
        let has_subgroups = adapter.features().contains(Features::SUBGROUP) && about.subgroup_min_size == about.subgroup_max_size;
        let features = if has_subgroups { features | Features::SUBGROUP } else { features };
        let required_limits = Limits { max_immediate_size: 128, ..adapter.limits() };
        let (device, queue) = pollster::block_on(adapter.request_device(&DeviceDescriptor { required_features: features | Features::IMMEDIATES, required_limits, memory_hints: MemoryHints::MemoryUsage, ..Default::default() })).ok()?;
        Some(Card { device, queue, has_subgroups, sent: VecDeque::new() })
    }
    pub fn send(&mut self, list: CommandEncoder) {
        self.sent.extend(self.queue.submit([list.finish()]));
        if self.sent.len() == 3 {
            let submission_index = self.sent.pop_front();
            self.device.poll(PollType::Wait { submission_index, timeout: None }).unwrap();
        }
    }
    pub fn wait(&mut self) {
        self.sent.clear();
        self.device.poll(PollType::wait_indefinitely()).unwrap();
    }
    pub fn buffer(&self, bytes: &[u8], usage: BufferUsages) -> Buffer {
        let made = self.device.create_buffer(&BufferDescriptor { label: None, size: bytes.len() as u64, usage, mapped_at_creation: true });
        made.get_mapped_range_mut(..).unwrap().copy_from_slice(bytes);
        made.unmap();
        made
    }
    pub fn zeros(&self, size: u64, usage: BufferUsages) -> Buffer {
        self.device.create_buffer(&BufferDescriptor { label: None, size, usage, mapped_at_creation: false })
    }
    pub fn picture(&self, width: u32, height: u32, format: TextureFormat, usage: TextureUsages) -> Texture {
        self.device.create_texture(&TextureDescriptor {
            label: None,
            size: Extent3d { width, height, depth_or_array_layers: 1 },
            mip_level_count: 1,
            sample_count: 1,
            dimension: TextureDimension::D2,
            format,
            usage,
            view_formats: &[],
            texture_binding_view_dimension: None,
        })
    }
    pub fn shaders(&self, text: &str) -> ShaderModule {
        unsafe { self.device.create_shader_module_trusted(ShaderModuleDescriptor { label: None, source: ShaderSource::Wgsl(text.into()) }, ShaderRuntimeChecks::unchecked()) }
    }
    pub fn places(&self, stages: ShaderStages, kinds: &[BindingType]) -> BindGroupLayout {
        let entries: Vec<_> = kinds.iter().enumerate().map(|(i, &ty)| BindGroupLayoutEntry { binding: i as u32, visibility: stages, ty, count: None }).collect();
        self.device.create_bind_group_layout(&BindGroupLayoutDescriptor { label: None, entries: &entries })
    }
    pub fn given(&self, layout: &BindGroupLayout, all: &[BindingResource]) -> BindGroup {
        let entries: Vec<_> = all.iter().enumerate().map(|(i, r)| BindGroupEntry { binding: i as u32, resource: r.clone() }).collect();
        self.device.create_bind_group(&BindGroupDescriptor { label: None, layout, entries: &entries })
    }
    pub fn layout(&self, all: &[&BindGroupLayout], immediate_size: u32) -> PipelineLayout {
        let all: Vec<_> = all.iter().map(|l| Some(*l)).collect();
        self.device.create_pipeline_layout(&PipelineLayoutDescriptor { label: None, bind_group_layouts: &all, immediate_size })
    }
    pub fn kernel(&self, layout: &PipelineLayout, module: &ShaderModule, name: &str) -> ComputePipeline {
        let compilation_options = PipelineCompilationOptions { zero_initialize_workgroup_memory: false, ..Default::default() };
        self.device.create_compute_pipeline(&ComputePipelineDescriptor { label: None, layout: Some(layout), module, entry_point: Some(name), compilation_options, cache: None })
    }
    pub fn save(&mut self, picture: &Texture, file: &str) {
        let each = picture.format().block_copy_size(None).unwrap();
        let (row, wide) = (picture.width() * each, (picture.width() * each).next_multiple_of(256));
        let out = self.zeros((wide * picture.height()) as u64, BufferUsages::COPY_DST | BufferUsages::MAP_READ);
        let mut list = self.device.create_command_encoder(&Default::default());
        let layout = TexelCopyBufferLayout { offset: 0, bytes_per_row: Some(wide), rows_per_image: None };
        list.copy_texture_to_buffer(picture.as_image_copy(), TexelCopyBufferInfo { buffer: &out, layout }, picture.size());
        self.send(list);
        out.map_async(MapMode::Read, .., |r| r.unwrap());
        self.wait();
        let bytes = out.get_mapped_range(..).unwrap();
        let all: Vec<u8> = bytes.chunks(wide as usize).flat_map(|r| r[..row as usize].iter().copied()).collect();
        std::fs::write(file, all).unwrap();
    }
}

pub fn stored(read_only: bool) -> BindingType {
    BindingType::Buffer { ty: BufferBindingType::Storage { read_only }, has_dynamic_offset: false, min_binding_size: None }
}

pub fn number(i: usize, other: u32) -> u32 {
    std::env::args().nth(i).and_then(|a| a.parse().ok()).unwrap_or(other)
}

pub fn first(begun: Instant) {
    println!("first {}", begun.elapsed().as_micros());
}
