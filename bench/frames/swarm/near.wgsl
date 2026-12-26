fn before_near(own: u32, id: u32, lane: u32) -> u32 {
    let sum = subgroupAdd(own);
    var inside = subgroupExclusiveAdd(own);
    if lane == 0 { parts[id] = sum; }
    workgroupBarrier();
    for (var i = 0u; i < id; i++) { inside += parts[i]; }
    return inside;
}

@compute @workgroup_size(256)
fn summed_near(@builtin(local_invocation_index) lane: u32, @builtin(global_invocation_id) id: vec3u, @builtin(workgroup_id) group: vec3u, @builtin(subgroup_id) own: u32, @builtin(subgroup_invocation_id) inside: u32, @builtin(num_subgroups) all: u32) {
    let c = summed_counts[id.x];
    var sum = subgroupAdd(c.x + c.y + c.z + c.w);
    if inside == 0 { parts[own] = sum; }
    workgroupBarrier();
    if lane != 0 { return; }
    sum = 0;
    for (var i = 0u; i < all; i++) { sum += parts[i]; }
    summed_sums[group.x] = sum;
}

@compute @workgroup_size(256)
fn added_near(@builtin(subgroup_id) own: u32, @builtin(subgroup_size) size: u32, @builtin(subgroup_invocation_id) inside: u32) {
    let i = own * size + inside;
    added_before[i] = before_near(added_sums[i], own, inside);
}

@compute @workgroup_size(256)
fn spread_near(@builtin(workgroup_id) group: vec3u, @builtin(subgroup_id) own: u32, @builtin(subgroup_size) size: u32, @builtin(subgroup_invocation_id) inside: u32) {
    let i = group.x * 256 + own * size + inside;
    let c = spread_counts[i];
    let sum = spread_before[group.x] + before_near(c.x + c.y + c.z + c.w, own, inside);
    spread_starts[i] = vec4u(sum, sum + c.x, sum + c.x + c.y, sum + c.x + c.y + c.z);
}
