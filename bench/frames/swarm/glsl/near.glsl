shared uint parts[256];

uint lane() { return gl_SubgroupID * gl_SubgroupSize + gl_SubgroupInvocationID; }

uint before_of(uint own) {
    uint sum = subgroupAdd(own), inside = subgroupExclusiveAdd(own);
    if (subgroupElect()) parts[gl_SubgroupID] = sum;
    barrier();
    for (uint i = 0; i < gl_SubgroupID; i++) inside += parts[i];
    return inside;
}
