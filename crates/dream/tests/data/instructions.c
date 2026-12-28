#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <vulkan/vulkan.h>

#define NEED(x) do { VkResult said = (x); if (said != VK_SUCCESS) { fprintf(stderr, "%s: %s gives %d\n", name, #x, said); return 1; } } while (0)
#define FIND(f) PFN_##f f = (PFN_##f)vkGetInstanceProcAddr(instance, #f)
#define SETS 8
#define PLACES 32

enum { ENTRY = 15, IMAGE = 25, SAMPLER = 26, SAMPLED = 27, ARRAY = 28, LONG_ARRAY = 29, STRUCT = 30, POINTER = 32, VARIABLE = 59, DECORATE = 71 };

typedef struct { uint32_t op, of, use, set, place; int is_placed; } Id;

static VkDescriptorType kind(const Id *ids, uint32_t type, uint32_t space) {
    if (space == 12) return VK_DESCRIPTOR_TYPE_STORAGE_BUFFER;
    if (space == 2) return VK_DESCRIPTOR_TYPE_UNIFORM_BUFFER;
    if (ids[type].op == SAMPLER) return VK_DESCRIPTOR_TYPE_SAMPLER;
    if (ids[type].op == SAMPLED) return VK_DESCRIPTOR_TYPE_COMBINED_IMAGE_SAMPLER;
    return ids[type].use == 2 ? VK_DESCRIPTOR_TYPE_STORAGE_IMAGE : VK_DESCRIPTOR_TYPE_SAMPLED_IMAGE;
}

int main(int count, char **files) {
    const char *name = "the card", *extension = "VK_KHR_pipeline_executable_properties";
    VkApplicationInfo app = {VK_STRUCTURE_TYPE_APPLICATION_INFO, .apiVersion = VK_API_VERSION_1_3};
    VkInstanceCreateInfo wish = {VK_STRUCTURE_TYPE_INSTANCE_CREATE_INFO, .pApplicationInfo = &app};
    VkInstance instance;
    NEED(vkCreateInstance(&wish, 0, &instance));
    uint32_t cards = 1;
    VkPhysicalDevice card = 0;
    vkEnumeratePhysicalDevices(instance, &cards, &card);
    if (!cards) { puts("no card"); return 0; }
    VkPhysicalDeviceDriverProperties driver = {VK_STRUCTURE_TYPE_PHYSICAL_DEVICE_DRIVER_PROPERTIES};
    VkPhysicalDeviceProperties2 about = {VK_STRUCTURE_TYPE_PHYSICAL_DEVICE_PROPERTIES_2, .pNext = &driver};
    vkGetPhysicalDeviceProperties2(card, &about);
    printf("%s, %s\n", about.properties.deviceName, driver.driverInfo);
    VkPhysicalDevicePipelineExecutablePropertiesFeaturesKHR tells = {VK_STRUCTURE_TYPE_PHYSICAL_DEVICE_PIPELINE_EXECUTABLE_PROPERTIES_FEATURES_KHR};
    VkPhysicalDeviceVulkan13Features third = {VK_STRUCTURE_TYPE_PHYSICAL_DEVICE_VULKAN_1_3_FEATURES, .pNext = &tells};
    VkPhysicalDeviceVulkan12Features second = {VK_STRUCTURE_TYPE_PHYSICAL_DEVICE_VULKAN_1_2_FEATURES, .pNext = &third};
    VkPhysicalDeviceVulkan11Features first = {VK_STRUCTURE_TYPE_PHYSICAL_DEVICE_VULKAN_1_1_FEATURES, .pNext = &second};
    VkPhysicalDeviceFeatures2 all = {VK_STRUCTURE_TYPE_PHYSICAL_DEVICE_FEATURES_2, .pNext = &first};
    vkGetPhysicalDeviceFeatures2(card, &all);
    float one = 1;
    VkDeviceQueueCreateInfo queue = {VK_STRUCTURE_TYPE_DEVICE_QUEUE_CREATE_INFO, .queueCount = 1, .pQueuePriorities = &one};
    VkDeviceCreateInfo made = {VK_STRUCTURE_TYPE_DEVICE_CREATE_INFO, .pNext = &all, .queueCreateInfoCount = 1, .pQueueCreateInfos = &queue, .enabledExtensionCount = 1, .ppEnabledExtensionNames = &extension};
    VkDevice device;
    NEED(vkCreateDevice(card, &made, 0, &device));
    FIND(vkGetPipelineExecutableStatisticsKHR);
    for (int k = 1; k < count; k++) {
        name = files[k];
        FILE *f = fopen(name, "rb");
        if (!f) { perror(name); return 1; }
        fseek(f, 0, SEEK_END);
        size_t bytes = ftell(f), words = bytes / 4;
        rewind(f);
        uint32_t *code = malloc(bytes);
        if (fread(code, 1, bytes, f) != bytes) return 1;
        fclose(f);
        Id *ids = calloc(code[3], sizeof(Id));
        const char *entry = "main";
        uint32_t model = 0, sets = 0, places[SETS] = {0};
        VkDescriptorSetLayoutBinding bound[SETS][PLACES];
        for (size_t at = 5; at < words && code[at] >> 16; at += code[at] >> 16) {
            uint32_t *w = code + at, op = *w & 0xffff;
            if (op == ENTRY) { model = w[1]; entry = (const char *)&w[3]; }
            if (op == DECORATE && w[2] == 34) { ids[w[1]].set = w[3]; ids[w[1]].is_placed = 1; }
            if (op == DECORATE && w[2] == 33) ids[w[1]].place = w[3];
            if (op >= IMAGE && op <= POINTER) ids[w[1]].op = op;
            if (op == IMAGE) ids[w[1]].use = w[7];
            if (op == ARRAY || op == LONG_ARRAY) ids[w[1]].of = w[2];
            if (op == POINTER) ids[w[1]].of = w[3];
            if (op == VARIABLE && ids[w[2]].is_placed) {
                Id id = ids[w[2]];
                uint32_t type = ids[w[1]].of;
                if (ids[type].op == ARRAY || ids[type].op == LONG_ARRAY) type = ids[type].of;
                if (id.set >= SETS || places[id.set] == PLACES) { fprintf(stderr, "%s: too many places\n", name); return 1; }
                bound[id.set][places[id.set]++] = (VkDescriptorSetLayoutBinding){id.place, kind(ids, type, w[3]), 1, VK_SHADER_STAGE_ALL, 0};
                if (sets <= id.set) sets = id.set + 1;
            }
        }
        if (model != 5) { puts("no kernel"); continue; }
        VkDescriptorSetLayout seats[SETS];
        for (uint32_t s = 0; s < sets; s++) {
            VkDescriptorSetLayoutCreateInfo set = {VK_STRUCTURE_TYPE_DESCRIPTOR_SET_LAYOUT_CREATE_INFO, .bindingCount = places[s], .pBindings = bound[s]};
            NEED(vkCreateDescriptorSetLayout(device, &set, 0, &seats[s]));
        }
        VkPushConstantRange given = {VK_SHADER_STAGE_ALL, 0, 256};
        VkPipelineLayoutCreateInfo laid = {VK_STRUCTURE_TYPE_PIPELINE_LAYOUT_CREATE_INFO, .setLayoutCount = sets, .pSetLayouts = seats, .pushConstantRangeCount = 1, .pPushConstantRanges = &given};
        VkPipelineLayout layout;
        NEED(vkCreatePipelineLayout(device, &laid, 0, &layout));
        VkShaderModuleCreateInfo text = {VK_STRUCTURE_TYPE_SHADER_MODULE_CREATE_INFO, .codeSize = bytes, .pCode = code};
        VkShaderModule module;
        NEED(vkCreateShaderModule(device, &text, 0, &module));
        VkComputePipelineCreateInfo work = {VK_STRUCTURE_TYPE_COMPUTE_PIPELINE_CREATE_INFO, .flags = VK_PIPELINE_CREATE_CAPTURE_STATISTICS_BIT_KHR, .stage = {VK_STRUCTURE_TYPE_PIPELINE_SHADER_STAGE_CREATE_INFO, .stage = VK_SHADER_STAGE_COMPUTE_BIT, .module = module, .pName = entry}, .layout = layout};
        VkPipeline pipeline;
        NEED(vkCreateComputePipelines(device, 0, 1, &work, 0, &pipeline));
        VkPipelineExecutableInfoKHR which = {VK_STRUCTURE_TYPE_PIPELINE_EXECUTABLE_INFO_KHR, .pipeline = pipeline};
        VkPipelineExecutableStatisticKHR told[64];
        uint32_t many = 64;
        for (uint32_t s = 0; s < many; s++) told[s] = (VkPipelineExecutableStatisticKHR){VK_STRUCTURE_TYPE_PIPELINE_EXECUTABLE_STATISTIC_KHR};
        NEED(vkGetPipelineExecutableStatisticsKHR(device, &which, &many, told));
        uint32_t s = 0;
        while (s < many && strcmp(told[s].name, "Instructions")) s++;
        if (s == many) { fprintf(stderr, "%s: nobody counts its instructions\n", name); return 1; }
        printf("%llu\n", (unsigned long long)told[s].value.u64);
        free(ids);
        free(code);
    }
    return 0;
}
