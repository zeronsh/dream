ENTRY(begin)
PHDRS { text PT_LOAD FLAGS(5); data PT_LOAD FLAGS(6); note PT_NOTE FLAGS(4); }
SECTIONS {
    . = 0x100000;
    .text : { *(.text.start) *(.text*) *(.rodata*) } :text
    .note : { *(.note.pvh) } :text :note
    . = ALIGN(4096);
    .data : { *(.data*) } :data
    zeroed_from = .;
    .bss : { *(.bss*) *(COMMON) } :data
    zeroed_to = .;
    /DISCARD/ : { *(.eh_frame*) *(.comment) *(.note.gnu*) }
}
