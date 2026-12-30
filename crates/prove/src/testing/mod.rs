mod cache;
mod shared_proofs;
mod eval;
mod fuzz;
mod huge;
mod laws;
mod solver;
mod program;
mod judged;
mod trails;
mod claims;
mod ghosts;
mod wide;

#[global_allocator]
static HEAP: dream_base::alloc::ThreadHeap = dream_base::alloc::ThreadHeap;
