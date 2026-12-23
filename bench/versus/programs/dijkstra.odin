package main

import "core:container/priority_queue"
import "core:fmt"
import "odin_common"

Edge :: struct {
	to, cost: u32,
}

Step :: struct {
	distance: u64,
	node:     u32,
}

Graph :: struct {
	first: [dynamic]u32,
	edges: [dynamic]Edge,
}

earlier :: proc(a, b: Step) -> bool {
	return a.node < b.node if a.distance == b.distance else a.distance < b.distance
}

random_graph :: proc(nodes, degree: int) -> (g: Graph) {
	dice := odin_common.Dice{17}
	reserve(&g.first, nodes + 1)
	reserve(&g.edges, nodes * degree)
	for node in 0 ..< nodes {
		append(&g.first, u32(len(g.edges)))
		for k in 0 ..< degree {
			state := odin_common.next(&dice)
			to := (node + 1) % nodes if k == 0 else int(state >> 33) % nodes
			append(&g.edges, Edge{u32(to), u32(state >> 20) % 1000 + 1})
		}
	}
	append(&g.first, u32(len(g.edges)))
	return
}

distances :: proc(g: Graph, start: u32) -> []u64 {
	best := make([]u64, len(g.first) - 1)
	for &b in best {
		b = max(u64)
	}
	todo: priority_queue.Priority_Queue(Step)
	priority_queue.init(&todo, earlier, priority_queue.default_swap_proc(Step))
	defer priority_queue.destroy(&todo)
	best[start] = 0
	priority_queue.push(&todo, Step{0, start})
	for priority_queue.len(todo) > 0 {
		step := priority_queue.pop(&todo)
		if step.distance > best[step.node] {
			continue
		}
		for edge in g.edges[g.first[step.node]:g.first[step.node + 1]] {
			through := step.distance + u64(edge.cost)
			if through < best[edge.to] {
				best[edge.to] = through
				priority_queue.push(&todo, Step{through, edge.to})
			}
		}
	}
	return best
}

main :: proc() {
	g := random_graph(odin_common.size(200000), 6)
	sum, furthest: u64
	for start in 0 ..< u32(3) {
		found := distances(g, start)
		defer delete(found)
		for d in found {
			sum += d
			furthest = max(furthest, d)
		}
	}
	fmt.println(sum, furthest)
}
