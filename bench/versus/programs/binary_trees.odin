package main

import "core:fmt"
import "odin_common"

NONE :: max(u32)

Node :: struct {
	left, right: u32,
}

build :: proc(nodes: ^[dynamic]Node, depth: u32) -> u32 {
	node := Node{NONE, NONE}
	if depth > 0 {
		node.left = build(nodes, depth - 1)
		node.right = build(nodes, depth - 1)
	}
	append(nodes, node)
	return u32(len(nodes)) - 1
}

count :: proc(nodes: []Node, at: u32) -> u32 {
	n := nodes[at]
	return 1 if n.left == NONE else 1 + count(nodes, n.left) + count(nodes, n.right)
}

tree :: proc(depth: u32) -> u32 {
	nodes: [dynamic]Node
	defer delete(nodes)
	root := build(&nodes, depth)
	return count(nodes[:], root)
}

main :: proc() {
	deepest := u32(odin_common.size(18))
	fmt.printfln("stretch tree of depth %d: %d", deepest + 1, tree(deepest + 1))
	long: [dynamic]Node
	root := build(&long, deepest)
	for depth := u32(4); depth <= deepest; depth += 2 {
		rounds := u32(1) << (deepest - depth + 4)
		total: u32
		for _ in 0 ..< rounds {
			total += tree(depth)
		}
		fmt.printfln("%d trees of depth %d: %d", rounds, depth, total)
	}
	fmt.printfln("long lived tree of depth %d: %d", deepest, count(long[:], root))
}
