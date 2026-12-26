const uint SIDE = 512, CELLS = SIDE * SIDE;

uint cell_of(float at) { return min(uint(at), SIDE - 1); }
