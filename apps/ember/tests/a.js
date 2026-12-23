class V{constructor(x){this.x=x} add(o){return new V(this.x+o.x)}}
print(new V(1).add(new V(2)).x);
