function Strength(n){this.v=n} Strength.of=function(a){return new Strength(a)}; Strength.R=new Strength(0); print(Strength.R.v, Strength.of(4).v);
function C(){this.c=[]} C.prototype.add=function(x){this.c.push(x);return this.c.length}; class D{ constructor(){ this.list=new C(); this.n=null } go(){ return this.list.add(1)+this.list.add(2)} } print(new D().go());
let planner=null; function Q(){ planner.add(3); } planner=new C(); Q(); print(planner.c); 
let late; function set(){ late={add(x){return x+1}} } function use(){ return late.add(2)} set(); print(use()); print(use());
const cc=(n)=>{ let k=0; const inc=()=>{k+=n; return k}; return {inc, get v(){return k}} }; const x=cc(3); x.inc(); x.inc(); print(x.v);
for (const k of [2147483646, 2147483647, 2147483648]) { const o = {}; o[k] = 1; const p = { [k]: 2 }; print(o[k], o[String(k)], p[k], p[String(k)], String(k) in o); }
print([-0.5, -0.2, 0.2, -0.6, 0.49999999999999994, -5e-324].map(x => 1 / Math.round(x)).join(), Math.atan2(-Infinity, -3), Math.atan2(1, -0));
