class S { static created=0; #id; w=2; constructor(){ this.#id=S.created++ } get id(){return this.#id} set id(v){this.#id=v} static make(){return new S()} }
class T extends S { h=3; constructor(k){ super(); this.k=k } area(){ return this.w*this.h*this.k } toString(){return `T(${this.k})`} }
const t=new T(2); print(t.area(), t.id, S.created, `${t}`, T.make().id, t instanceof S); t.id=9; print(t.id);
print([3,1,2].sort().join(), [3,1,2,10].sort((a,b)=>a-b), ["b","a"].sort());
let r=0; label: for(let i=0;i<5;i++){ for(let j=0;j<5;j++){ if(j==3) continue label; if(i==3) break label; r+=i*j } } print(r);
function g(){ try{ return 1 } finally { print("fin") } } print(g());
function h(){ for(const x of [1,2,3]){ try{ if(x==2) return x; } finally { print("f",x) } } } print(h());
const fs=[]; for(let i=0;i<3;i++) fs.push(()=>i); print(fs.map(f=>f()));
var m=new Map([["a",1],["b",2]]); m.set("c",3); m.delete("a"); print([...m.keys()], m.size, [...m].length);
print([1,2,3,4].reduce((a,b)=>a+b), [1,[2,[3]]].flat(Infinity), "a-b-c".split("-"), "abc".replace("b","x"));
print(JSON.stringify({a:[1,"x",null,true],b:{c:1.5}}), JSON.stringify(JSON.parse('{"x":[1,2,{"y":"z\\n"}]}')));
