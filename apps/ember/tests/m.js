function f(s,i){ return s.charCodeAt(i) } let r=0; for(let i=0;i<20;i++) r+=f("hello",i%5); print(r, f("héé€",3), f("abc",9), f("abc",-1), f("abc"));
let a=[]; function p(x){ return a.push(x) } for(let i=0;i<9;i++) p(i); print(a.length, p(1), a); const fr=Object.freeze([1]); try{ (function(){ fr.push(2) })() }catch(e){ print(e.name) }
function m(x,y){ return [Math.floor(x),Math.abs(x),Math.sqrt(x),Math.imul(x,y),Math.min(x,y),Math.max(x,y),Math.ceil(x),Math.trunc(x)] } for(let i=0;i<5;i++) m(i,2);
print(m(-1.5,3),"|",m(7,-7),"|",m(-0.2,-0),"|",m(NaN,1),"|",m("4","2"),"|",m(undefined,1)); print(Object.is(Math.min(0,-0),-0), Object.is(Math.max(-0,0),0), Object.is(Math.ceil(-0.5),-0), Object.is(Math.abs(-0),0),Object.is(Math.sqrt(-0),-0));
const mp=new Map([[1,"a"],["k",2],[NaN,3]]); function g(k){ return [mp.get(k),mp.has(k),mp.size] } for(let i=0;i<5;i++) g(1); print(g(1),g("k"),g("K".toLowerCase()),g(NaN),g(2)); mp.delete(1); print(g(1)); const st=new Set([1,2]); function h(k){return st.has(k)} for(let i=0;i<5;i++) h(1); print(h(2),h(3),st.size);
print(String.fromCharCode(65),String.fromCharCode(0x20ac),String.fromCharCode(300)); function sz(o){return o.size} for(let i=0;i<5;i++) sz(mp); print(sz(mp),sz(st),sz({size:4}),sz({}));
class S extends Map{ get(k){ return "own"+super.get(k) } } const s=new S(); s.set(1,2); function gg(o){return o.get(1)} for(let i=0;i<5;i++) gg(mp); print(gg(s));
function tc(s,o){ return s.startsWith(o.x) && s["length"] } for(let i=0;i<5;i++) tc("abc",{x:"a"}); print(tc("abc",{x:"ab"}),tc("abc",{x:"b"}));
