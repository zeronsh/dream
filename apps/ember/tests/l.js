function P(){} const p={x:1}; function get(o){return o.x} function set(o,v){try{o.x=v}catch(e){}} for(let i=0;i<5;i++){ set(p,i); get(p)} 
P.prototype=p; const q=new P(); print(q.x); for(let i=0;i<5;i++){ get(q) } set(p,42); print(get(q), q.x);
class A{ m(){return 1} } const a=new A(); function c(o){return o.m()} for(let i=0;i<5;i++) c(a); A.prototype.m=function(){return 2}; print(c(a)); a.m=()=>3; print(c(a)); delete a.m; print(c(a));
function add(o){ try{ o.y=1 }catch(e){} return o } for(let i=0;i<5;i++) add({x:1}); const f=Object.freeze({x:1}); add(f); print(f.y); const s=Object.preventExtensions({x:1}); add(s); print(s.y); const z=Object.seal({x:1}); add(z); print(z.y); set(z,9); print(z.x); set(f,9); print(f.x);
Object.prototype.w=5; print(({}).w, get({}), a.w); function gw(o){return o.w} for(let i=0;i<4;i++) gw({}); delete Object.prototype.w; print(gw({}));
const FIVE=5, NAME="ab"; function sw(x){ switch(x){ case FIVE: return "five"; case 6: return "six"; case 7: return 7; case 8: return 8; default: return "none" } } print(sw(5),sw(6),sw(5.0),sw(5.5),sw("5"),sw(100),sw(undefined));
function st(x){ switch(x){ case "ab": return 1; case "cd": return 2; case NAME+"c": return 3 } return 0 } print(st("ab"),st("c"+"d"),st("a"+"bc"),st("x"),st(1));
try{ print(T1); const T1=3 } catch(e){ print(e.name) } { const T2=4; print(T2, typeof T2, `${T2}`, -T2, T2+"a") }
let r=""; for(let i=0;i<300;i++) r+="ab"; print(r.length, r[299], r.slice(100,140)); let u="é€"; for(let i=0;i<30;i++) u+="€x"; print(u.length,u[5],u.charCodeAt(4)); let e1="";e1+="";print(e1==="" , ""+"abc", "abc"+"");
print(Math.max(1,2), Math.abs(-3)); const oldAbs=Math.abs; function ab(x){return Math.abs(x)} for(let i=0;i<5;i++) ab(-1); Math.abs=x=>99; print(ab(-1)); Math.abs=oldAbs; print(ab(-1)); 
const m={abs(x){return 7}}; print(m.abs(1)); for(const v of [1,,3]) print(v); const ta=new Int16Array(5); print(ta.length); function tl(t){return t.length} print(tl(ta),tl([1]),tl("abc"),tl({length:9}),tl(ta));
class B{ constructor(){this.a=1;this.b=2;this.c=3} } class C extends B{ constructor(){ super(); this.d=4;this.e=5;this.f=6 } } const cs=[]; for(let i=0;i<10;i++) cs.push(new C()); print(JSON.stringify(cs[0]), JSON.stringify(cs[9]));
const obj={n:null,u:undefined}; print(obj.zz, obj.n===null, obj.u===undefined); function gz(o){return o.zz} for(let i=0;i<4;i++) gz(obj); obj.zz=3; print(gz(obj));
try { early() } catch(e){ print(e.name) } const LATE=5; function early(){ return LATE } print(early());
