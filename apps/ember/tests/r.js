const t=(...a)=>print(a.join("|"));
const o={toString(){return "obj"},valueOf(){return 5}}; let long="x".repeat(300);
t(`${1}a${2.5}b${o}`,`a${null}${undefined}${true}c`,`${long}${1}é${"\u4e00"}`.length,`é${1}\u4e00${o}`);
let n=0; const f=()=>++n; t(`${f()}-${f()}-${f()}`);
try{`a${1}${Symbol("q")}b`}catch(x){t(x instanceof TypeError)}
class A{x=1;y=this.x+1;static s=4;get g(){return this.x*10}set g(v){this.x=v}}
class B extends A{z=this.y*2;constructor(q){super();this.q=q}} class C extends A{x=7}
for(let i=0;i<5;i++){const l=[new A,new B(i),new C]; for(const k of l){k.g=i; t(JSON.stringify(k),k.g)}}
const mk=(i)=>{const r={}; for(let j=0;j<i%7;j++) r["p"+i+j]=j; r.v=i; r["t"+i]=1; r.w=0; return r};
const all=[]; for(let i=0;i<100;i++) all.push(mk(i)); let s=0; for(let r=0;r<20;r++) for(const k of all){s+=k.v; k.w=r; s+=k.w} t(s);
Object.defineProperty(Object.prototype,"late",{get(){return this.v},configurable:true}); t(all[3].late, all[4]["late"]);
const key="dyn"; Object.prototype.dyn=1; t(all[0][key]); Object.prototype.dyn=2; t(all[0][key]); all[0].dyn=3; t(all[0][key],all[1][key]); delete Object.prototype.dyn; t(all[1][key]);
const it={n:0,[Symbol.iterator](){let i=0;return{next(){return i<3?{done:false,value:i++}:{done:true,value:9}},return(){t("closed");return{}}}}};
t([...it]); for(const q of it){if(q==1)break} const [a,b]=it; t(a,b); t(Math.max(...it));
A.prototype.g2=1; const w=new B(1); t(w.g2); class D extends B{get g(){return super.g+1}}; const d=new D(3); t(d.g); Object.defineProperty(A.prototype,"g",{get(){return 99}}); t(d.g,w.g);
const {p:{q},r:[u,,v],...rest}={p:{q:1},r:[1,2,3],k:4,m:5}; t(q,u,v,JSON.stringify(rest),JSON.stringify({...rest,k:9,z:{...it}.n}));
t("a5"["1"]=="5","5"==="a5"[1],"5">"a5"[1],{5:"five"}["a5"[1]],["a","b"]["1"]);
