class A{ constructor(){this.code=[]; this.f=[]} emit(...w){ this.code.push(...w); return this } n(x){ this.f.push([this.code.length+1,x]); return this.emit(9,0)} }
const a=new A(); a.emit(1,2,3); print(a.code); a.emit(4); a.emit(5,6); print(a.code); a.n("q"); print(a.code, a.f[0]);
const p=new A().emit(0,0,2,0).emit(1).n("z").emit(1,0,0,1,3).f; print(p[0]); for(const [x,y] of p) print(x,y);
const u=[]; u.push(...[1,2],3,...[4]); print(u); print(Math.max(...u)); 
let t=""; for (let i=0;i<4000;i++) t+=String.fromCharCode(32+((i*31)%95)); let h=0; for(let i=0;i<t.length;i++) h=(Math.imul(h,31)+t.charCodeAt(i))|0; print(h);
let v=0; for(let i=0;i<t.length;i++){ const c=t[i]; if(c==="a"||c==="e"||c==="i"||c==="o"||c==="u")v++; } print(v); v=0; for(const c of t) if(c>="0"&&c<="9") v++; print(v);
for(const c of "a5b9") print(c, c>="0", c<="9");
let n=0; for(let i=0;i<30;i++){ print(String(i).length,(i/7).toString(),(i*1.1).toFixed(2),i.toString(16),parseInt("12"+(i&255),10),parseFloat("3.25e"+(i&7)),Number("0.5")+ +(""+i)); }
let m=2147483000; for(let i=0;i<5;i++){ m+=300.5; if(Number.isInteger(m)&&!isNaN(m)) m|=0; print(m) }
