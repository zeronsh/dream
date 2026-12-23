class A { constructor(){this.p=5}
 m(l){ let s=0; l.forEach((x) => { s+=x*this.p }); return s }
 n(l){ let s=0; l.forEach((x) => { s+=x; }); this.p=1; return s } 
 o(l){ let s=0; for (const y of l) { l.forEach((x) => { s+=x*this.p*y }); } return s } 
 q(l){ let s=0; l.forEach((x) => { l.forEach((y)=>{s+=x*this.p*y}) });  return s } 
 r(l){ l.forEach((x) => { if (this.p>x) return; l.forEach((y)=>{this.p+=x*this.p*y}) }); while(this.p>5) {this.p--} return this.p } }
const a=new A(); for (const k of ['m','o','q','r','n']) try { console.log(k, a[k]([1,2,3])) } catch(e) { console.log(k, e.message) }
