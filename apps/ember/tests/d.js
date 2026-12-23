function A(){ this.q=1; this.list=[]; } A.prototype.add=function(x){ this.list.push(x); return this };
print(new A().add(3).list.length);
var Op={ADD:0,SUB:1}; function run(op){ switch(op){case Op.ADD: return "add"; case Op.SUB: return "sub"; default: throw new Error("bad "+op)} }
print(run(0),run(1)); try{ run(5)}catch(e){print(e.message, e instanceof Error, String(e))}
switch(3){case 1: print(1); case 3: print(3); case 4: print(4); break; case 5: print(5)}
const f=(a,b=a+1,...r)=>a+b+r.length; print(f(1),f(1,2,3,4));
const {p,q:{z=9}={},...rest}={p:1,g:2,h:3}; print(p,z,Object.keys(rest));
let [a1,,b1=7]=[1,2]; print(a1,b1); [a1,b1]=[b1,a1]; print(a1,b1);
