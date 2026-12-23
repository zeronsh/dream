const bytes=new Uint8Array(20); let q=12345; for(let i=0;i<20;i++){ q=(Math.imul(q,1103515245)+12345)>>>0; bytes[i]=q>>>28 } print(bytes);
function frequencies(bytes) { const counts = new Array(256).fill(0); for (let i = 0; i < bytes.length; i++) counts[bytes[i]]++; return counts; }
const c=frequencies(bytes); print(c.slice(0,16)); let nodes=[]; c.forEach((count,symbol)=>{ if(count>0) nodes.push({count,symbol,left:null}) }); print(JSON.stringify(nodes));
nodes.sort((a, b) => b.count - a.count || b.symbol - a.symbol); print(JSON.stringify(nodes));
const t=[]; t[5]={bits:3,length:2}; { const {bits,length}=t[5]; print(bits,length); }
let b=0,h=0; b=(b<<2)|3; b&=(1<<1)-1; print(b); const out=new Uint8Array(4); let at=0; out[at++]=257; out[at++]=b<<3; print(out,at); print(out.subarray(1,2), out.subarray(0,at).length);
let byte=0b1010; for(let bit=3;bit>=0&&at<9;bit--){ const n=(byte>>bit)&1?"r":"l"; print(n) }
for (let i=0;at<5;i++){ at+=2; print(i,at)}
let u=0; do { u+=0.5; if(u===1.5) continue; } while(u<3); print(u);
var W=new Array(64); for(let i=0;i<4;i++) W[i]=(1<<24)*i|(5<<16)|(6<<8)|7; for(let i=4;i<8;i++){ const x=W[i-1]; W[i]=(W[i-4]+(x>>>17|x<<15)^x>>>10)|0 } print(W.slice(0,8));
