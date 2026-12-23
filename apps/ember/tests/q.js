const show = a => print(JSON.stringify(a));
show([3,1,2].sort((x,y)=>x-y)); show([3,1,2.5,-1,1e300,-1e-5].sort((x,y)=>y-x)); show([3,,1,undefined,2].sort((a,b)=>a-b));
show([3,,1,undefined,20,"b","a10","a1",null].sort()); show([10,9,1,-1,2].sort()); show(["é","e","z","Z","","a","ab","abc","abcd","abcde","abcdf"].sort());
print(Object.is([0,-0].sort((a,b)=>a-b)[1],-0)); print(Object.is([-0,0].sort((a,b)=>a-b)[0],-0));
show([1,NaN,0].sort((a,b)=>a-b).length); show([1,5,3,Infinity,-Infinity].sort((a,b)=>a-b));
const r=Array.from({length:100},(_, i)=>({k:(i*37)%10,i})); show(r.sort((x,y)=>x.k-y.k).map(x=>x.i)); show(r.sort((x,y)=>y.k-x.k||x.i-y.i).map(x=>x.i));
show([3,1,2].toSorted()); show([[2],[10],[1]].sort()); show([true,false,"m"].sort());
class A{constructor(){}}; try{[1,2].map(A)}catch(x){print(x instanceof TypeError)}
show([1,2,3].map(Number)); show(["1","2","3"].map(parseInt)); show([1,2,3].map(function(){return this.q},{q:4})); show([1,2,3].reduce((a,b,i,l)=>a+b*i+l.length,0));
function five(a,b,c,d,x){return x===undefined&&arguments.length}; show([1].map(five));
try{[1,2].forEach(x=>{throw new Error("no"+x)})}catch(x){print(x.message)}
function deep(n){return n==0?0:[n].map(m=>deep(m-1))[0]+1}; print(deep(50));
try{(function f(){[1].map(f)})()}catch(x){print(x instanceof RangeError)}
show(Array.from("abc",(c,i)=>c+i)); show([1,2].map((function(a){return this.z+a}).bind({z:5})));
