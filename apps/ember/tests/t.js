const w=(x,g)=>print(JSON.stringify(x,null,g));
const o={b:1,a:"q\"\\\n\u0001é\u4e00",n:-0,m:-2147483648,u:undefined,f(){},s:Symbol("x"),d:1.5,e:1e300,i:Infinity,l:[undefined,()=>1,null,true],z:{}};
w(o);w(o,2);w({2:1,1:2,b:3});w({a:undefined});w({a:undefined},1);w({get g(){return 5},h:1});w([[],{},[{}]],1);
class P{#p=1;q=2;toJSON(k){return {k:1,v:this.q}}}; w(new P);w({x:new P});
class Q{#p=1;q=2}; w(new Q); const y={a:{toJSON(){delete y.b; return 1}},b:2,c:3}; w(y);
const big={}; for(let i=0;i<50;i++) big["k"+i]=i; w(big);
for (const t of ['{"a":1,"a":2}','{"1":1,"0":2,"":3,"01":4}','[0,-0,-5,00]','[01]','[1.,2]','[1.5e3,123456789,1234567890,12345678901,-1]','{"a\\u0062":1}','{"é":1}','[1 , 2 ]','{"a" :1 , "b": [ ] }','[1','1','"x','{"a"}','[1e]','{"a":1,}','[tru]','12a'] ){ try{const v=JSON.parse(t); print(t,JSON.stringify(v),Object.is(v[1],-0))}catch(e){print(t,e instanceof SyntaxError)} }
const cyc={};cyc.c=cyc;try{w(cyc)}catch(e){print(e instanceof TypeError)}
