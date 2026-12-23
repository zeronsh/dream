for (const x of [0,-0,1,-1.5,123456,0.000123,1e21,5e-324,1.7976931348623157e308,NaN,Infinity,1/3]) print(x.toExponential(), x.toExponential(0), x.toExponential(4), x.toExponential(20));
try{(1).toExponential(101)}catch(e){print(e instanceof RangeError)}
print(JSON.stringify(JSON.parse('{"a":[1,2,{"b":3}],"c":"x","d":null}',(k,v)=>typeof v==="number"?v+1:v)));
print(JSON.stringify(JSON.parse('[1,{"a":1,"b":2,"3":4},5]',function(k,v){return k==="a"?undefined:v})));
const l=[]; JSON.parse('{"a":[1,{"z":0}],"b":{"c":2}}',function(k,v){l.push(k+":"+JSON.stringify(v)+JSON.stringify(this));return v}); print(l.join("\n"));
try{JSON.parse("{",(k,v)=>v)}catch(e){print(e instanceof SyntaxError)}
