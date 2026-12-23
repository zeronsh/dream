function j(a,b){ return a+b } for(let i=0;i<5;i++) j("a",i); print(j("a",5),j(5,"a"),j(1,2),j("x","y"),j(-2147483648,"!"),j(2147483647,"!"),j(1e9,""),j(999999999,""),j(10,""),j(1.5,"z"),j(undefined,"q"),j([],"w"));
const o={}; function K(){ this.a=1; this.b=2; } print(JSON.stringify(new K())); let s=""; for(let i=0;i<200;i++) s+=i; print(s.length,s);
print("abc"===("ab"+"c"), ("a".repeat(30)+"b")===("a".repeat(30)+"c"), ("a".repeat(30)+"b")===("a".repeat(30)+"b"), "ab".slice(1)==="b");
