var total=0; var table=[3,1]; let index=0; const L=70;
function step(){ total=(total+table[index&1])|0; index++; } function main(){ while(index<L) step(); for(let i=0;i<L;i++) total+=i&1; return total+index } print(main());
