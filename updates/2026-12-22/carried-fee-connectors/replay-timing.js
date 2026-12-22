"use strict";
const result = (() => {
// Exact finite arithmetic for the necessary nine-edge bound; not an existence search.
const mod = (x,m) => (x%m+m)%m;
const assert = (b,s) => { if (!b) throw Error(s); };
const X=190639, C=9*80200, D=9*80203;
assert(X%16===15 && C%16===8 && D%16===3 && X%4===D%4,"raw endpoint residues");
const rows=[];
for(const a of [1,3,5,7]){
 for(const Z of [5,13]){
  for(const epsilon of [0,4]){
   const V=mod(a*a-epsilon,16), inverse=Array.from({length:8},(_,j)=>j).find(j=>mod(j*a,8)===1);
   assert(V%2===1 && (V+Z)%2===0,"necessary integral odd-pair data");
   const W=mod(inverse*V*(V+Z)/2,8), actual=mod(W*W,16), needed=mod(-Z*D,16);
   assert(actual===(Z===5?9:1) && needed===(Z===5?1:9) && actual!==needed,"exact five-step contradiction");
   rows.push({a,Z,V,W,actual,needed});
  }
 }
}
return {rows,necessaryTotalEdgesMod4:1,ruledOutTotalEdges:5,necessaryMinimumTotalEdges:9};
})();
console.log(JSON.stringify(result, null, 2));
