"use strict";
const result = (() => {
// Independent BigInt replay, strict native recurrence followed by raw owner Test.
const ck=(v,s)=>{if(!v)throw Error(s);}, M=(a,p)=>(a%p+p)%p;
function gcd(a,b){while(b)[a,b]=[b,a%b];return a;}
function inv(a,n){let b=n,u=1n,w=0n;a=M(a,n);while(b){const q=a/b;[a,b]=[b,a%b];[u,w]=[w,u-q*w];}ck(a===1n,"unit");return M(u,n);}
function vp(x,p){ck(x>0n,"positive");let e=0;while(x%p===0n){x/=p;e++;}return e;}
function prime(p){if(p<2n)return false;for(let d=2n;d*d<=p;d++)if(p%d===0n)return false;return true;}
const H=[190636n,190639n,80200n,80203n,296n,299n], F=[1n,3n,1n,503n,1n],
 small=[2n,5n,7n,11n,13n,17n,19n,23n], P=[3n,317n,503n], units=[1n,51n,68n];
const table=[
 [2n,13n,512n],[5n,19n,125n],[7n,1n,7n],[11n,1n,11n],[13n,1n,13n],[17n,1n,17n],
 [19n,1n,19n],[23n,1n,23n],[37n,9n,1369n],[139n,29n,19321n],[401n,318n,160801n],
 [577n,61n,332929n],[47659n,47656n,2271380281n],[190639n,27984n,36343228321n]];
for(const [p,r,n] of table){
 const need=1+H.slice(0,-1).reduce((s,h)=>s+vp(h,p),0);
 ck(prime(p)&&r>=0n&&r<n&&n===p**BigInt(need),"one spare digit after all actual head divisors");
}
for(let h of H){for(const [p]of table)while(h%p===0n)h/=p;ck(h===1n,"all actual head factors covered");}
function solveCRT(phase){
 let x=0n,m=1n;const rows=[...table,...phase];
 for(const [p,r,n]of rows){ck(gcd(m,n)===1n&&n%p===0n,"coprime local modulus");x+=m*M((r-x)*inv(m,n),n);m*=n;}
 ck(x>=0n&&x<m&&rows.every(([,r,n])=>M(x,n)===r),"CRT readback");
 return [x+m,m];
}
function tests(A,B,S,k){
 const C=i=>2n*B[i]+A[i+1], Q=i=>4n*B[i]*(B[i]+A[i+1])+2n*A[i]*A[i+2];
 const T=Q(k)*S[k]**2n; // t^(2^(k+1)), one positive t for every tested rank.
 for(let i=0;i<=k;i++){
  const a=1n<<BigInt(k-i),b=2n*a;
  ck(B[i]>=128n*(A[0]<<BigInt(i))**3n&&B[i]%2n===1n&&(B[i]+A[i+1])%A[i]===0n,"owner admissible");
  ck((4n*Q(i)-1n)**a*S[i]**b<4n**a*T&&4n**a*T<(4n*Q(i)+1n)**a*S[i]**b,"strict actual owner Test error < 1/4");
  ck((2n*C(i)-1n)**b*S[i]**b<2n**b*T&&2n**b*T<(2n*C(i)+1n)**b*S[i]**b&&(C(i)-A[i+1])/2n===B[i],"exact raw nearest/witness");
 }
 return k+1;
}
function replay(e,k,exact,expectedQuiet){
 const orders=P.map((p,j)=>p**BigInt(k[j])), powers=P.map((p,j)=>p**BigInt(e[j]));
 const phase=P.map((p,j)=>[p,powers[j]*M(units[j],orders[j]),powers[j]*orders[j]]);
 const [b0,m]=solveCRT(phase);
 ck(exact===null||b0===BigInt(exact),"exact pinned seed");
 let h=H[0],b=b0,g=1n;const A=[h],B=[b],S=[1n],rows=[],fields=[];
 for(let i=0;i<7;i++){
  const q=2n*((b+h)/(2n*h))+1n,gap=h*q-b,f=gcd(gap,b*b),y=gap/f,v=b*q/f;
  ck(h>1n&&gap>0n&&gap<2n*h&&q%2n===1n&&b%2n===1n&&gcd(h,b)===1n,"actual least odd strict nonterminal");
  ck(gcd(y,v)===1n&&gcd(gap,b*q)===f&&v%2n===1n&&(y-h)%2n!==0n,"full fee, primitive reduced output");
  ck(A[i]===g*h&&B[i]===g*b&&q===2n*((B[i]+A[i])/(2n*A[i]))+1n,"independent raw quotient");
  if(i<5){
   ck(h===H[i]&&y===H[i+1]&&f===F[i]&&y<=h+3n&&h<=y**3n,"actual prescribed cubic-safe word");
   ck(small.every(p=>b%p!==0n&&q%p!==0n&&v%p!==0n),"actual avoidance and roughness apart from explicit fee primes");
   for(const [j,p] of P.entries()){
    const t=vp(f,p), E=powers[j],N=orders[j];
    ck(vp(b,p)===e[j]&&vp(v,p)===e[j]&&vp(q,p)===t,"separate exact carried valuation");
    if(e[j]-t>=k[j])ck(M(b/E*inv(h,N),N)===M(v/E*inv(y,N),N),"quiet single step below requested precision");
   }
   const prev=P.map((p,j)=>M(b/powers[j]*inv(h,orders[j]),orders[j]).toString());
   const next=P.map((p,j)=>M(v/powers[j]*inv(y,orders[j]),orders[j]).toString());
   if(i===0)fields.push(prev);fields.push(next);
   if(expectedQuiet)ck(prev.join()===next.join(),"all supplied carried fields really freeze throughout");
  }
  rows.push([String(h),String(y),String(f),P.map(p=>[vp(b,p),vp(q,p),vp(v,p)])]);
  A.push(g*gap);B.push(g*b*q);S.push(2n*A[i]*S[i]**2n);
  ck(A[i]*B[i+1]===B[i]*(B[i]+A[i+1]),"exact owner raw Chain");
  g*=f;h=y;b=v;
 }
 return {seed:String(b0),modulus:String(m),e,k,rows,fields,raw:A.map(String),testRanks:tests(A,B,S,5)};
}
const old=134143442043994133619580037511701331832899999117n;
const sameOld=replay([2,1,1],[1,1,1],"72925081345317786266665605839134679291871626739206856131296269",false);
for(const [j,p]of P.entries()){
 const m=p**BigInt(sameOld.e[j]+1);
 ck(old%m===BigInt(sameOld.seed)%m,"matches original valuation and first unit digit exactly");
}
const bothQuiet=replay([2,1,2],[1,1,1],"31177184082011186106012822036734370404092112112400864885801312269",true);
ck(bothQuiet.fields.every(x=>x.join()==="1,91,435"),"literal quiet fields");
const deeper=replay([6,5,4],[5,5,3],null,true);
for(const [p,j,k]of [[503n,379n,0],[317n,253n,2]]){
 const t=p*j;
 ck(prime(p)&&p>=300n&&t%3n===2n&&H[k]===t-1n&&H[k+1]===t+2n,"exact forced-form wall crossing");
 ck(3n*p*p<=4n*H[k]+12n&&6n*H[k+1]<=5n*p*p+18n,"actual owner Band.level at each guarded bookend");
}
const w1=6n+H[1]-H[3],w2=6n+H[3]-H[5];
ck(w1===110442n&&w2===79910n&&w1%4n===2n&&w2%4n===2n&&(w1+w2)%4n===0n,"two real twists undo");
for(const q of [sameOld,bothQuiet]){
 ck(q.rows.slice(5).map(x=>x.slice(0,3).join()).join(";")==="299,16,27;16,5,3","actual raw lookaheads lie beyond fee-twist specimen");
 ck(q.raw.join()==="190636,190639,240600,240609,446664,451191,651888,611145","actual retained raw scale after both fees");
}
return {sameOld,bothQuiet,deeper,work:[String(w1),String(w2),String(w1+w2)]};
})();
console.log(JSON.stringify(result, null, 2));
