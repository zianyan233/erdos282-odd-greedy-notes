"use strict";
const result=(()=>{
// Native rapid transit and independent checks of the p317 global work bound.
const yes=(b,msg)=>{if(!b)throw Error(msg);}, mod=(a,p)=>(a%p+p)%p;
const p=317,L=Math.ceil((3*p*p-12)/4),U=Math.floor((5*p*p+18)/6),G=Math.ceil(p*p/12);
yes(L===75364&&U===83743&&2*U<3*L&&G===8375,"exact p317 Band constants");
function gcd(a,b){while(b)[a,b]=[b,a%b];return a;}
function factors(n){
 const F=[];for(let j=2;j*j<=n;j++)if(n%j===0){F.push(j);while(n%j===0)n/=j;}
 if(n>1)F.push(n);return F;
}
function pow(a,e,m){let r=1;for(a=mod(a,m);e;e=Math.floor(e/2),a=a*a%m)if(e%2)r=r*a%m;return r;}
const crossing=[];
for(let j=238;j<=263;j++)if(j%3){
 const m=j*p,d=mod(m,3);
 const H=d===1?[m-2,m+1]:[m-1,m+2];
 yes(L===75364&&U-G<H[0]&&H[1]<L+G&&H[1]-H[0]===3,"both extremes really straddle every listed guarded edge");
 let n=0;
 for(let a=m-3;a<m;a++)for(let b=m+1;b<=a+3;b++)if(a%3&&b%3&&b-a===3){
  yes(a===H[0]&&b===H[1],"only allowed protected upward crossing");n++;
 }
 yes(n===1&&H[0]%3===H[1]%3,"unique physical same-class crossing");
 crossing.push([j,...H,H[0]%3]);
}
yes(crossing.length===18&&crossing.every((x,i)=>x[3]===1+i%2),"actual ordered compulsory class pattern");
const WL=9*14+8*4,steps=Math.ceil((G+WL)/3);
yes(WL===158&&steps===2845,"global signed-work consequence");
const equality=[];
for(let a=L;a<=U-G;a++)for(let b=a+G;b<=U;b++){
 if(a%3===0||b%3===0||(b-a)%2!==steps%2)continue;
 const w=3*steps-b+a,need=WL+(a%3===2?4:0)+(b%3===1?2:0);
 if(w>=need)equality.push([a,b,w]);
}
yes(JSON.stringify(equality)==="[[75364,83741,158]]","unique equality-compatible endpoints");

const F=new Map();
function okWord(H){
 if(H.some(x=>x<L||x>U||x%3===0||x%p===0))return false;
 for(let i=0;i+1<H.length;i++){
  const [x,y]=H.slice(i,i+2);
  if(gcd(x,y)!==1||(x+y)%2===0||y>x+3)return false;
 }
 for(let i=1;i+1<H.length;i++){
  const [x,y,z]=H.slice(i-1,i+2),d=-x*z;
  if(y%2===0&&(mod(d,4)!==1||(y%4===0&&mod(d,8)!==1)))return false;
  if(!F.has(y))F.set(y,factors(y).filter(r=>r>2));
  if(!F.get(y).every(r=>pow(d,(r-1)/2,r)===1))return false;
 }
 return true;
}
const shorts=[
 ["isolated +1",[-3,0,1,4]],
 ["isolated -5",[-3,0,-5,-2]],
 ["-3 then +1",[0,3,0,1,4]],
 ["+1 then -3",[-3,0,1,-2,1]],
 ["+1,-1,+1",[-3,0,1,0,1,4]]
];
const check=[];
for(const [label,J] of shorts){
 let inBox=0,pass=0;
 for(let x=L;x<=U;x++)if(x%3===1){
  const H=J.map(u=>x+u);
  if(H.every(h=>L<=h&&h<=U&&h%3&&h%p))inBox++;
  if(okWord(H))pass++;
 }
 yes(pass===0,"independent complete finite triple check for "+label);check.push([label,inBox,pass]);
}

const A=Array.from({length:38},(_,j)=>82999+3*j),H=A.map(BigInt);
const old=[3,317],forbid=[5,7,11,13,17,19,23,29,31,53],used=[...new Set([...A.flatMap(factors),2,...old,...forbid])].sort((a,b)=>a-b);
function inv(a,m){
 let b=m,u=1n,v=0n;a=mod(a,m);while(b){const q=a/b;[a,b]=[b,a-q*b];[u,v]=[v,u-q*v];}
 yes(a===1n,"ordinary CRT unit");return mod(u,m);
}
function val(x,p){let r=0;while(x%p===0){x/=p;r++;}return r;}
let b=0n,m=1n;const audit=[];
for(const r of used){
 const N=1+A.slice(0,-1).reduce((a,h)=>a+val(h,r),0);
 const P=BigInt(r),s=P**BigInt(N),a=old.includes(r)?0n:s-3n;
 b+=m*mod((a-b)*inv(m,s),s);m*=s;audit.push([r,N,s,a]);
}
const floor=128n*H[0]**3n;
if(b<floor)b+=m*((floor-b+m-1n)/m);
const expected="370869813961215971812060601218717538195742459245024143140060975503653597582631284823184649634441721799056694164886969779857010747557559080433609478494930032106107284628545822011770048827968365043320908562970197276552537104341179701060713804241195591621972737357417841526432847708929220287765045463831651711676968068866061350805176319999999997";
yes(String(b)===expected&&used.length===57,"one exact common native integer seed and all relevant primes");
for(const [r,N,s,x] of audit){
 const P=BigInt(r);let v=b%s,k=s;
 yes(v===x,"CRT readback");
 for(let j=0;j+1<H.length;j++){
  const h=H[j],c=H[j+1],d=P**BigInt(val(A[j],r));k/=d;
  yes(k>=P&&(v+c)%d===0n,"legality preserved under actual precision loss");
  const q=mod((v+c)/d*inv(h/d,k),k);
  v=mod(v*q,k);
  if(old.includes(r))yes(v%P===0n&&q%P!==0n,"actual old prime chart");
  else yes(q%P===1n&&v===mod(-3n,k),"fixed signed shadow determines the same exact residue path");
 }
}
yes(A.every((h,j)=>h>=L&&h<=U&&h%3===1&&h%p&&(!j||h===A[j-1]+3)),"native head placement, cap and all level guards");
yes(A[0]===82999&&A[36]===83107&&A[37]===83110,"literal entry, exit, and raw look-ahead");
const entry=A.slice(0,37).findIndex(h=>h>=83000),out=A.slice(0,37).findIndex(h=>h>83104);
yes(out-entry-1===34&&A[18]===83053&&A[19]===83056,"sharp confined count and actual protected inner crossing");
// Independently expand the first 6 whole native steps; the remaining steps
// are verified by the exhaustive factor-precision induction above.
let B=b;const exact=[];
for(let j=0;j<6;j++){
 let q=B/H[j]+1n;if(q%2n===0n)q++;
 const c=H[j]*q-B,f=gcd(c,B*B);
 yes(c===H[j+1]&&f===1n&&gcd(c,B*q)===1n&&gcd(B,H[j])===1n,"literal positive quotient, full odd fee and reduced next over integers");
 B*=q;exact.push([A[j],A[j+1],Number(f)]);
}
// A quick analytic finite normalization upper check with one true lookahead:
// 4*Hmax*(8*Hmax^2+2*Hmax)<2*128*H0^3 suffices for one 4*Hmax denominator window.
const hm=H.at(-1);
yes(4n*hm*(8n*hm*hm+2n*hm)<2n*floor,"terminal-centre backward strict window bound is uniform over this positive raw prefix");
return {crossing,equality,WL,steps,check,exact,seed:String(b),modulus:String(m),entry,out,lookahead:A.at(-1),primes:used};
})();
console.log(JSON.stringify(result, (_key,value)=>typeof value==="bigint"?String(value):value, 2));
