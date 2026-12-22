"use strict";
const result=(()=>{
// Exact replay for the second physical repeated word and its distinct wall.
const ck=(x,m)=>{if(!x)throw Error(m);};
const W=[83089n,83092n,83095n,83098n,83101n,83098n,83095n,83092n],k=8;
const P=317n,lo=75364n,hi=83743n,oddHeadPrime=83101n;
const chart={5:[[2,6,3,4],[6,2,3,1]],16619:[[2,6,7968,1133],[6,2,7968,15486]],20773:[[1,7,1596,6684],[7,1,1,20767]],41549:[[3,5,1,6],[5,3,12385,6120]],83089:[[0,0,14436,33293]],83101:[[4,4,13135,5483]]};
const small={7:1,11:3,13:3},extSmall=[5n,7n,11n,13n];
const qExit={83104:[12298,15279],83000:[6640,44071]},constant={19:1n,23:3n,47:6n,29:1n,31:1n,53:1n,83:2n};
const md=(x,m)=>(x%m+m)%m;
function gcd(a,b){while(b)[a,b]=[b,a%b];return a;}
function iv(x,m){let a=md(x,m),b=m,s=1n,t=0n;while(b){const q=a/b;[a,b]=[b,a-q*b];[s,t]=[t,s-q*t];}ck(a===1n,"unit");return md(s,m);}
function val(a,p){ck(a!==0n,"nonzero valuation");let e=0;while(a%p===0n){a/=p;e++;}return e;}
function fac(a){const R=[];for(let d=2n;d*d<=a;d++)if(a%d===0n){R.push(d);while(a%d===0n)a/=d;}if(a>1n)R.push(a);return R;}
const src=[...new Set(W.flatMap(fac))];
ck(src.sort((x,y)=>Number(x-y)).join()==="2,5,16619,20773,41549,83089,83101","correct source factors");
ck(fac(P).join()===String(P)&&fac(83104n).join()==="2,7,53"&&fac(83000n).join()==="2,5,83","actual prime, up and down exit factors");
ck((3n*P*P-12n+3n)/4n===lo&&(5n*P*P+18n)/6n===hi,"owner exact level endpoints");
function ls(b,h,c,p,m,opt={}){
 const d=p**BigInt(val(h,p)),n=m/d;
 ck(n>=p&&((b+c)%d)===0n,"valid local denominator division");
 const q=md((b+c)/d*iv(h/d,n),n);
 if(p===2n||opt.rough||opt.protected)ck(q%p!==0n,"old prime, odd, or rough label unit");
 if(opt.protected)ck(b%p===0n,"old guarded prime stays present");
 if(opt.rough||p===2n||(h*c)%p===0n)ck(b%p!==0n,"reduced or small-prime denominator");
 const B=md(b*q,n);
 if(c%p===0n)ck(B%p!==0n,"actual targeting prime cannot already divide denominator");
 return {b:B,m:n};
}
function psi(a,b,x,m,dd=false){
 let z=md((W[a]*x-W[(a+1)%k])*x,m),d=md(2n*W[a]*x-W[(a+1)%k],m);
 for(let j=(a+1)%k;j!==b;j=(j+1)%k){const c=W[(j+1)%k],u=iv(W[j],m);d=md(d*(2n*z+c)*u,m);z=md(z*(z+c)*u,m);}
 return dd?d:z;
}
for(const [sp,R] of Object.entries(chart)){
 const p=BigInt(sp);
 const J=W.map((h,j)=>h%p===0n?j:-1).filter(x=>x>=0);
 ck(fac(p).join()===String(p)&&J.join()===R.map(x=>x[0]).join(),"all and only actual odd ports");
 for(let i=0;i<R.length;i++){
  const [a,b,x,d]=R[i];
  ck(R[(i+1)%R.length][0]===b&&psi(a,b,BigInt(x),p)===md(-W[(b+1)%k],p)&&psi(a,b,BigInt(x),p,true)===BigInt(d)&&d%Number(p),"literal simple cyclic port");
 }
}
function rwalk(b,A,p){for(let j=0;j+1<A.length;j++){const h=A[j],c=A[j+1];b=md(b*(b+c)*iv(h,p),p);}return b;}
const Fheads=W.concat(W[0]),crestWalk=W.slice(0,5);
for(const [p0,b0] of Object.entries(small)){
 const p=BigInt(p0);let b=BigInt(b0),m=p;
 for(let j=0;j<8;j++)({b,m}=ls(b,W[j],W[(j+1)%8],p,m,{rough:true}));
 ck(b===BigInt(b0),"nonzero rough small fixed witness");
}
const capture={};
for(const p of [29n,31n]){
 let S=Array.from({length:Number(p)},(_,i)=>BigInt(i));const A=[];
 for(let q=0;q<4;q++){S=[...new Set(S.map(b=>rwalk(b,Fheads,p)))].sort((a,b)=>Number(a-b));A.push(S.map(Number));}
 ck(A.at(-1).join()==="0","universal actual capture within four laps");capture[p]=A;
}
ck(JSON.stringify(capture)===""+JSON.stringify({29:[[0,3,9,10,12,15,22],[0,3,10,22],[0,22],[0]],31:[[0,1,11,14,21,23,29],[0,11,14,21],[0,21],[0]]}),"exact complete captured-prime image tables");
const shadow=[];
for(const p of [19n,23n,47n]){
 const x=constant[p],b=rwalk(x,crestWalk,p);
 ck(rwalk(x,Fheads,p)===x&&x!==0n,"the earlier word's blocking primes need not be born here");
 for(const c of [83104n,83000n])ck(rwalk(b,[W[4],c],p)!==0n,"same nonzero old-vs-new contrast even after departure");
 shadow.push([Number(p),Number(x),Number(b)]);
}
const seen={};
for(const p of [53n,83n]){
 let b=constant[p],S=new Map(),V=[];while(b&&!S.has(b)){S.set(b,V.length);V.push(b);b=rwalk(b,Fheads,p);}
 ck(b!==0n,"new exit factor permits nonzero true orbit for arbitrarily many laps");
 seen[p]=[V.map(Number),Number(b)];
}
function lp(p,R,N){
 let q=R.map(x=>BigInt(x[2])),s=p;
 for(let n=1;n<N;n++){
  const m=s*p;
  q=q.map((x,j)=>{const [i,t,,d]=R[j],e=md(psi(i,t,x,m)-W[t]*q[(j+1)%R.length]+W[(t+1)%k],m);
   ck(e%s===0n,"exact prior simultaneous solution");return x+s*md(-e/s*iv(BigInt(d),p),p);
  });s=m;
 }
 if(R[0][0]===0)return md(W[0]*q[0]-W[1],s);
 return psi(R.at(-1)[0],0,q.at(-1),s);
}
function rootLift(p,N,b,f,d){
 ck(md(f(b,p),p)===0n&&md(d,p)!==0n,"true starting simple root");
 let s=p;
 for(let i=1;i<N;i++){const m=s*p,e=md(f(b,m),m);ck(e%s===0n,"prior inverse precision");b+=s*md(-e/s*iv(d,p),p);s=m;}
 return md(b,s);
}
function special(L,N,c){
 const r=oddHeadPrime,m=r**BigInt(N),R=chart[r],x=qExit[c][0],d=qExit[c][1];
 ck(psi(4,4,BigInt(x),r)===md(-c,r)&&psi(4,4,BigInt(x),r,true)===BigInt(d),"actual altered last port");
 let q=BigInt(x);
 for(let j=L-2;j>=0;j--){
  const b=r*q-W[5];q=rootLift(r,N-j-1,BigInt(R[0][2]),(u,m)=>psi(4,4,u,m)-b,BigInt(R[0][3]));
 }
 let B=md(r*q-W[5],m), z=lp(r,R,1),V=[];
 for(let i=0;i<4;i++){V.push(z);z=rwalk(z,[W[i],W[i+1]],r);}
 ck(B%r===z,"usual residue on the first physical crest before next port");
 for(let i=3;i>=0;i--){const h=W[i],a=W[i+1],t=B,v=V[i];B=rootLift(r,N,v,(u,m)=>u*(u+a)-h*t,2n*v+a);}
 return B;
}
let a2=19n,m2=1n<<19n,s2=7,S2=[];
for(let j=0;j<8;j++){
 const h=W[j],c=W[(j+1)%8],d=val(2n*a2+c,2n),e=val(h,2n);S2.push([s2,d,e]);
 ck(s2>d,"true ball increment dominated by its linear term in each edge");s2+=d-e;
 ({b:a2,m:m2}=ls(a2,h,c,2n,m2));
}
ck(S2.map(x=>x[1]).join()==="1,0,4,0,4,0,1,0"&&s2===11&&md(a2,128n)===19n,"second word physical 2-adic contraction, plus four digits");
function crt(x,n,b,m){return [x+n*md((b-x)*iv(n,m),m),n*m];}
function fixedR(r,N,L,exit){
 if(r===2n)return 19n;
 if(r===3n||r===P)return r;
 if(exit&&r===oddHeadPrime)return special(L,N,exit);
 if(r in chart)return lp(r,chart[r],N);
 if(r in small)return BigInt(small[r]);
 return constant[r];
}
function witness(L,exit=null){
 const A=[];for(let i=0;i<L;i++)A.push(...W);
 if(exit)A.push(...crestWalk,exit); else A.push(W[0]);
 const primes=[...new Set([...A.flatMap(fac),...extSmall,3n,P,...Object.keys(constant).map(BigInt)])];
 let x=0n,n=1n;const cert=[];
 for(const r of primes){
  const N=1+A.slice(0,-1).reduce((s,h)=>s+val(h,r),0),m=r**BigInt(N+((r===3n||r===P)?1:0)),
  b=fixedR(r,Math.max(N,7*(r===2n)),L,exit);
  ck(b!==undefined,"all required prime charts");
  [x,n]=crt(x,n,b,m);cert.push([r,m]);
 }
 const floor=128n*A[0]**3n;x+=n*(x<floor?(floor-x+n-1n)/n:0n);
 const tr={};
 for(const [r,n] of cert){
  let b=md(x,n),m=n;const stat=[Number(b%r)];
  for(let j=0;j+1<A.length;j++){
   ({b,m}=ls(b,A[j],A[j+1],r,m,{rough:extSmall.includes(r),protected:r===3n||r===P}));
   stat.push(Number(b%r));
  }
  if(r===19n||r===23n||r===47n)ck(stat.every(Boolean),"old W capture absent throughout new tape");
  if(r===29n||r===31n){ck(stat[0]===1,"captured prime starts absent");if(L>=4)ck(!stat[8*L]&&!stat.at(-1),"actual prime is born and inherited by end");tr[r]=stat.indexOf(0);}
 }
 for(let j=0;j<A.length;j++){
  const h=A[j],c=A[j+1];ck(h>=lo&&h<=hi&&h%P&&h%3n,"literal p317 pointwise guards");
  if(c)ck(c<2n*h&&c<=h+3n&&h<=c**3n&&gcd(h,c)===1n&&(h+c)%2n===1n,"primitive cap, positivity, parity and cubic floor");
 }
 return {x,A,tr,L,exit};
}
function direct(rec){
 const {A}=rec;let B=rec.x;const D=[B];
 for(let j=0;j+1<A.length;j++){
  const h=A[j],c=A[j+1];let q=B/h+1n;if(!(q&1n))q++;
  const R=h*q-B,f=gcd(R,B*B);
  ck(R===c&&f===1n&&gcd(R,B*q)===1n&&gcd(h,B)===1n&&B%2n===1n,"native integer floor and full fee");
  ck(gcd(q,2n*5n*7n*11n*13n)===1n&&B%951n===0n&&B>=128n*(A[0]<<BigInt(j))**3n,"native integer guards and true cubic raw cap");
  B=B*q;D.push(B);
 }

 // Add the actual extra RAW gap only as the final power-test center.
 const H=A.concat(),M=A.length-1;
 let q=B/H[M]+1n;if(!(q&1n))q++;H.push(H[M]*q-B);
 const C=D.map((b,i)=>2n*b+H[i+1]),T=4n*H.reduce((a,b)=>a>b?a:b);
 for(let i=0;i<M;i++){
  const d=1n<<BigInt(M-i);let K=C[M];
  for(let j=i;j<M;j++)K*=(2n*H[j])**(1n<<BigInt(M-1-j));
  ck((T*C[i]-1n)**d<T**d*K&&T**d*K<(T*C[i]+1n)**d,"one shared strict finite real Test chart");
 }
 return {bits:B.toString(2).length,last:Number(A.at(-1)),extraRaw:String(H.at(-1)),strictTests:M};
}
const bare=witness(1),shortL=witness(4,83000n),shortU=witness(4,83104n),Llong=witness(350,83000n);
const born=shortL.tr;
ck(born[29]===24&&born[31]===14&&shortU.tr[29]===24&&shortU.tr[31]===14,"actual birth indices on both distinct finite tapes");
const top=(5n*P*P+5n)/6n;
ck(top===83741n&&83576n===31n*2696n&&83577n%3n===0n&&83578n===29n*2882n,"genuinely different obligatory class direction wall");
ck(36n*BigInt(Llong.A.length-1)>=P*P,"one finite lower seed attains numerical Band duration only");
const concise=({x,A,tr,L,exit},keep=true)=>({L,exit:String(exit),rows:A.length-1,last:Number(A.at(-1)),tr,seed:keep?String(x):String(x).slice(0,20)+"…"+String(x).slice(-20),digits:String(x).length});
return {capture,shadow,seen,chart2:S2,direct:direct(bare),one:concise(bare),lower:concise(shortL),upper:concise(shortU),long:concise(Llong,false)};
})();
console.log(JSON.stringify(result, (_key,value)=>typeof value==="bigint"?String(value):value, 2));
