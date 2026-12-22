"use strict";
const result=(()=>{
// Exact p317 bracket and native controls: replay-work92.js.
const ck=(b,m)=>{if(!b)throw Error(m);},mod=(a,p)=>(a%p+p)%p;
function gcd(a,b){while(b)[a,b]=[b,a%b];return a;}
function fac(n){const F=[];for(let p=2;p*p<=n;p++)if(n%p===0){F.push(p);while(n%p===0)n/=p;}if(n>1)F.push(n);return F;}
function pow(a,e,p){let r=1;for(a=mod(a,p);e;e=Math.floor(e/2),a=a*a%p)if(e%2)r=r*a%p;return r;}
const P=317,L=Math.ceil((3*P*P-12)/4),U=Math.floor((5*P*P+18)/6),gain=Math.ceil(P*P/12),W=92;
const rough=[5,7,11,13],further=[17,19,23,29,31,37];
ck(L===75364&&U===83743&&2*U<3*L&&gain===8375,"exact current p317 owner level and gain");
const compulsory=[];
for(let j=238;j<=263;j++)if(j%3){
 const m=P*j,d=m%3===1?2:1,a=m-d,b=a+3;
 ck(a>U-gain&&b<L+gain&&a%3&&b%3,"all actual gain endpoints span this protected crossing");
 const alternatives=[];
 for(let x=m-3;x<m;x++)for(let y=m+1;y<=x+3;y++)if(x%3&&y%3&&(x+y)%2)alternatives.push([x,y]);
 ck(alternatives.length===1&&alternatives[0].join()===[a,b].join(),"true parity, old3/protected, cap-three crossing");
 compulsory.push({j,H:[a,b]});
}
ck(compulsory.length===18&&compulsory.every((e,i)=>e.H[0]%3===1+i%2),"all 18 ordered class crossings");
function modWalk(H,r,last){
 const n=H.length-1;
 const good=(i,b)=>b!==0||i>last&&H[i]%r!==0;
 const full=i=>Array.from({length:r},(_,b)=>b).filter(b=>good(i,b));
 let S=full(0);
 for(let i=0;i<n;i++){
  const x=H[i],c=H[i+1];
  if(x%r===0){
   if(!S.includes(mod(-c,r)))return {edge:i,head:x,next:c,before:S,need:mod(-c,r)};
   S=full(i+1);
  }else{
   const inv=pow(x,r-2,r),A=S;
   S=[...new Set(A.map(b=>mod(mod(b*(b+c),r)*inv,r)).filter(b=>good(i+1,b)))].sort((a,b)=>a-b);
   if(!S.length)return {edge:i,head:x,next:c,before:A,need:null};
  }
 }
 return null;
}
function modBack(H,r,last){
 const n=H.length-1;
 const allow=(i,b)=>b!==0||i>last&&H[i]%r!==0;
 let C=new Set(Array.from({length:r},(_,b)=>b).filter(b=>allow(n,b)));
 for(let i=n-1;i>=0;i--){
  const x=H[i],y=H[i+1],F=new Set();
  if(x%r===0){const b=mod(-y,r);if(C.size&&allow(i,b))F.add(b);}
  else{
   const inv=pow(x,r-2,r);
   for(let b=0;b<r;b++)if(allow(i,b)&&C.has(mod(mod(b*(b+y),r)*inv,r)))F.add(b);
  }
  C=F;
 }
 return C.size>0;
}




function makeGraph(j){
 const A=P*j-1,B=P*(j+1)+1,N=(B-A+W)/3;
 ck(N===137&&j%3===1,"actual p317 work-92 bracket");
 const rows=[],G=Array.from({length:N+1},()=>[]),F=new Map();
 for(let i=0;i<=N;i++){
  const V=[];
  for(let w=0;w<=W;w+=2){
   if(i<=1&&w!==0||i>=N-1&&w!==W)continue;
   const h=A+3*i-w;
   if(h>=L&&h<=U&&h%3&&h%P)V.push({h,w});
   if(!F.has(h))F.set(h,fac(h).filter(p=>p>2));
  }
  rows.push(V);
 }
 G[1]=[{x:A,y:A+3,w:0,out:[]}];
 for(let i=2;i<=N;i++){
  const E=G[i-1],M=new Map();
  for(const Q of E){
   const {x,y,w}=Q;
   for(const {h:z,w:u} of rows[i]){
    if(u<w||gcd(y,z)!==1)continue;
    const q=-x*z;
    if(y%2===0&&(mod(q,4)!==1||y%4===0&&mod(q,8)!==1)||!F.get(y).every(p=>pow(q,(p-1)/2,p)===1))continue;
    const k=y+","+z;
    if(!M.has(k)){M.set(k,G[i].length);G[i].push({x:y,y:z,w:u,out:[]});}
    Q.out.push(M.get(k));
   }
  }
 }
 return compact(G);
}
function compact(G){
 const N=G.length-1,tag=[];
 for(let i=N;i>=1;i--){
  const M=new Int32Array(G[i].length);M.fill(-1);let k=0;
  for(let j=0;j<G[i].length;j++)if(i===N||G[i][j].out.some(u=>tag[i+1][u]>=0))M[j]=k++;
  tag[i]=M;
 }
 const H=Array.from({length:N+1},()=>[]);
 for(let i=1;i<=N;i++)for(let j=0;j<G[i].length;j++)if(tag[i][j]>=0){
  const T=G[i][j];T.out=T.out.filter(u=>tag[i+1][u]>=0).map(u=>tag[i+1][u]);H[i].push(T);
 }
 return H;
}
function mass(G){
 const N=G.length-1;let S=G[1].map(()=>1n);
 for(let i=1;i<N;i++){
  const T=G[i+1].map(()=>0n);
  for(let j=0;j<S.length;j++)for(const k of G[i][j].out)T[k]+=S[j];
  S=T;
 }
 return S.reduce((a,b)=>a+b,0n);
}
function mkField(r,away){
 const A=(1n<<BigInt(r))-1n,one=1n,tab=new Map(),bits=Array.from({length:r},(_,k)=>1n<<BigInt(k));
 const allowed=c=>away||c===0?A^one:A;
 const moves=Array.from({length:r},(_,x)=>Array.from({length:r},(_,c)=>{
  if(x===0)return null;
  const u=pow(x,r-2,r),m=allowed(c);
  return bits.map((_,b)=>bits[mod(mod(b*(b+c),r)*u,r)]&m);
 }));
 function act(h,c,I){
  h=mod(h,r);c=mod(c,r);
  if(h===0)return I&bits[mod(-c,r)]?allowed(c):0n;
  const k=h*r+c;if(!tab.has(k))tab.set(k,new Map());
  const cache=tab.get(k);if(cache.has(I))return cache.get(I);
  const M=moves[h][c];let R=0n;
  for(let i=0;i<r;i++)if(I&bits[i])R|=M[i];
  cache.set(I,R);
  return R;
 }
 return {allowed,act};
}
function liftField(G,r,away){
 const {allowed,act}=mkField(r,away),N=G.length-1,H=Array.from({length:N+1},()=>[]);
 if(!G[1].length)return H;
 for(let i=0;i<G[1].length;i++){
  const z=G[1][i],q=act(z.x,z.y,allowed(mod(z.x,r)));
  if(q)H[1].push({x:z.x,y:z.y,old:i,q,out:[]});
 }
 for(let i=1;i<N;i++){
  const M=new Map();
  for(const v of H[i]){
   for(const a of G[i][v.old].out){
    const tgt=G[i+1][a],p=act(v.y,tgt.y,v.q);if(!p)continue;
    const k=a+":"+String(p);let b=M.get(k);
    if(b===undefined){b=H[i+1].length;M.set(k,b);H[i+1].push({x:v.y,y:tgt.y,old:a,q:p,out:[]});}
    v.out.push(b);
   }
  }
 }
 return compact(H);
}
function sample(G,limit){
 const N=G.length-1,A=[];
 if(!G[1].length)return A;
 for(const [i,x] of G[1].entries()){
  const S=[x.x,x.y];
  function dfs(k,y){
   if(A.length>=limit)return;
   if(k===N){A.push(S.slice());return;}
   for(const v of G[k][y].out){S.push(G[k+1][v].y);dfs(k+1,v);S.pop();}
  }
  dfs(1,i);
 }
 return A;
}
function run(j,pr){
 let G=makeGraph(j);const T=[{r:0,count:String(mass(G)),nodes:G.reduce((a,b)=>a+b.length,0)}];
 for(const r of pr){
  G=liftField(G,r,r<17);const c=mass(G);T.push({r,count:String(c),nodes:G.reduce((a,b)=>a+b.length,0)});
  if(!c)break;
 }
 return {j,T,H:sample(G,100)};
}




function chi(x,r){const e=pow(x,(r-1)/2,r);return e===r-1?-1:e;}
function checkTwoSteps(r,t){
 const u=pow(t,r-2,r),v=pow(t+1,r-2,r),s=pow(2,r-2,r);
 const eta=mod((2-(t+1)*(t+1))*s,r);
 const V=new Set();
 for(let b=0;b<r;b++){
  const c=mod(mod(b*(b+t+1),r)*u,r);
  V.add(mod(mod(c*(c+t+2),r)*v,r));
 }
 const e=eta===0?(chi(-1,r)===1?(r+3)/4:(r+1)/2):
     (3*r+4+chi(-1,r)-2*chi(eta,r)+2*chi(eta*s,r))/8;
 ck(V.size===e,"exact affine-square reflection collision count at unit pair");
 if(t===1)ck(e===(3*r+4-chi(-1,r)+2*chi(-2,r))/8,"actual post-port phase-one cap");
 return e;
}
for(const r of [5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,127])
 for(let t=1;t+1<r;t++)checkTwoSteps(r,t);
const fields=[5,7,11,13,17,19,23,29,31,37],rev=[13,11,7,5,37,31,29,23,19,17];
const initial=[9653438,11741678,8582000,5631730,5012806,10571164,14034751,5816577,18888144];
const roughCounts=[719,730,1606,1503,1981,675,956,2212,1559],remaining=[2,0,4,0,2,0,0,0,2];
const X=[],G=[];
for(let j=238;j<=262;j+=3){
 const k=X.length,Y=run(j,fields),Z=run(j,rev),keys=H=>H.map(t=>t.join()).sort().join("|");
 ck(Y.T[0].count===String(initial[k])&&Y.T[4].count===String(roughCounts[k]),"fixed head and rough projected counts");
 ck(Y.H.length===remaining[k]&&keys(Y.H)===keys(Z.H)&&Y.T[0].count===Z.T[0].count&&Y.T[4].count===Z.T[4].count,
    "two distinct field orders give same exact head-word residuals");
 X.push(Y);
}
const expect=new Map([
 ["238/77",[59,95,51,[0,47,58],[44],58]],["238/1",[47,90,37,[0,46],[38],46]],
 ["244/73",[43,77,40,[0,7,42],[7],42]],["244/70",[41,92,35,[0,19,40],[4],40]],
 ["244/68",[41,92,33,[0,10,32,40],[4],40]],["244/28",[59,51,28,[0,17,56,58],[30,31],58]],
 ["250/104",[43,110,17,[0,34,39,42],[2,34],42]],["250/48",[61,52,30,[0,16,51,60],[3,48,58],1]],
 ["262/50",[67,62,40,[0,7,29,66],[13,43],66]],["262/48",[43,51,25,[0,17,28,42],[7,12,22],29]]
]);
for(const {j,H:H0} of X)for(const H of H0){
 const d=H.slice(1).flatMap((c,i)=>c===H[i]+3?[]:[[i,c-H[i]]]);
 const [r,i,L,early,last,need]=expect.get(j+"/"+d[0][0]);
 ck(fac(r).join()===String(r),"true prime for port suffix");
 const v=modWalk(H,r,-1);
 ck(v&&v.edge===i&&H[i]%r===0&&!modBack(H,r,-1),"direct full coordinate gate; no absence at added coordinate");
 const k=H.slice(0,i).map((h,j)=>h%r===0?j:-1).filter(j=>j>=0).at(-1)??-1,a=k+1;
 ck(H.slice(a,i).every(h=>h%r),"latest port or actual bracket start to critical divided source");
 ck(H.slice(a,a+L).every((h,o)=>H[a+o+1]===h+3)&&H[a+L+1]!==H[a+L]+3,
    "actual pure-rise contraction precedes all defects in this local cell");
 const iv=pow(3,r-2,r),Q=A=>Array.from(new Set(A)).sort((a,b)=>a-b);
 let S=Array.from({length:r},(_,x)=>x),prefix=null,steps=[];
 const origin=mod(H[a]*iv,r);
 for(let n=a;n<i;n++){
  if(n===a+L)prefix=S.slice();
  const t=mod(H[n]*iv,r),c=mod(H[n+1]*iv,r),it=pow(t,r-2,r);
  const doubles=S.filter(b=>b!==mod(-c-b,r)&&S.includes(mod(-c-b,r))).length;
  ck(doubles%2===0,"quadratic reflection collisions pair exactly");
  const A=Q(S.map(b=>mod(mod(b*(b+c),r)*it,r)));
  const B=A.filter(b=>b!==0||c!==0);
  ck(B.length===S.length-doubles/2-(c===0&&A.includes(0)?1:0),"exact unit edge cardinality debt");
  S=B;
  if(n===a+1&&k>=0){
   ck(origin===1&&S.length===checkTwoSteps(r,1),"analytic two-unit-steps cap reproduced at true +3 port");
  }
  if(n>=a+L&&H[n+1]!==H[n]+3)steps.push([n,S.length]);
 }
 const wanted=mod(-H[i+1]*iv,r);
 ck(prefix.join()===early.join()&&prefix.length<=4&&S.join()===last.join()&&wanted===need&&!S.includes(wanted),
    "bounded live class count after actual blocks and failed normalized port");
 ck(v.before.map(b=>mod(b*iv,r)).sort((x,y)=>x-y).join()===S.join(),"port-reset suffix agrees with full native-image projection");
 G.push({j,d,r,prior:k<0?null:[k,H[k]],origin,pure:L,early,steps,gate:[i,H[i],H[i+1]],last,need});
}
ck(G.length===10,"all work-92 residuals resolved");
const work=9*116+8*4,duration=Math.ceil((gain+work)/3),eq=[];
ck(work===1076&&duration===3151,"new actual p317 gain floor");
for(let a=L;a<=U-gain;a++)for(let b=a+gain;b<=U;b++)
 if(a%3&&b%3&&mod(b-a,2)===mod(duration,2)&&3*duration-b+a>=work+(a%3===2?4:0)+(b%3===1?2:0))eq.push([a,b]);
ck(JSON.stringify(eq)==="[[75364,83741]]","minimal-duration necessary endpoints");

const U0={H:[77554,77557,77534,77471,77474],seed:"2173915245567571317004391635142246741242510224877026560721"};
const N=U0.H.length-1,A=[BigInt(U0.H[0])],B=[BigInt(U0.seed)],S=[1n],extra=[];
for(let i=0;i<=N+1;i++){
 const h=A[i],b=B[i];let q=b/h+1n;if(q%2n===0n)q++;
 const c=h*q-b,b1=b*q,f=gcd(c,b*b);
 ck(0n<c&&c<2n*h&&q%2n===1n&&b%2n===1n&&b>=128n*(A[0]<<BigInt(i))**3n,
    "true raw odd gaps and cubic cap");
 if(i<N){
  ck(c===BigInt(U0.H[i+1])&&c<=h+3n&&h>=BigInt(L)&&h<=BigInt(U)&&c>=BigInt(L)&&c<=BigInt(U)&&
   f===1n&&gcd(h,b)===1n&&gcd(c,b1)===1n&&[3n,317n].every(r=>b%r===0n&&b1%r===0n)&&
   [2n,5n,7n,11n,13n,17n,19n,23n,29n,31n,53n].every(r=>b%r!==0n&&b1%r!==0n)&&
   [2n,...rough.map(BigInt)].every(r=>q%r!==0n),"native local work92 example with all pointwise p317 guards");
 }else extra.push([String(c),String(f)]);
 A.push(c);B.push(b1);S.push(2n*h*S[i]**2n);
}
ck(U0.H.slice(1).map((t,i)=>t-U0.H[i]).join()==="3,-23,-63,3","literal work92 two-defect Turn");
const Qa=i=>4n*B[i]*(B[i]+A[i+1])+2n*A[i]*A[i+2],T=Qa(N)*S[N]**2n;
for(let i=0;i<=N;i++){
 const k=1n<<BigInt(N-i),e=2n*k,C=2n*B[i]+A[i+1];
 ck((4n*Qa(i)-1n)**k*S[i]**e<4n**k*T&&4n**k*T<(4n*Qa(i)+1n)**k*S[i]**e,
    "strict actual finite Test square");
 ck((2n*C-1n)**e*S[i]**e<2n**e*T&&2n**e*T<(2n*C+1n)**e*S[i]**e&&
    (C-A[i+1])/2n===B[i]&&(B[i]+A[i+1])%A[i]===0n,"true nearest denominator witness");
}
return {results:X.map(x=>({j:x.j,T:x.T,n:x.H.length})),G,local:{...U0,extra,testRanks:N+1},work,duration,eq};
})();
console.log(JSON.stringify(result, (_key,value)=>typeof value==="bigint"?String(value):value, 2));
