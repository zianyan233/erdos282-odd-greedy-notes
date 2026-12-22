"use strict";
const result=(()=>{
// Exact p317 bracket and native controls: replay-work68.js.
const ck=(b,m)=>{if(!b)throw Error(m);},mod=(a,p)=>(a%p+p)%p;
function gcd(a,b){while(b)[a,b]=[b,a%b];return a;}
function fac(n){const F=[];for(let p=2;p*p<=n;p++)if(n%p===0){F.push(p);while(n%p===0)n/=p;}if(n>1)F.push(n);return F;}
function pow(a,e,p){let r=1;for(a=mod(a,p);e;e=Math.floor(e/2),a=a*a%p)if(e%2)r=r*a%p;return r;}
const P=317,L=Math.ceil((3*P*P-12)/4),U=Math.floor((5*P*P+18)/6),gain=Math.ceil(P*P/12),W=68;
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
 ck(N===129&&j%3===1,"actual p317 work-68 bracket");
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


function pureAudit(r,away){
 const {allowed,act}=mkField(r,away);
 const run=(t,k,S)=>{for(let i=0;i<k;i++)S=act(t+i,t+i+1,S);return S;};
 const shadow=1n<<BigInt(r-1);
 for(let t=0;t<r;t++){
  const f=mod(-t,r);
  const alt=Array.from({length:r},(_,i)=>i).reduce((a,i)=>i%2===0?a|(1n<<BigInt(i)):a,0n);
  for(const mask of [allowed(t),shadow,alt&allowed(t)])for(let L=r;L<2*r;L++){
   const s=mod(L-1-f,r)+1;
   const test=run(t,f,mask)&shadow?run(1,s-1,allowed(1)):0n;
   ck(run(t,L,mask)===test&&run(t,L+r,mask)===test,"first-port/last-port factorization with shared phase");
  }
 }
}
for(const p of [5,7,11,13,17,19,23,29,31,37])pureAudit(p,p<17);
const rs=[5,7,11,13,17,19,23,29,31,37],rev=[13,11,7,5,37,31,29,23,19,17];
const initial=[190338,213222,170771,128055,110612,203188,249176,125484,309145];
const roughCounts=[118,107,203,226,308,100,141,307,202];
const results=[],gates=[];
for(let j=238;j<=262;j+=3){
 const k=results.length,X=run(j,rs),Y=run(j,rev),keys=H=>H.map(h=>h.join()).sort().join("|");
 ck(X.T[0].count===String(initial[k])&&X.T[4].count===String(roughCounts[k]),"fixed start and rough count ledger");
 ck(X.T[0].count===Y.T[0].count&&X.T[4].count===Y.T[4].count&&keys(X.H)===keys(Y.H),
    "independent field order preserves actual surviving head-word language");
 ck(X.H.length===[1,0,0,0,1,0,1,0,0][k],"exact work-68 residual words");
 results.push(X);
}
function latestPortGate(j,r,index,prev,supp,need,pureLen,pureBefore){
 const H=results.find(x=>x.j===j).H[0],n=H.length-1,inv3=pow(3,r-2,r);
 ck(fac(r).join()===String(r)&&H[prev]%r===0&&H[index]%r===0&&H[prev+1]===H[prev]+3,
    "exact prime and physical divided sources");
 ck(H.slice(prev+1,index).every(x=>x%r!==0),"chosen later port is consecutive in this r-coordinate");
 const R=B=>Array.from(new Set(B)).sort((a,b)=>a-b);
 let S=Array.from({length:r},(_,i)=>i),got=null;
 for(let i=prev+1;i<index;i++){
  if(i===prev+1+pureLen)got=S.slice();
  if(i<prev+1+pureLen)ck(H[i+1]===H[i]+3,"actual defect-free initial part of the last-port suffix");
  const t=mod(H[i]*inv3,r),d=mod((H[i+1]-H[i])*inv3,r),c=mod(t+d,r),u=pow(t,r-2,r);
  S=R(S.map(b=>mod(mod(b*(b+c),r)*u,r)).filter(b=>c!==0||b!==0));
 }
 const want=mod(-H[index+1]*inv3,r);
 ck(S.join()===supp.join()&&got.join()===pureBefore.join()&&want===need&&!S.includes(want),
    "exact normalized last-port suffix cannot reach its required residue");
 const A=modWalk(H,r,-1);
 ck(A&&A.edge===index&&A.before.map(b=>mod(b*inv3,r)).sort((a,b)=>a-b).join()===S.join()&&!modBack(H,r,-1),
    "unrestricted-zero full direct image and independent preimage reproduce the local veto");
 const d=H.slice(1).map((h,i)=>[i,H[i],h,h-H[i]]).filter(x=>x[3]!==3);
 gates.push({j,r,previous:[prev,H[prev]],defectFree:pureLen,pureBefore,tailPort:[index,H[index],H[index+1]],d,final:S,want});
}
latestPortGate(238,47,82,28,[38],46,37,[0,46]);
latestPortGate(250,53,108,66,[17,40],52,37,[0,15,52]);
latestPortGate(256,127,108,43,[23,105,109,118],126,60,[0,19,34,57,126]);
const work=9*92+8*4,duration=Math.ceil((gain+work)/3),eq=[];
ck(work===860&&duration===3079,"exact consequent owner duration");
for(let a=L;a<=U-gain;a++)for(let b=a+gain;b<=U;b++)
 if(a%3&&b%3&&mod(b-a,2)===mod(duration,2)&&3*duration-b+a>=work+(a%3===2?4:0)+(b%3===1?2:0))eq.push([a,b]);
ck(JSON.stringify(eq)==="[[75364,83741]]","minimal-duration necessary endpoints");

const X={H:[81460,81463,81398,81401],seed:"103221046657134667570756337957114021000582367957"};
const N=3,A=[BigInt(X.H[0])],B=[BigInt(X.seed)],S=[1n],extra=[];
for(let i=0;i<=N+1;i++){
 const h=A[i],b=B[i];let q=b/h+1n;if(q%2n===0n)q++;
 const c=h*q-b,b1=b*q,f=gcd(c,b*b);
 ck(0n<c&&c<2n*h&&q%2n===1n&&b%2n===1n&&b>=128n*(A[0]<<BigInt(i))**3n,
    "actual raw odd gaps and owner cubic cap");
 if(i<N){
  ck(c===BigInt(X.H[i+1])&&c<=h+3n&&h>=BigInt(L)&&h<=BigInt(U)&&c>=BigInt(L)&&c<=BigInt(U)&&
   f===1n&&gcd(h,b)===1n&&gcd(c,b1)===1n&&[3n,317n].every(r=>b%r===0n&&b1%r===0n)&&
   [2n,5n,7n,11n,13n,17n,19n,23n,29n,31n,53n].every(r=>b%r!==0n&&b1%r!==0n)&&
   [2n,...rough.map(BigInt)].every(r=>q%r!==0n),"literal native guarded work-68 local isolated switch");
 }else extra.push([String(c),String(f)]);
 A.push(c);B.push(b1);S.push(2n*h*S[i]**2n);
}
ck(X.H.slice(1).map((t,i)=>t-X.H[i]).join()==="3,-65,3","exact local middle work: 3+65");
const Qa=i=>4n*B[i]*(B[i]+A[i+1])+2n*A[i]*A[i+2],T=Qa(N)*S[N]**2n;
for(let i=0;i<=N;i++){
 const k=1n<<BigInt(N-i),e=2n*k,C=2n*B[i]+A[i+1];
 ck((4n*Qa(i)-1n)**k*S[i]**e<4n**k*T&&4n**k*T<(4n*Qa(i)+1n)**k*S[i]**e,
    "actual finite Test strict square at one common t");
 ck((2n*C-1n)**e*S[i]**e<2n**e*T&&2n**e*T<(2n*C+1n)**e*S[i]**e&&
    (C-A[i+1])/2n===B[i]&&(B[i]+A[i+1])%A[i]===0n,"literal nearest and raw witness");
}
return {work,duration,eq,results:results.map(x=>({j:x.j,T:x.T,n:x.H.length})),gates,local:{...X,extra,testRanks:4}};
})();
console.log(JSON.stringify(result, (_key,value)=>typeof value==="bigint"?String(value):value, 2));
