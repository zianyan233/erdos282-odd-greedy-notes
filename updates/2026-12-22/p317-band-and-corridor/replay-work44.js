"use strict";
const result=(()=>{
// Exact p317 bracket and native controls: replay-work44.js.
const ck=(b,m)=>{if(!b)throw Error(m);},mod=(a,p)=>(a%p+p)%p;
function gcd(a,b){while(b)[a,b]=[b,a%b];return a;}
function fac(n){const F=[];for(let p=2;p*p<=n;p++)if(n%p===0){F.push(p);while(n%p===0)n/=p;}if(n>1)F.push(n);return F;}
function pow(a,e,p){let r=1;for(a=mod(a,p);e;e=Math.floor(e/2),a=a*a%p)if(e%2)r=r*a%p;return r;}
const P=317,L=Math.ceil((3*P*P-12)/4),U=Math.floor((5*P*P+18)/6),gain=Math.ceil(P*P/12),W=44;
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
const facts=new Map();
function tri(x,y,z){
 const d=-x*z;if(y%2===0&&(mod(d,4)!==1||(y%4===0&&mod(d,8)!==1)))return false;
 if(!facts.has(y))facts.set(y,fac(y).filter(r=>r!==2));
 return facts.get(y).every(r=>pow(d,(r-1)/2,r)===1);
}
function project(j){
 const A=P*j-1,B=P*(j+1)+1,N=(B-A+W)/3;
 ck(j%3===1&&N===121,"actual work-44 bracket endpoints and 121 total physical edges");
 const H=[];
 for(let i=0;i<=N;i++){
  const V=[];
  for(let w=0;w<=W;w+=2){
   if((i<=1&&w!==0)||(i>=N-1&&w!==W))continue;
   const h=A+3*i-w;
   if(L<=h&&h<=U&&h%3&&h%P)V.push([h,w]);
  }
  H.push(V);
 }
 const words=[],memo=new Map(),nodes=[A,A+3];
 function grow(i,x,y,w){
  const tag=[i,x,y].join();if(memo.has(tag))return memo.get(tag);
  let v=0n;
  if(i===N)v=1n;
  else for(const [z,u] of H[i+1]){
   if(u>=w&&gcd(y,z)===1&&tri(x,y,z))v+=grow(i+1,y,z,u);
  }
  memo.set(tag,v);return v;
 }
 function enumerate(i,x,y,w){
  if(i===N){words.push(nodes.slice());return;}
  for(const [z,u] of H[i+1])if(u>=w&&gcd(y,z)===1&&tri(x,y,z)&&grow(i+1,y,z,u)){
   nodes.push(z);enumerate(i+1,y,z,u);nodes.pop();
  }
 }
 const fwd=grow(1,A,A+3,0);enumerate(1,A,A+3,0);
 // An independent backward count validates complete enumeration from both physical anchors.
 const back=new Map();
 function reverse(i,y,z,w){
  const k=[i,y,z].join();if(back.has(k))return back.get(k);
  let v=0n;
  if(i===0)v=(y===A&&z===A+3)?1n:0n;
  else for(const [x,u] of H[i-1]){
   if(u<=w&&gcd(x,y)===1&&tri(x,y,z))v+=reverse(i-1,x,y,u);
  }
  back.set(k,v);return v;
 }
 const rev=reverse(N-1,B-3,B,W);
 ck(fwd===rev&&fwd===BigInt(words.length),"forward enumeration agrees with independent reverse anchored count");
 for(const Q of words){
  ck(Q.length===N+1&&Q[0]===A&&Q[1]===A+3&&Q[N-1]===B-3&&Q[N]===B,
     "same actual bookends with correct row count");
  ck(Q.slice(1).reduce((s,h,i)=>s+3-h+Q[i],0)===W,"true single-word signed work");
 }
 return words;
}
// "last" is the last index at which future protected crossings require r absent.
// When r divides a physical head, reduction already rules out zero, independently.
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


function template(w,s){
 const N=w/2,I=Array.from({length:N-1},(_,j)=>j+1).filter(i=>(s+i)%3),V=[];
 for(let m=0;m<(1<<I.length);m++){
  const U=[0,...I.filter((_,j)=>m>>j&1),N],d=U.slice(1).map((u,j)=>3-2*(u-U[j])),Z=[-3,0];
  for(const v of d)Z.push(Z.at(-1)+v);Z.push(Z.at(-1)+3);
  const Tags=Array.from({length:8},(_,i)=>s+3*i).filter(a=>Z.slice(1,-1).every((y,i)=>{
   if(mod(a+y,2))return true;
   const e=-(a+Z[i])*(a+Z[i+2]);return mod(e,4)===1&&(mod(a+y,4)!==0||mod(e,8)===1);
  }));
  if(Tags.length)V.push({d,Z,Tags});
 }
 return V;
}
const TL=new Map([[20,1],[24,1],[24,2],[4,2],[44,1]].map(([w,s])=>[w+"_"+s,template(w,s)]));
const phases=[[[44,1]],[[24,1],[20,1]],[[20,1],[24,2]],[[20,1],[4,2],[20,1]]];
function blocks(h){
 const V=[];
 let live=false;
 for(let i=0;i+1<h.length;i++){
  const d=h[i+1]-h[i];
  if(d===3){live=false;continue;}
  if(!live)V.push({i,W:0,len:0,start:h[i]%3,end:null,d:[]});
  const g=V.at(-1);g.W+=3-d;g.len++;g.end=h[i+1]%3;g.d.push(d);live=true;
 }
 return V;
}
function blockProject(j){
 const A=P*j-1,B=P*(j+1)+1,N=(B-A+W)/3,all=[],place=new Map(),good=new Map();
 const allowed=x=>L<=x&&x<=U&&x%3&&x%P;
 function triples(H){
  if(!H.every(allowed)||!H.slice(1).every((x,i)=>gcd(x,H[i])===1))return false;
  for(let i=1;i+1<H.length;i++){
   const x=H[i-1],y=H[i],z=H[i+1],d=-x*z;
   if(y%2===0&&(mod(d,4)!==1||y%4===0&&mod(d,8)!==1))return false;
   if(!good.has(y))good.set(y,fac(y).filter(r=>r!==2));
   if(!good.get(y).every(r=>pow(d,(r-1)/2,r)===1))return false;
  }
  return true;
 }
 function locations(w,s,before){
  const k=[w,s,before].join();
  if(place.has(k))return place.get(k);
  const V=[];
  for(const t of TL.get(w+"_"+s))for(let i=1;i+t.d.length<N;i++){
   const x=A+3*i-before;
   if(!t.Tags.includes(mod(x,24)))continue;
   const H=t.Z.map(v=>v+x);
   if(triples(H))V.push({i,d:t.d,end:i+t.d.length});
  }
  place.set(k,V);return V;
 }
 for(const F of phases){
  function rec(k,lower,pre,V){
   if(k===F.length){
    ck(pre===W,"whole phase budget");
    const D=Array.from({length:N},()=>3);
    for(const b of V)b.d.forEach((x,l)=>D[b.i+l]=x);
    const H=[A];for(const d of D)H.push(H.at(-1)+d);
    if(H.at(-1)===B&&H.every(allowed))all.push(H);
    return;
   }
   const [w,s]=F[k];
   for(const b of locations(w,s,pre))if(b.i>=lower)rec(k+1,b.end+1,pre+w,V.concat(b));
  }
  rec(0,1,0,[]);
 }
 ck(new Set(all.map(H=>H.join())).size===all.length,"unique independent block representation");
 return all;
}


const orders=[
 [[44,1,2]],
 [[24,1,1],[20,1,2]],
 [[20,1,2],[24,2,2]],
 [[20,1,2],[4,2,1],[20,1,2]]
];
const tags=new Set(orders.map(x=>JSON.stringify(x)));
const expected=[
 [3075,166,1941,968,15,3,12,0],
 [3061,196,1584,1281,14,4,4,6],
 [2752,143,1617,992,26,16,10,0],
 [2397,156,1551,690,33,11,22,0],
 [1992,135,1323,534,34,11,23,0],
 [3147,189,1927,1031,13,5,8,0],
 [3614,208,1921,1485,16,9,7,0],
 [2215,167,1664,384,36,8,28,0],
 [4022,195,2183,1644,24,11,13,0]
];
const Q=[];
for(let j=238;j<=262;j+=3){
 const A=project(j),B=blockProject(j),keys=H=>H.map(W=>W.join()).sort();
 ck(keys(A).join("|")===keys(B).join("|"),"independent block/placement reconstruction agrees with full layer graph for "+j);
 const take=Cs=>{
  const out=[0,0,0];for(const H of Cs){
   const V=blocks(H);ck(tags.has(JSON.stringify(V.map(t=>[t.W,t.start,t.end]))),"every word has one of the four exact phase block orders");
   out[V.length-1]++;
  }return out;
 };
 const before=take(A),D=A.filter(H=>rough.every(r=>modWalk(H,r,H.length-1)===null)),after=take(D),rec=[];
 ck([A.length,...before,D.length,...after].join()===expected[Q.length].join(),"fixed physical order ledger");
 for(const H of D){
  // Stronger receipt: no future prime-absence hypotheses at additional primes.
  // Zero is permitted there except when the current/next actual head divides by r.
  let veto=null;
  for(const r of further){
   const loss=modWalk(H,r,-1);
   ck((loss===null)===modBack(H,r,-1),"dual exact mod-r preimage and image agree");
   if(loss){veto={r,last:-1,...loss};break;}
  }
  ck(veto,"no work-44 bracket survives the necessary genuine coordinate tests");
  rec.push({blocks:blocks(H),veto});
 }
 Q.push({j,before,after,rec});
}
const work=9*68+8*4,duration=Math.ceil((gain+work)/3),eq=[];
ck(work===644&&duration===3007,"new exact p317 lower bound");
for(let a=L;a<=U-gain;a++)for(let b=a+gain;b<=U;b++)
 if(a%3&&b%3&&mod(b-a,2)===mod(duration,2)&&3*duration-b+a>=work+(a%3===2?4:0)+(b%3===1?2:0))eq.push([a,b]);
ck(JSON.stringify(eq)==="[[75364,83741]]","minimal-duration necessary endpoints");
const samples=[
 {H:[75595,75598,75557,75560],seed:"4552408084434563320991520489611086524476908797",w:[44]},
 {H:[78454,78457,78436,78439,78422,78425],seed:"4693722020464207752615524398030330779138022164750868997344878265761",w:[24,20]}
];
const local=samples.map(X=>{
 const n=X.H.length-1,A=[BigInt(X.H[0])],B=[BigInt(X.seed)],S=[1n],extra=[];
 for(let i=0;i<=n+1;i++){
  const a=A[i],b=B[i];let q=b/a+1n;if(q%2n===0n)q++;
  const c=a*q-b,b1=b*q,f=gcd(c,b*b);
  ck(0n<c&&c<2n*a&&q%2n===1n&&b%2n===1n&&b>=128n*(A[0]<<BigInt(i))**3n,
     "actual raw odd gap and owner cubic floor");
  if(i<n){
   ck(c===BigInt(X.H[i+1])&&c<=a+3n&&a>=BigInt(L)&&a<=BigInt(U)&&c>=BigInt(L)&&c<=BigInt(U)&&
    f===1n&&gcd(a,b)===1n&&gcd(c,b1)===1n&&[3n,317n].every(r=>b%r===0n&&b1%r===0n)&&
    [2n,5n,7n,11n,13n,17n,19n,23n,29n,31n,53n].every(r=>b%r!==0n&&b1%r!==0n)&&
    [2n,...rough.map(BigInt)].every(r=>q%r!==0n),"literal native short work-44 word in the actual p317 level");
  }else extra.push([String(c),String(f)]);
  A.push(c);B.push(b1);S.push(2n*a*S[i]**2n);
 }
 const Q=i=>4n*B[i]*(B[i]+A[i+1])+2n*A[i]*A[i+2],T=Q(n)*S[n]**2n;
 for(let i=0;i<=n;i++){
  const k=1n<<BigInt(n-i),e=2n*k,C=2n*B[i]+A[i+1];
  ck((4n*Q(i)-1n)**k*S[i]**e<4n**k*T&&4n**k*T<(4n*Q(i)+1n)**k*S[i]**e,
     "strict exact owner finite square at a single positive parameter");
  ck((2n*C-1n)**e*S[i]**e<2n**e*T&&2n**e*T<(2n*C+1n)**e*S[i]**e&&
     (C-A[i+1])/2n===B[i]&&(B[i]+A[i+1])%A[i]===0n,
     "exact nearest witness and admissibility");
 }
 ck(X.H[1]-X.H[0]===3&&X.H.at(-1)-X.H.at(-2)===3&&blocks(X.H).map(t=>t.W).join()===X.w.join(),
    "actual geometric local block order");
 return {...X,extra,testRanks:n+1};
});
const cases=Q.reduce((a,x)=>a+x.rec.length,0);
ck(cases===211,"full remaining rough language cardinality");
return {work,duration,eq,counts:Q.map(x=>({j:x.j,projected:x.before,rough:x.after})),Q,cases,local,
        templates:[...TL.entries()].map(([k,V])=>[k,V.length])};
})();
console.log(JSON.stringify(result, (_key,value)=>typeof value==="bigint"?String(value):value, 2));
