"use strict";
const result=(()=>{
// Exact p317 bracket and native controls: replay-work20.js.
const ck=(b,m)=>{if(!b)throw Error(m);},mod=(a,p)=>(a%p+p)%p;
function gcd(a,b){while(b)[a,b]=[b,a%b];return a;}
function fac(n){const F=[];for(let p=2;p*p<=n;p++)if(n%p===0){F.push(p);while(n%p===0)n/=p;}if(n>1)F.push(n);return F;}
function pow(a,e,p){let r=1;for(a=mod(a,p);e;e=Math.floor(e/2),a=a*a%p)if(e%2)r=r*a%p;return r;}
const P=317,L=Math.ceil((3*P*P-12)/4),U=Math.floor((5*P*P+18)/6),gain=Math.ceil(P*P/12),W=20;
const rough=[5,7,11,13],further=[17,19,23,29,31,37,53];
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
 ck(j%3===1&&N===113,"actual work-20 bracket endpoints and 113 total physical edges");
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
const expected0=[34,27,29,31,24,32,35,26,32],expected1=[3,4,4,6,7,2,2,5,2];
const records=[];
for(let j=238;j<=262;j+=3){
 const all=project(j),w=all.filter(H=>rough.every(r=>modWalk(H,r,H.length-1)===null)),rem=[];
 ck(all.length===expected0[records.length]&&w.length===expected1[records.length],"full bracket projection counts");
 for(const H of w){
  const n=H.length-1,Lr=new Map();
  for(const f of compulsory.filter(f=>f.j>=j+1))for(let i=0;i<2;i++)for(const r of fac(f.H[i])){
   const k=f.j===j+1?n-1+i:n;Lr.set(r,Math.max(k,Lr.get(r)??-1));
  }
  let veto=null;
  for(const r of further){
   const last=Lr.get(r)??-1,loss=modWalk(H,r,last);
   ck((loss===null)===modBack(H,r,last),"forward and backward exact coordinate agree");
   if(loss){veto={r,last,...loss};break;}
  }
  ck(veto!==null,"must reject every work-20 owner bracket with a necessary coordinate");
  rem.push({defects:H.slice(1).map((h,i)=>[i,h-H[i]]).filter(x=>x[1]!==3),veto});
 }
 records.push({j,initial:all.length,postRough:w.length,rem});
}
ck(records.at(-1).rem[0].veto.r===19&&records.at(-1).rem[0].veto.edge===70&&
   records.at(-1).rem[0].veto.before.join()==="12"&&records.at(-1).rem[0].veto.last===113,
   "j262 three-defect sample must capture 19 before the real final target");
ck(records.at(-1).rem[1].veto.r===37&&records.at(-1).rem[1].veto.edge===60&&
   records.at(-1).rem[1].veto.before.join()==="3,9,16,21"&&records.at(-1).rem[1].veto.need===34,
   "j262 two-defect sample misses the true 37 division residue");
const budget=9*32+8*4,duration=Math.ceil((gain+budget)/3);
ck(budget===320&&duration===2899,"gain plus stronger global work");
const eq=[];
for(let a=L;a<=U-gain;a++)for(let b=a+gain;b<=U;b++){
 if(!(a%3&&b%3)||(b-a)%2!==duration%2)continue;
 if(3*duration-b+a>=budget+(a%3===2?4:0)+(b%3===1?2:0))eq.push([a,b]);
}
ck(JSON.stringify(eq)==="[[75364,83741]]","minimal-duration endpoints are forced, not attained by this replay");

const seeds=[
 {word:[83218,83221,83206,83207,83210],seed:"15713869189733968425173637659414922428210406510309704697",d:[-15,1]},
 {word:[83230,83233,83230,83227,83222,83225],seed:"471565751798289521797281431383064314590666932744392839947697",d:[-3,-3,-5]},
 {word:[77530,77533,77534,77527,77522,77525],seed:"12553515287661968638967679781911811447941215070155794143705717297",d:[1,-7,-5]}
];
const native=seeds.map(X=>{
 const N=X.word.length-1,A=[BigInt(X.word[0])],B=[BigInt(X.seed)],S=[1n],extra=[];
 const absent=[2n,5n,7n,11n,13n,17n,19n,23n,29n,31n,53n];
 for(let i=0;i<=N+1;i++){
  const h=A[i],b=B[i];let q=b/h+1n;if(q%2n===0n)q++;
  const c=h*q-b,B1=b*q,f=gcd(c,b*b);
  ck(0n<c&&c<2n*h&&q%2n===1n&&b%2n===1n&&b>=128n*(A[0]<<BigInt(i))**3n,
     "actual odd choice, raw lookahead and cubic cap");
  if(i<N){
   ck(c===BigInt(X.word[i+1])&&c<=h+3n&&h>=BigInt(L)&&h<=BigInt(U)&&c>=BigInt(L)&&c<=BigInt(U)&&
    f===1n&&gcd(h,b)===1n&&gcd(c,B1)===1n&&[3n,317n].every(r=>b%r===0n&&B1%r===0n)&&
    absent.every(r=>b%r!==0n&&B1%r!==0n)&&[2n,...rough.map(BigInt)].every(r=>q%r!==0n),
    "literal p317 reduced fee-one, old/absent, rough guarded short word");
  }else extra.push([String(c),String(f)]);
  A.push(c);B.push(B1);S.push(2n*h*S[i]**2n);
 }
 const d=X.word.slice(1).map((h,i)=>h-X.word[i]);
 ck(d[0]===3&&d.at(-1)===3&&d.slice(1,-1).join()===X.d.join()&&
    X.word[1]%3===1&&X.word[N-1]%3===2&&d.reduce((s,x)=>s+3-x,0)===20,
    "actual multi-defect forward switch of work 20");
 const Q=i=>4n*B[i]*(B[i]+A[i+1])+2n*A[i]*A[i+2],T=Q(N)*S[N]**2n;
 for(let i=0;i<=N;i++){
  const k=1n<<BigInt(N-i),e=2n*k,C=2n*B[i]+A[i+1];
  ck((4n*Q(i)-1n)**k*S[i]**e<4n**k*T&&4n**k*T<(4n*Q(i)+1n)**k*S[i]**e,
     "strict owner square Test at one t using both raw lookaheads");
  ck((2n*C-1n)**e*S[i]**e<2n**e*T&&2n**e*T<(2n*C+1n)**e*S[i]**e,
     "actual nearest-center witness");
 }
 return {...X,extra,testRanks:N+1};
});
return {budget,duration,eq,records,native};
})();
console.log(JSON.stringify(result, (_key,value)=>typeof value==="bigint"?String(value):value, 2));
