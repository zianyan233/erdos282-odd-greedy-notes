"use strict";
const result=(()=>{
// Exact p317 bracket and native controls: replay-work116.js.
const ck=(b,m)=>{if(!b)throw Error(m);},mod=(a,p)=>(a%p+p)%p;
function gcd(a,b){while(b)[a,b]=[b,a%b];return a;}
function fac(n){const F=[];for(let p=2;p*p<=n;p++)if(n%p===0){F.push(p);while(n%p===0)n/=p;}if(n>1)F.push(n);return F;}
function pow(a,e,p){let r=1;for(a=mod(a,p);e;e=Math.floor(e/2),a=a*a%p)if(e%2)r=r*a%p;return r;}
const P=317,L=Math.ceil((3*P*P-12)/4),U=Math.floor((5*P*P+18)/6),gain=Math.ceil(P*P/12),W=116;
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
 ck(N===145&&j%3===1,"actual p317 work-116 bracket");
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






// Exact field debt and true energy of the frozen arbitrary-finite W* family.
// Existence for each L is supplied by the previously audited literal CRT/lift theorem,
// not by these field images and not by claiming a common infinite integer.
const Wstar=[83089,83092,83095,83098,83101,83098,83095,83092,83089];
const exit=[83089,83092,83095,83098,83101,83104];
function unitImage(S,H,r){
 for(let k=0;k+1<H.length;k++){
  ck(H[k]%r!==0&&H[k+1]%r!==0,"port-free tracked physical loop and exit");
  const i=pow(H[k],r-2,r),c=H[k+1];
  S=[...new Set(S.map(b=>mod(mod(b*(b+c),r)*i,r)))].sort((a,b)=>a-b);
 }
 return S;
}
const collision=[];
for(const r of [19,23,29,31,47]){
 let S=Array.from({length:r},(_,i)=>i),k=0;
 for(;;){
  const T=unitImage(S,Wstar,r);
  ck(T.every(t=>S.includes(t)),"full-field iteration gives a nested image sequence");
  if(T.join()===S.join())break;S=T;k++;
 }
 const out=unitImage(S,exit,r);
 collision.push({r,stationaryAfter:k,stationary:S,exit:out,debt:r-out.length});
}
ck(collision.map(x=>x.debt).join()==="17,20,28,30,45","exact total reflection collision debt after the actual common exit");
const laps=[9232,9233];
const energy=laps.map(k=>{
 const H=[];
 for(let t=0;t<k;t++)H.push(...Wstar.slice(0,-1));H.push(...exit);
 const n=H.length-1,W=H.slice(1).reduce((a,h,i)=>a+3-h+H[i],0);
 const E=H.slice(2).reduce((a,h,i)=>a+(h-H[i])**2,0),A=H.at(-1)**2-H[1]**2;
 ck(n===8*k+5&&W===24*k&&E===216*k+144&&A===1994352,"exact work and telescoped integer energy of finite native loop family");
 return {k,n,W,E,A,net:H.at(-1)-H[0],signed:A-E,debt:140};
});
ck(energy.map(x=>x.signed).join()==="96,-120","actual opposite Test energy signs have identical reflection counts");
const Amax=U*U-(L+1)**2,delta=gain,signUpper=Math.floor((Amax-2*delta+16)/2);
ck(Amax===1333006824&&signUpper===666495045,"conditional nonnegative-energy upper bound at full p317 extrema");
const BA=83372*83372-83056*83056;
ck(BA===52591248&&Math.floor((BA-2*319+16)/2)===26295313,"conditional nonnegative-energy upper bound in last actual forward bracket");

const fields=[5,7,11,13,17,19,23,29,31,37],rev=[13,11,7,5,37,31,29,23,19,17];
const initial=["433773953","562596502","379609097","220385876","200614801","482372100","702853181","238748411","1013499555"];
const roughCount=["4640","4656","11667","9750","13489","4339","6830","15209","11294"],remain=[2,0,1,0,3,0,3,0,0];
const result=[],gates=[];
for(let j=238;j<=262;j+=3){
 const k=result.length,A=run(j,fields),B=run(j,rev),code=V=>V.map(h=>h.join()).sort().join("|");
 ck(A.T[0].count===initial[k]&&A.T[4].count===roughCount[k]&&A.H.length===remain[k],"exact physical and congruence path counts");
 ck(code(A.H)===code(B.H)&&A.T[4].count===B.T[4].count,"independent coordinate order leaves exactly the same words");
 result.push(A);
}
const expected=new Map([
 ["238/66",[41,78,75563,38,[7,12,26]]],
 ["238/1",[59,103,75638,56,[14]]],
 ["244/67",[43,84,77483,null,[0]]],
 ["250/104",[53,108,79553,50,[14,51]]],
 ["250/85",[41,86,79499,33,[10,23,37]]],
 ["250/1",[53,140,79553,50,[14,51]]],
 ["256/104",[59,132,81479,56,[14]]],
 ["256/64/-41",[41,103,81344,38,[7]]],
 ["256/64/-105",[71,133,81434,null,[0]]]
]);
const earlier53=Array.from({length:39},(_,i)=>79447+3*i).concat([79562,79559,79558,79553,79556]);
const earlier59=Array.from({length:53},(_,i)=>75520+3*i).concat(
 [75607,75590],Array.from({length:16},(_,i)=>75593+3*i),[75641]);
let reuse53=0,reuse59=0;
for(const {j,H:words} of result)for(const H of words){
 const d=H.slice(1).flatMap((h,i)=>h===H[i]+3?[]:[[i,h-H[i]]]);
 let k=j+"/"+d[0][0];if(j===256&&d[0][0]===64)k+="/"+d[0][1];
 const [r,i,h,n,b]=expected.get(k),v=modWalk(H,r,-1);
 ck(v&&v.edge===i&&v.head===h&&v.need===n&&v.before.join()===b.join()&&!modBack(H,r,-1),
    "intrinsic real port veto agrees in full forward and backward coordinate");
 if(r===53||j===238&&r===59){
  const port=H.slice(0,i).map((h,j)=>h%r===0?j:-1).filter(j=>j>=0).at(-1);
  ck(H.slice(port,i+2).join()===(r===53?earlier53:earlier59).join(),
     "unchanged physical last-port suffix reused from an earlier work frontier");
  if(r===53)reuse53++;else reuse59++;
 }
 gates.push({j,d,r,...v});
}
ck(gates.length===9&&reuse53===2&&reuse59===1,"complete terminal residue rejections and true repeated physical suffixes");
const work=9*140+8*4,duration=Math.ceil((gain+work)/3),eq=[];
ck(work===1292&&duration===3223,"new scoped work lower outcome");
for(let a=L;a<=U-gain;a++)for(let b=a+gain;b<=U;b++)
 if(a%3&&b%3&&mod(b-a,2)===mod(duration,2)&&3*duration-b+a>=work+(a%3===2?4:0)+(b%3===1?2:0))eq.push([a,b]);
ck(JSON.stringify(eq)==="[[75364,83741]]","unique equality-compatible endpoint pair");
return {collision,energy,Amax,signUpper,bracketSignUpper:Math.floor((BA-2*319+16)/2),results:result.map(x=>[x.j,x.T[0].count,x.T[4].count,x.H.length]),gates,reuse53,reuse59,work,duration,eq};
})();
console.log(JSON.stringify(result, (_key,value)=>typeof value==="bigint"?String(value):value, 2));
