"use strict";
const result=(()=>{
// Exact finite replay of the p317 deep corridor certificate.
// Physical greedy integers are checked separately from the necessary graph.
const ok=(x,m)=>{if(!x)throw Error(m);};
const mod=(a,m)=>(a%m+m)%m;
function gcd(a,b){while(b)[a,b]=[b,a%b];return a;}
function factor(n){
 const A=[];for(let p=2;p*p<=n;p++)if(n%p===0){A.push(p);while(n%p===0)n/=p;}
 if(n>1)A.push(n);return A;
}
function pow(a,e,p){
 a=mod(a,p);let r=1;
 for(;e;e=Math.floor(e/2),a=a*a%p)if(e%2)r=r*a%p;
 return r;
}
const W=[83023,83026,83029,83032,83035,83038,83041,83044,83047,83050,
 83053,83056,83059,83062,83065,83068,83071,83074,83077,83080,83083,83086,
 83089,83092,83095,83098,83077,83078,83071,83042,83033,83024];
const gates=[
 {p:43,H:[83071,83042,83033,83024],b:9,d:23,root:18,pre:[9,34],veto:[30,3]},
 {p:83077,H:[83095,83098,83077,83078],b:83076,d:82993,root:11828,
  pre:[5914,77163],veto:[10864,73095]}
];
for(const G of gates){
 const {p,H,b,d,root,pre,veto}=G,[x,y,z,c]=H;
 ok(factor(p).join()===String(p)&&z%p===0&&x%p&&y%p&&c%p,"true odd prime at the third source only");
 ok(mod(-c,p)===b&&mod(z*z+4*y*b,p)===d&&root*root%p===d&&root!==0,"explicit first square discriminant");
 const q=[mod(mod(root-z,p)*((p+1)/2),p),mod(mod(-root-z,p)*((p+1)/2),p)].sort((a,b)=>a-b);
 ok(q.join()===pre.join(),"all prior residues from the two opposite square roots");
 const D=q.map(u=>mod(y*y+4*x*u,p));
 ok(D.join()===veto.join()&&D.every(u=>pow(u,(p-1)/2,p)===p-1),"both backwards options fail the actual next quadratic");
}
const tripleWords=new Set(W.map((_,j)=>[0,1,2].map(k=>W[(j+k)%W.length]).join()));
ok(W.length===32&&tripleWords.size===32&&new Set(W.map((_,j)=>[W[j],W[(j+1)%W.length]].join())).size===32,"directed edges uniquely index cyclic phase");
const starts=W.map((_,i)=>gates.some(G=>G.H.every((h,j)=>h===W[(i+j)%W.length]))?i:-1).filter(i=>i>=0);
ok(starts.join()==="24,28","both literal unsafe subwords are on their recorded phases");
const finalWeight=Math.max(...W.map((_,i)=>{
 let j=0;while(!starts.includes((i+j)%W.length))j++;
 return j+2;
}));
ok(finalWeight===29,"max projected edge-vertices in a single residual component visit");

function exactSCC(E){
 const R=E.map(()=>[]), seen=new Uint8Array(E.length), finish=[];
 for(let x=0;x<E.length;x++)for(const y of E[x])R[y].push(x);
 for(let i=0;i<E.length;i++){
  if(seen[i])continue;
  seen[i]=1;const Q=[[i,0]];
  while(Q.length){
   const [x,j]=Q.at(-1);
   if(j===E[x].length){Q.pop();finish.push(x);continue;}
   const y=E[x][j];Q.at(-1)[1]++;
   if(!seen[y]){seen[y]=1;Q.push([y,0]);}
  }
 }
 const tags=new Int32Array(E.length),C=[];tags.fill(-1);
 for(let j=finish.length-1;j>=0;j--){
  const x=finish[j];if(tags[x]>=0)continue;
  const q=[x];tags[x]=C.length;
  for(let k=0;k<q.length;k++)for(const y of R[q[k]])if(tags[y]<0){tags[y]=C.length;q.push(y);}
  C.push(q);
 }
 return [C,tags];
}

// Positive prime: held absent in each tracked source B.
// Negative prime: arbitrary residue, including old/zero, but 0 stays 0.
function certify(low,high,old,mods,hasSpecialTerminal){
 const H=Array.from({length:high-low+1},(_,i)=>i+low).filter(h=>h%3&&h%317&&old.every(p=>h%p));
 const F=Object.fromEntries(H.map(h=>[h,factor(h).filter(p=>p!==2)]));
 const B=[],by=Object.fromEntries(H.map(h=>[h,[]]));
 for(const x of H)for(const y of H)if(y<=x+3&&(x+y)%2&&gcd(x,y)===1){by[x].push(B.length);B.push([x,y]);}
 function tri(x,y,z){
  const d=-x*z;
  return (y%2!==0||mod(d,4)===1&&(y%4!==0||mod(d,8)===1))
     && F[y].every(p=>pow(d,(p-1)/2,p)===1);
 }
 const A=B.map(([x,y])=>by[y].filter(j=>tri(x,y,B[j][1])));
 function lift(S,E,rr){
  const p=Math.abs(rr),bmin=rr<0?0:1,all=Array.from({length:p-bmin},(_,j)=>j+bmin);
  const T=[],owner=[],names=[];
  for(let i=0;i<S.length;i++){
   const [x,y]=B[S[i][0]],local=mod(-y,p);
   const values=x%p?all:(local>=bmin?[local]:[]);
   const N=new Int32Array(p);N.fill(-1);
   for(const b of values){N[b]=T.length;T.push([...S[i],b]);owner.push(i);}
   names.push(N);
  }
  const V=T.map((F,i)=>{
   const [x,y]=B[F[0]],b=F.at(-1),src=owner[i];
   const target=x%p?[mod(mod(b*(b+y),p)*pow(x,p-2,p),p)]:all;
   const L=[];
   for(const j of E[src])for(const t of target){const z=names[j][t];if(z>=0)L.push(z);}
   return L;
  });
  return [T,V];
 }
 const ledger=Array.from({length:mods.length+1},(_,i)=>({p:mods[i-1]??null,calls:0,vertices:0,arcs:0,cyclic:[]}));
 let specialCalls=0;
 function bound(S,E,d){
  const row=ledger[d];row.calls++;row.vertices+=S.length;row.arcs+=E.reduce((a,b)=>a+b.length,0);
  const [Cs,tag]=exactSCC(E),J=Cs.map(()=>new Set()),indeg=Cs.map(()=>0);
  for(let i=0;i<E.length;i++)for(const j of E[i]){
   const x=tag[i],y=tag[j];if(x!==y&&!J[x].has(y)){J[x].add(y);indeg[y]++;}
  }
  const weights=Cs.map((D,ci)=>{
   if(D.length===1&&!E[D[0]].includes(D[0]))return 1;
   row.cyclic.push(D.length);
   if(d===mods.length){
    ok(hasSpecialTerminal&&D.length===1281,"only the expected final directed component may survive");
    specialCalls++;const X=new Set();
    for(const i of D)for(const j of E[i])if(tag[j]===ci){
     const [x,y]=B[S[i][0]],[v,z]=B[S[j][0]];
     ok(y===v,"correct physical order");
     X.add([x,y,z].join());
    }
    ok(X.size===tripleWords.size&&[...X].every(x=>tripleWords.has(x)),"every final internal arc projects onto the exact 32-edge word");
    return finalWeight;
   }
   const I=new Map(D.map((i,j)=>[i,j]));
   const [U,V]=lift(D.map(i=>S[i]),D.map(i=>E[i].filter(j=>I.has(j)).map(j=>I.get(j))),mods[d]);
   return bound(U,V,d+1);
  });
  const q=Cs.map((_,i)=>i).filter(i=>indeg[i]===0),dp=weights.slice();
  for(let i=0;i<q.length;i++)for(const y of J[q[i]]){
   const x=q[i];dp[y]=Math.max(dp[y],dp[x]+weights[y]);if(!--indeg[y])q.push(y);
  }
  ok(q.length===Cs.length,"acyclic condensation and complete topological pass");
  return dp.reduce((a,b)=>Math.max(a,b),0);
 }
 const max=bound(B.map((_,i)=>[i]),A,0);
 ok(specialCalls===(hasSpecialTerminal?1:0),"expected final component multiplicity");
 return {low,high,old,mods,max,ledger};
}
const cases=[
 {key:"neither",lo:83000,old:[],mods:[5,7,11,13,23,19,31,-29],special:true,result:[478,167171,550550]},
 {key:"only31",lo:83000,old:[31],mods:[5,7,11,13,23,29,19],special:false,result:[341,12876,33209]},
 {key:"only23",lo:83056,old:[23],mods:[5,7,11,13,19,31,17,53],special:false,result:[254,34112,121482]},
 {key:"both",lo:83056,old:[23,31],mods:[5,7,11,13,19,29],special:false,result:[180,280,324]}
];
const results={};
for(const c of cases){
 const R=certify(c.lo,83104,c.old,c.mods,c.special),z=R.ledger.at(-1);
 ok([R.max,z.vertices,z.arcs].join()===c.result.join(),"unique arithmetic replay ledger at "+c.key);
 results[c.key]=R;
}
const barriers=[
 [[83053,83054,83055],[23,317,3]],
 [[83370,83371,83372],[3,317,19]],
 [[83369,83370,83371],[53,3,317]],
 [[83576,83577,83578],[31,3,29]],
 [[83604,83605,83606],[3,23,17]]
];
const L=Math.ceil((3*317**2-12)/4),U=Math.floor((5*317**2+18)/6),G=L+Math.ceil(317**2/12);
ok(L===75364&&U===83743&&G===83739&&2*U<3*L,"literal level/gain, and all in-band fees one");
for(const [V,P] of barriers){
 ok(V.every((h,j)=>h===V[0]+j&&h%P[j]===0)&&V.at(-1)<G,"literal forbidden blocks below any gain endpoint");
}
ok(barriers.slice(1).every(([H])=>H[0]>83104),"all non-internal barriers above the confined box");
const cutoff=1+results.neither.max+Math.max(results.only31.max,results.only23.max)+results.both.max;
ok(cutoff===1000,"whole chronological path bound and capture threshold");
const fixtures=[
 {H:gates[0].H.slice(0,3),seed:"6165027639815744128439108143530109770861",raw:135526},
 {H:gates[1].H.slice(0,3),seed:"747672571478903377652796590801871631137",raw:16166}
];
const native=fixtures.map(R=>{
 const H=R.H.map(BigInt);let B=BigInt(R.seed);const T=[];
 for(let j=0;j<H.length;j++){
  const h=H[j];let q=B/h+1n;if(q%2n===0n)q++;
  const c=h*q-B;
  ok(83000n<=h&&h<=83104n&&B%2n===1n&&gcd(h,B)===1n&&B%3n===0n&&B%23n===0n&&B%317n===0n,
     "native reduced deep range and old protections");
  ok([5n,7n,11n,13n,17n,19n,29n,31n,53n].every(p=>B%p!==0n)
     &&B>=128n*(H[0]<<BigInt(j))**3n,"no other indicated prime divides B, and exact cubic raw floor");
  if(j+1===H.length){
   ok(c===BigInt(R.raw)&&c>0n&&c<2n*h,"native next raw gap, not the forbidden completion");
  }else{
   ok(c===H[j+1]&&c<=h+3n&&c<2n*h&&gcd(c,B*B)===1n&&gcd(c,B*q)===1n
      &&[5n,7n,11n,13n].every(p=>q%p!==0n),"literal next head, full unit fee, and rough genuine q");
   T.push([Number(h),Number(c)]);B*=q;
  }
 }
 return {seed:R.seed,edges:T,nextRaw:R.raw};
});
return {cutoff,results,gates,starts,finalWeight,barriers,native};
})();
console.log(JSON.stringify(result, (_key,value)=>typeof value==="bigint"?String(value):value, 2));
