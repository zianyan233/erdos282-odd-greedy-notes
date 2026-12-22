"use strict";
const result = (() => {
// Exact arithmetic certificate for the two carried-prime wall obstructions.
const ck=(x,m)=>{if(!x)throw Error(m);}, mod=(x,p)=>(x%p+p)%p;
function gcd(a,b){while(b)[a,b]=[b,a%b];return a;}
function iv(x,n){let a=mod(x,n),b=n,u=1n,w=0n;while(b){const q=a/b;[a,b]=[b,a%b];[u,w]=[w,u-q*w];}ck(a===1n,"unit");return mod(u,n);}
function power(a,n,p){let z=1n;a=mod(a,p);while(n){if(n%2n)z=z*a%p;n/=2n;a=a*a%p;}return z;}
function prime(p){if(p<2n)return false;for(let i=2n;i*i<=p;i++)if(p%i===0n)return false;return true;}
const P=[3n,317n,503n], C=P.reduce((a,b)=>a*b,1n), all=[];
ck(P.every(prime)&&prime(577n)&&C===478353n,"exact primes and CRT period");
for(const p of P)for(const q of P)if(q!==p)for(const r of P)if(r!==p&&r!==q){
 const ord=[p,q,r];let t=0n,m=1n;
 for(const [s,p]of ord.entries()){t+=m*mod((-BigInt(s)-t)*iv(m,p),p);m*=p;}
 ck(t>=0n&&t<C&&ord.every((p,s)=>(t+BigInt(s))%p===0n),"exact CRT for one ordering");
 all.push([t,ord]);
}
all.sort((x,y)=>x[0]<y[0]?-1:1);
ck(all.map(([t])=>String(t)).join()==="98586,98587,197174,281177,379764,379765","all six wall starts in one period");
const lo=(3n*317n**2n-12n+3n)/4n,hi=(5n*317n**2n+18n)/6n,
  h0=190639n,h1=80203n, sooner=x=>all.find(([t])=>t>x)[0],
  cap0=sooner(h0)-1n,cap1=sooner(h1)-1n;
ck(lo===75364n&&hi===83743n&&cap0===197173n&&cap1===98585n,"true owner level and accessible wall caps");
const bound=(h,f)=>(2n*h-1n)/f;
ck(bound(hi,lo)===2n&&bound(cap0,lo)===5n&&bound(cap1,lo)===2n,"exact integer fee bounds");
ck(bound(cap0,503n)===783n&&bound(cap1,503n)===391n&&bound(h1,503n)===318n,"bounded 503 landing across all three scopes");
const parityLanding=(cap,f)=>{
 let y=0n;
 for(const x of [cap,cap-1n]){
  let z=bound(x,f);if((z-x)%2n===0n)z--;if(z>y)y=z;
 }
 return y;
};
ck(bound(cap1,3n)===65723n&&parityLanding(cap1,3n)===65722n&&parityLanding(cap0,5n)===78868n,"sharp parity-adjusted cap and fee5 trap");
const afterWall=98590n;
ck([98586n,98587n,98588n,98589n].every(x=>P.some(p=>x%p===0n)) &&
    P.every(p=>afterWall%p!==0n) && (3n*afterWall)/2n+1n===147886n &&
    parityLanding(147886n,3n)===98589n && parityLanding(147887n,3n)===98590n,
   "extended four-cell wall and first possible source of a fee3 that stays above it");
ck(80203n===139n*577n&&80200n%577n===574n&&mod(3n*503n*304n,577n)===21n
   &&power(21n,288n,577n)===576n,"exact y304 quadratic veto");
ck([304n,312n].every(x=>x>296n&&x%8n===0n&&x<=bound(h1,503n))&&312n%3n===0n&&320n>bound(h1,503n),
 "complete candidates above maximum native y296 at same immediate word");
// Independently verify the exact sharp native witness, not a congruence lift alone.
const H=[190636n,190639n,80200n,80203n,296n,299n],F=[1n,3n,1n,503n,1n];
const B0=31177184082011186106012822036734370404092112112400864885801312269n;
let b=B0;const rows=[];
for(let i=0;i<F.length;i++){
 const h=H[i];let q=b/h+1n;if(q%2n===0n)q++;
 const rr=h*q-b,f=gcd(rr,b*q),y=rr/f,b1=b*q/f;
 ck(rr>0n&&rr<2n*h&&b%2n===1n&&q%2n===1n&&gcd(h,b)===1n,"strict actual least odd");
 ck(gcd(rr,b*b)===f&&f===F[i]&&y===H[i+1]&&gcd(y,b1)===1n,"exact gcd fee and reduced output");
 ck(P.every(p=>b%p===0n&&b1%p===0n)&&y<=h+3n&&h<=y**3n,"same carried primes, cap and cubic floor");
 rows.push([String(h),String(y),String(f)]);b=b1;
}
// Sharpness of the one-step cap in a prepared state, not reachability from 80203.
const bS=14874930436331621632025043369n,hS=98585n,qS=150884317455308836354671n;
const rS=hS*qS-bS,fS=gcd(rS,bS*qS),nS=bS*qS/fS;
ck(bS%2n===1n&&qS%2n===1n&&rS===197166n&&rS>0n&&rS<2n*hS&&gcd(hS,bS)===1n&&
   fS===3n&&gcd(rS,bS*bS)===3n&&rS/fS===65722n&&gcd(rS/fS,nS)===1n&&
   P.every((p,i)=>{
     const e=i===0?2n:1n, d=p**e;
     return bS%d===0n&&bS%(d*p)!==0n&&nS%d===0n&&nS%(d*p)!==0n;
   })&&hS<=(rS/fS)**3n,"native one-step extremizer at wall margin with exact old exponents");
return {level:[String(lo),String(hi)],walls:all.map(([t,L])=>[String(t),...L.map(String)]),
 caps:[String(cap0),String(cap1)],landing503:[783,391,318],firstNonunitFromLowerWall:65722,
 sharpOneStep:[String(hS),String(rS/fS),String(fS),String(bS)],
 fee5Landing:78868,smallestSourceToLandAboveLowerWallWithFee3:147887,immediateMaximum503PlusUnitPlus3:296,rows};
})();
console.log(JSON.stringify(result, null, 2));
