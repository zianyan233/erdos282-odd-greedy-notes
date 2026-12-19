"use strict";
function gcd(a,b) { while (b) [a,b]=[b,a%b]; return a; }
function check(test,msg) { if (!test) throw new Error(msg); }
function vp(x,p) { let e=0n; while (x%p===0n) { x/=p; e++; } return e; }
const S=[3n,5n,7n,11n,13n,17n,19n];
function part(x) { return S.reduce((w,p)=>w*p**vp(x,p),1n); }
let count=0;
for(let B0=5n;B0<=171n;B0+=2n) for(let A=1n;3n*A<B0;A++) {
  if(gcd(A,B0)!==1n) continue;
  let a=A,b=B0,G=1n,P=B0;
  const history=[B0];
  for(let i=0;i<5;i++) {
    let d=(b+a-1n)/a;
    if(d%2n===0n) d++;
    check(i===0 || d>history.at(-1),"not fresh");
    const raw=a*d-b;
    if(!raw) break;
    check(raw>0n && raw<2n*a,"odd greedy shelf");
    const x=gcd(raw,b*d); G*=x; P*=d;
    b=b*d/x; a=raw/x; history.push(d);
    check(b*G===P && a*G<2n**BigInt(i+1)*A,"product or charge");
    for(let j=1;j<history.length;j++) {
      if(part(history[j])<=part(G)) continue;
      const unique=S.some(p=>{
        const e=vp(b,p);
        return e>0n && vp(history[j],p)>=e &&
          history.every((z,h)=>h===j || vp(z,p)<e);
      });
      check(unique,"missing unique prime-power source");
    }
    count++;
  }
}
check(count===6399,"unexpected trace count");
console.log(count+" positive odd cuts passed");
