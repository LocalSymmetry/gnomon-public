// Exact finite controls for the working draft. Run with node controls.cjs.
// These test combinatorial constraints, not arbitrary graph realizations.
"use strict";
function test(ok, hint) { if (!ok) throw Error(hint); }
function pc(x) { let k=0; for (;x;x&=x-1) k++; return k; }
const n=13, all=(1<<n)-1;
const indices=Array.from({length:n},(_,i)=>i);
const bits=s=>indices.filter(i=>(s>>i)&1);
const mask=i=>1<<i;
const pref=k=>(1<<k)-1;
const subsets=Array.from({length:1<<n},(_,i)=>i);
const size=subsets.map(pc);
const small=subsets.filter(s=>size[s]<=3);
const large=subsets.filter(s=>size[s]===4||size[s]===5);
const sub=(s,t)=>(s&~t)===0;
const push=(p,s)=>bits(s).reduce((v,i)=>v|mask(p[i]),0);
function even(p) {
  let k=0;
  for(let i=0;i<p.length;i++) for(let j=0;j<i;j++) if(p[i]<p[j]) k++;
  return !(k%2);
}
// Complete a partial bijection to an actual even permutation.
function extend(fixed, from=[], to=[]) {
  const p=indices.map(i=>fixed&mask(i)?i:-1);
  test(from.length===to.length,'different partial lengths');
  from.forEach((x,j)=>{test(p[x]===-1,'repeated source');p[x]=to[j];});
  const a=indices.filter(i=>p[i]<0), b=indices.filter(i=>!p.includes(i));
  test(a.length===b.length && a.length>=2,'no room for parity');
  a.forEach((x,j)=>p[x]=b[j]);
  if(!even(p)) [p[a[0]],p[a[1]]]=[p[a[1]],p[a[0]]];
  test(even(p)&&new Set(p).size===n&&bits(fixed).every(i=>p[i]===i)
       &&from.every((x,j)=>p[x]===to[j]),'invalid extension');
  return p;
}
const sigma=i=>i===11?12:i===12?11:i;
const match=s=>extend(0,bits(s),bits(s).map(sigma));
const levels=[7,5,4,4].map(pref);
let domains=0, corrections=0, protections=0, pair=0, extra=0, maxFix=0;
for(let k=0;k<=3;k++) {
  const Z=levels[k],D=levels[Math.max(0,k-1)];
  for(let L of small) {
    if(L&Z) continue;
    match(L|D);
    domains++;
    if(!k) continue;
    for(let A of small) {
      if(size[A]!==k || !sub(A,L) || (A&D)) continue;
      maxFix=Math.max(maxFix,size[A|D]);
      test(size[A|D]<=n-5,'fixed-set quotient too small');
      const src=bits(D&~Z).slice(0,size[L&~A]);
      const t=extend(A|Z,src,bits(L&~A));
      corrections++;
      for(let S of small) {
        if(!sub(S,L|Z) || size[S&~Z]>k) continue;
        if((S&~Z)===A) {
          test(bits(S).every(i=>t[i]===i),'missed intended fiber');
        } else {
          const pre=bits(S).reduce((s,j)=>s|mask(t.indexOf(j)),0);
          test(sub(pre,A|D) && size[pre&~D]<k,'damaged earlier fiber');
          protections++;
        }
      }
    }
  }
}
const Z=levels.at(-1);
for(let s of small) for(let v of small) {
  pair++;
  let A=s,B=v,P=A&~Z,Q=B&~Z;
  if(size[P|Q]<=3) continue;
  if(size[P]>size[Q]) { [A,B]=[B,A];[P,Q]=[Q,P]; }
  test(size[Q]>=2 && size[Q|Z]<=n-5 && size[P|Z]<=n-5,'final domain');
  match(P|Q|Z);
  const t=extend(B,bits(Z&~B).slice(0,size[A&~B]),bits(A&~B));
  test(sub(A,push(t,(P&Q)|Z)),'first fiber not protected');
  test(bits(B).every(i=>t[i]===i),'second fiber changed');
  extra++;
}
let reserved=0;
for(let A of large) for(let B of small.concat(large)) {
  test(n-size[A|B]>=2,'no parity change on pair including unique subset');
  reserved++;
}
const C=(n,k)=>{let c=1n;for(let j=1;j<=k;j++)c=c*BigInt(n-j+1)/BigInt(j);return c;};
let balanced=[];
for(let N=13;N<=250;N++) {
  const M=2n*C(N,4);
  test(M<C(N,6),'index cutoff');
  if(N%2===0 && C(N,N/2)<2n*M) balanced.push(N);
  for(let s=0;s<=3;s++) test(M<C(N,s)*(2n**BigInt(N-s-2)) && N-s>8,'stabilizer cutoff');
}
test(balanced.join()==='14'&&C(14,7)/2n===1716n,'wrong exception');
// Enumerate all unordered balanced bipartitions at degree 14, represented by the half containing label zero.
const halves=Array.from({length:1<<14},(_,i)=>i).filter(h=>(h&1)&&pc(h)===7);
for(let a of halves) for(let b of halves)
  test([a&b,a&~b,~a&b,(~a&~b)&16383].some(s=>pc(s)>=2),'no repeated joint cell');
const total=4+13+39+Number(2n*C(13,4));
test(total===1486 && pair===378**2,'count');
const report={domains,corrections,protections,maxFix,small:small.length,pair,extra,reserved,balanced,balancedPairs:halves.length**2,total};
console.log(JSON.stringify(report));
// Exact modular row-space test. Zero is blank, 1 and 2 are letters.
{
  const words=(a,b,c,prefix="")=>{
    if(!a&&!b&&!c) return [prefix];
    return [...(a?words(a-1,b,c,prefix+"0"):[]),
            ...(b?words(a,b-1,c,prefix+"1"):[]),
            ...(c?words(a,b,c-1,prefix+"2"):[])];
  };
  const swap=(w,i,j)=>Array.from(w,(v,k)=>k===i?w[j]:k===j?w[i]:v).join("");
  function rank(W,rows,p) {
    const pivots=[];
    let r=0;
    for(let row of rows) {
      const v=new Int8Array(W.length);
      for(let i of row) v[i]=(v[i]+1)%p;
      for(let i=0;i<v.length;i++) if(v[i]) {
        if(!pivots[i]) {
          if(v[i]===2) for(let j=i;j<v.length;j++) v[j]=2*v[j]%3;
          pivots[i]=v; r++; break;
        }
        const h=v[i],u=pivots[i];
        for(let j=i;j<v.length;j++) v[j]=(v[j]+p*p-h*u[j])%p;
      }
    }
    return r;
  }
  let triples=0, comparisons=0, failuresInCharTwo=0;
  for(let N=2;N<=6;N++) for(let a=0;a<=N;a++) for(let b=0;b<=N-a;b++) {
    const W=words(a,b,N-a-b),id=new Map(W.map((w,i)=>[w,i]));
    const sums=new Map();
    W.forEach((w,i)=>Array.from(w).forEach((c,j)=>{
      if(c==="0") return;
      const key=c+w.slice(0,j)+"0"+w.slice(j+1);
      if(!sums.has(key)) sums.set(key,[]);
      sums.get(key).push(i);
    }));
    triples++;
    for(let i=0;i<N;i++) for(let j=0;j<i;j++) {
      const D=[...sums.values()],A=[],B=[];
      W.forEach((w,h)=>{
        A.push([h,id.get(swap(w,i,j))]);
        if(w[i]==="0"&&w[j]==="0") B.push([h]);
      });
      for(let p of [2,3]) {
        const b=rank(W,D.concat(B),p),a=rank(W,D.concat(A),p);
        test(b===rank(W,D.concat(B,A),p),'blank => alternating failed');
        if(p===3) test(a===b,'converse failed');
        else if(a!==b) failuresInCharTwo++;
        comparisons++;
      }
    }
  }
  test(failuresInCharTwo>0,'expected a characteristic-two failure');
  console.log(JSON.stringify({triples,comparisons,failuresInCharTwo}));
}
// Explicitly compare every signed basis-vector deletion with the compressed formula.
// Use 0 for blank and three nonblank letters. Relabeling suffices for other set partitions of the same shape.
{
  function* shapes(n,cap=4) {
    if(n===0) { yield []; return; }
    for(let t=Math.min(n,cap);t>=1;t--) for(let R of shapes(n-t,t)) yield [t,...R];
  }
  function* perms(X) {
    if(!X.length){ yield ["",1]; return; }
    for(let i=0;i<X.length;i++) for(let [w,c] of perms(X.slice(0,i)+X.slice(i+1)))
      yield [X[i]+w, (i%2?-1:1)*c];
  }
  const letters=Array.from({length:15},(_,i)=>bits(i+1).join(""));
  const signs=new Map(letters.map(v=>[v,[...perms(v)]]));
  function* paths(shape) {
    if(!shape.length) { yield [];return; }
    for(let v of letters) if(v.length===shape[0])
      for(let R of paths(shape.slice(1))) yield [v,...R];
  }
  function expand(parts,f,j=0,w="",s=1) {
    if(j===parts.length) { f(w,s);return; }
    for(let [x,c] of signs.get(parts[j])) expand(parts,f,j+1,w+x,s*c);
  }
  let shapesTested=0, vectors=0;
  for(let n=1;n<=6;n++) for(let shape of shapes(n)) {
    shapesTested++;
    for(let L of paths(shape)) {
      vectors++;
      const diff=new Map();
      const delta=(k,v)=>diff.set(k,(diff.get(k)||0)+v);
      expand(L,(w,c)=>{
        for(let i=0;i<w.length;i++) if(w[i]!=="0")
          delta(w[i]+w.slice(0,i)+"0"+w.slice(i+1),c);
      });
      L.forEach((D,j)=>{
        if(D[0]==="0") return;
        for(let i=0;i<D.length;i++) {
          const R=L.slice();
          R[j]="0"+D.slice(0,i)+D.slice(i+1);
          expand(R,(w,c)=>delta(D[i]+w,(i%2?1:-1)*c));
        }
      });
      test([...diff.values()].every(x=>x===0),'signed incidence mismatch');
    }
  }
  console.log(JSON.stringify({shapesTested,vectors}));
}
