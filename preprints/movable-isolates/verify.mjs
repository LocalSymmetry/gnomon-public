// Finite controls only. Run with node verify.mjs. No dependencies.
function check(ok, why) { if (!ok) throw Error(why) }
function signs(p) {
  let s=1
  for (let i=0;i<p.length;i++)
    for (let j=i+1;j<p.length;j++) if (p[j]<p[i]) s=-s
  return s
}
function perm(a) {
  if (!a.length) return [[]]
  return a.flatMap(x=>perm(a.filter(y=>x!==y)).map(p=>[x,...p]))
}
const range = n=>Array.from({length:n},(_,i)=>i)
const key=(i,j)=>Math.min(i,j)*100+Math.max(i,j)
const L4=range(4), F5=[4,5,6,7,8], P4=perm(L4), P5=perm(F5)
function internal() {
  // Use genuine six-edge residuals. The four path vertices are 0..3,
  // the four roles and blank use 4..8.
  const states=new Map(), rows=new Map()
  for(const p of P4) for(const a of P5) {
    const edges=[0,1,2].map(i=>key(p[i],p[i+1])).concat(L4.map(i=>key(i,a[i]))).sort((x,y)=>x-y)
    const id=edges.join(','), c=signs(p)*signs(a)
    if(states.has(id)){ check(states.get(id)===c,'reversal');continue }
    states.set(id,c)
    for(let i=0;i<7;i++) {
      const card=edges.filter((_,j)=>i!==j).join(',')
      rows.set(card,(rows.get(card)||0)+c)
    }
  }
  check(states.size===1440 && rows.size===4680 && [...rows.values()].every(x=>x===0),'graph equations')
  console.log('Decorated path:',states.size,'graphs,',rows.size,'zero rows')
}
function boundary() {
  // x=9 is an internal-degree-four blank in O. y=10 is its
  // internal-degree-four neighbor. Vertices 11,12 represent other
  // threshold isolates. Each can be tested as touching y or not.
  // Vertex 8 is the blank of F. Store total degrees separately.
  const x=9,y=10, rest=[11,12]
  const base=[key(0,1),key(1,2),key(2,3),...L4.map(i=>key(i,i+4))]
  const low=[0,3,8,x], high=[1,2,4,5,6,7,y,...rest]
  function passes(edges,bumped) {
    const deg=range(13).map(i=>low.includes(i)?3:4)
    for(const i of bumped) deg[i]++
    const L=range(13).filter(i=>deg[i]===3 || deg[i]===4)
    const neighbors=i=>L.filter(j=>edges.has(key(i,j)))
    const R=L.filter(i=>deg[i]-neighbors(i).length===1)
    const F=L.filter(i=>deg[i]-neighbors(i).length===3)
    if(R.length!==4 || F.length!==5) return false
    const central=R.map(i=>neighbors(i).filter(j=>R.includes(j)).length).sort().join('')
    if(central!=='1122') return false
    if(R.some(i=>neighbors(i).filter(j=>F.includes(j)).length!==1)) return false
    if(F.some(i=>neighbors(i).length>1 || neighbors(i).some(j=>!R.includes(j)))) return false
    return L.every(i=>R.includes(i)||F.includes(i)||(deg[i]===4 && neighbors(i).length===0))
  }
  for(const r of [8,...L4]) {
    // F contact at 8 can always be made blank. In the A-contact
    // case the matching lemma forbids any further contact with I.
    const masks=r===8?[0,1,2,3]:[0]
    for(const mask of masks) {
      const edges=new Set([...base,key(r,y)])
      rest.forEach((v,i)=>{if((mask>>i)&1)edges.add(key(v,y))})
      const survives=[]
      for(const u of low) for(const v of high) {
        const e=key(u,v)
        if(edges.has(e)) continue
        if(passes(new Set([...edges,e]),[u,v])) survives.push(e)
      }
      const want=r===8?[key(x,y)]:[key(x,y),key(8,y),key(x,r+4),key(8,r+4)]
      check(String(survives.sort())===String(want.sort()),'boundary enumeration')
    }
  }
  console.log('Boundary: four blank-F contact masks force the original, four A contacts give exactly four structural options each')
}
function triples() {
  // In each of the four pairs choose one possible alternative contact.
  // Generate the orbit of one ordered triple under the resulting
  // alternating five-letter groups and the pair flips. Transitivity
  // plus one 3-cycle puts every 3-cycle in the group.
  const F=[8,9,10,11,12]
  const encode=(a,b,c)=>a*169+b*13+c
  const decode=t=>[Math.floor(t/169),Math.floor(t/13)%13,t%13]
  const cycle=xs=>{const p=range(13);xs.forEach((x,j)=>{p[x]=xs[(j+1)%xs.length]});return p}
  for(let test=0;test<81;test++) {
    const gen=[]
    function alt5(S) {for(const c of S.slice(2)) gen.push(cycle([S[0],S[1],c]))}
    alt5(F)
    for(let i=0;i<4;i++) {
      const a=2*i,b=a+1,which=Math.floor(test/(3**i))%3
      const flip=cycle([a,b]);flip[8]=9;flip[9]=8;gen.push(flip)
      // c=8 occupies the leaf, d=9 is blank.
      // Pair ad, cb or cd frees b, a or both.
      alt5([[[b,8],[a,9],[a,b]][which], [10,11,12]].flat())
    }
    check(gen.every(p=>signs(p)===1),'odd generator')
    const queue=[encode(8,9,10)],seen=new Set(queue)
    for(let i=0;i<queue.length;i++) {
      const [a,b,c]=decode(queue[i])
      for(const p of gen) {
        const j=encode(p[a],p[b],p[c])
        if(!seen.has(j)){seen.add(j);queue.push(j)}
      }
    }
    check(queue.length===13*12*11,'incomplete triple orbit')
  }
  console.log('13 labels: all 81 representative choices give all 1716 ordered triples')
}
function shifts() {
  // Check the triangle normalization on all pair values for one
  // triangle in C2 and C3. Other triangles use the same equations.
  for(const p of [2,3]) {
    const mod=x=>((x%p)+p)%p
    let tested=0
    for(let w=0;w<p**6;w++) {
      const [ab,ba,ac,ca,bc,cb]=range(6).map(i=>Math.floor(w/(p**i))%p)
      const B=mod(ab+ba),T=mod(ab+bc+ca)
      if(mod(ac+ca)!==B||mod(bc+cb)!==B||mod(ac+cb+ba)!==T) continue
      const k=mod(T-B),h=[ac,bc,k],v=[[0,ab,ac],[ba,0,bc],[ca,cb,0]]
      for(const i of range(3))for(const j of range(3))if(i!==j)
        check(mod(h[i]-h[j]+k)===v[i][j],'triangle')
      tested++
    }
    console.log('C'+p+' shifts:',tested,'admissible triangle tables normalized')
  }
}
internal()
boundary()
triples()
shifts()
