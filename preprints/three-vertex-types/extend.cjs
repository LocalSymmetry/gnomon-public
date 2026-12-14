// Independent enumeration by rooted multisets at one or two centroids.
// Tests all targets with a selected centroid. For the others use mirror.py.
// Length-2n binary parenthesis strings are exact integers in the tested range.
"use strict";
const assert=require("node:assert/strict");
const compare=(x,y)=>x.val-y.val;
const power=Array.from({length:26},(_,i)=>4**i);
function pack(kids,root){
  let r=root?1:0;
  for(const t of kids) r=r*power[t.n]+t.val;
  return root?r*2:r;
}
const pools=new Map();
function make(list){
  const kids=list.slice().sort(compare);
  const val=pack(kids,true);
  if(pools.has(val))return pools.get(val);
  const n=kids.reduce((s,k)=>s+k.n,1);
  const a={kids,val,n,code:null};
  if(n<=10)pools.set(val,a);
  return a;
}
function unroot(t){
  if(t.code!==null)return t.code;
  let current=t;
  while(true){
    const kids=current.kids, big=kids.at(-1);
    if(!big||2*big.n<t.n)return t.code=current;
    const part=make(kids.slice(0,-1));
    const next=make([...big.kids,part]);
    if(2*big.n===t.n)return t.code=next.val<current.val?next:current;
    current=next;
  }
}
function key(parts){return pack(parts.map(unroot).sort(compare),false);}
function without(list,i){return list.slice(0,i).concat(list.slice(i+1));}
const bySize=[[]];
function multisets(rest,limit,emit,vs=[],lo=1,first=0){
  if(rest===0){emit(vs);return;}
  for(let k=lo;k<=Math.min(rest,limit);k++){
    for(let i=k===lo?first:0;i<bySize[k].length;i++){
      vs.push(bySize[k][i]);
      multisets(rest-k,limit,emit,vs,k,i);
      vs.pop();
    }
  }
}
for(let i=1;i<=10;i++){
  const a=[];
  multisets(i-1,i-1,x=>a.push(make(x)));
  bySize.push(a);
}
function check(n){
  const buckets=new Map();
  let count=0,skip=0,tested=0,miss=0,double=0;
  function enter(card,item){
    let group=buckets.get(card);
    if(group===undefined)buckets.set(card,[item]);else group.push(item);
  }
  multisets(n-1,Math.floor((n-1)/2),vs=>{
    count++;
    enter(key(vs),{id:count,root:make(vs),side:null,use:true});
  });
  if(n%2===0){
    const types=bySize[n/2];
    for(let i=0;i<types.length;i++) for(let j=i;j<types.length;j++){
      count++;
      let a=types[i],b=types[j];
      if(b.kids.length<a.kids.length)[a,b]=[b,a];
      let use=i!==j||a.kids.length>1;
      if(!use)skip++;
      const ca=key([...a.kids,b]),cb=key([...b.kids,a]);
      enter(ca,{id:count,root:a,side:b,use});
      if(cb!==ca)enter(cb,{id:count,root:b,side:a,use:false});
    }
  }
  function deck(row){
    const {root,side}=row;
    const all=new Set();
    // Store keys by sequences of child indices. The other half starts with b.
    const at=new Map();
    function walk(h,back,p){
      const kids=h.kids;
      const f=back?[...kids,back]:kids;
      const v=key(f);
      at.set(p,v);
      all.add(v);
      for(let i=0;i<kids.length;i++)walk(kids[i],make(without(f,i)),p+String.fromCharCode(65+i));
    }
    walk(root,side,"");
    if(side)walk(side,root,"b");
    const leaf=(t,p)=>t.kids.length?leaf(t.kids[0],p+"A"):p;
    const last=t=>String.fromCharCode(64+t.kids.length);
    function choice(){
      if(side){
        const a=root,b=side;
        if(a!==b){
          if(a.kids.length>1)return [leaf(a,""),leaf(b,"b")];
          return ["b",leaf(b,"b")];
        }
        if(a.kids.length<2)return [];
        return ["A",a.kids[0].n===1?leaf(a.kids.at(-1),last(a)):leaf(a,"")];
      }
      const kids=root.kids,a=kids[0],d=kids.at(-1),q=last(root);
      if(d.n*2!==n-1)return [leaf(a,"A"),d.n>a.n+1?leaf(d,q):"A"];
      if(kids.length===2){
        if(a===d)return ["A",leaf(a,"A")];
        if(Math.min(a.kids.length,d.kids.length)>=2)return [leaf(a,"A"),leaf(d,q)];
        return ["A",q];
      }
      if(kids.at(-2).n===d.n-1)return [q,leaf(d,q)];
      const rest=make(kids.slice(0,-1));
      function trim(t,p){
        for(let i=0;i<t.kids.length;i++){
          const small=without(t.kids,i);
          const v=t.kids[i],r=p+String.fromCharCode(65+i);
          if(v.n===1){if(make(small).val===d.val)return r;}
          else {
            // A trim can target a child missing from the desired multiset.
            const vals=d.kids.slice();
            let ok=true;
            for(const t of small){
              const z=vals.indexOf(t);
              if(z<0){ok=false;break;}
              vals.splice(z,1);
            }
            if(!ok||vals.length!==1)continue;
            function tryAll(t,p,goal){
              for(let j=0;j<t.kids.length;j++){
                let others=without(t.kids,j),w=t.kids[j],name=p+String.fromCharCode(65+j);
                if(w.n===1){if(make(others).val===goal.val)return name;}
                else {
                  let g=goal.kids.slice();
                  let fine=true;
                  for(let kid of others){let ix=g.indexOf(kid);if(ix<0){fine=false;break;}g.splice(ix,1);}
                  if(fine&&g.length===1){let result=tryAll(w,name,g[0]);if(result)return result;}
                }
              }
            }
            let found=tryAll(v,r,vals[0]);if(found)return found;
          }
        }
      }
      return [leaf(d,q),trim(rest,"")||leaf(rest,"")];
    }
    const picks=choice().map(x=>at.get(x));
    assert(!picks.includes(undefined));
    return {all,picks};
  }
  for(const group of buckets.values()){
    const sets=group.length>1?group.map(deck):null;
    for(let i=0;i<group.length;i++)if(group[i].use){
      tested++;
      if(!sets)continue;
      for(let j=0;j<group.length;j++)if(i!==j&&sets[i].picks.every(t=>sets[j].all.has(t))){
        if(!miss)console.log("first rival",n,group[i].id,group[j].id);
        miss++;
      }
    }
  }
  assert.equal(tested+skip,count);
  console.log(n,count,tested,skip,miss);
}
console.log("n trees centroid_target other_target rivals");
for(let n=3;n<=Number(process.argv[2]||20);n++)check(n);
