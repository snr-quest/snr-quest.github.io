"use strict";
// Independent browser replay. All comparisons, including pruning and ties, use integers.
function designCheck(x){
  const mode=x?.task==="crb-design-v2"?"C":x?.task==="nf-design-v2"?"AW":"";
  const bands={32:[2400,4799],64:[4800,9599],128:[9600,16000]};
  if(!mode||Object.keys(x).sort().join()!=="case,range100,sin10000,task"||
     typeof x.case!=="string"||!(/^[CAW](32|64|128)$/).test(x.case)||!mode.includes(x.case[0]))throw Error("format");
  const band=bands[x.case.slice(1)];
  if(!Number.isInteger(x.range100)||x.range100<band[0]||x.range100>band[1]||
     !Number.isInteger(x.sin10000)||Math.abs(x.sin10000)>7500)throw Error("domain");
  const S=100000000000000n,pi=314159265358979n,m=x.case[0],free=m!=="C";
  const r=BigInt(x.range100)*S/50n,s=BigInt(x.sin10000)*S/10000n;
  function root(n){
    let a=n,b=(a+1n)/2n;
    while(b<a){a=b;b=(b+n/b)/2n}
    return a;
  }
  function sensors(ref,model=m){
    return Array.from({length:33},(_,i)=>{
      const k=BigInt(i),t=r-k*s,z=t*t+k*k*(S*S-s*s),d=root(z);
      let w=S,a=0n,b=0n,u=pi*k*r/d,v=2n*pi*(d-t)/d;
      if(free&&(ref||model==="W")){
        w=S*r*r/z;a=k*r*S*S/z;b=-2n*t*S*S/z;
      }
      if(!ref&&model==="C"){u=pi*k;v=u*k}
      if(!ref&&model==="W"){u=pi*k*(r+k*s)/r;v=pi*(S*S-s*s)*k*k/(r*r)}
      return {w,a,b,u,v,M:[w,w*a,w*b,w*u,w*v,w*(a*a+u*u),w*(a*b+u*v),w*(b*b+v*v)]};
    });
  }
  function fit(rows,sites){
    const sums=Array(8).fill(0n);
    for(const j of sites)for(let k=0;k<8;k++)sums[k]+=rows[j].M[k];
    let [w,a,b,u,v,p,h,q]=sums;
    if(!free){w=1n;a=b=u=v=0n}
    const aa=w*p-a*a-u*u,bb=w*q-b*b-v*v,ab=w*h-a*b-u*v;
    const den=w*bb;
    return {n:aa*bb-ab*ab,d:den,costs:()=>rows.map(row=>{
      const dx=(w*row.a-a)*bb-(w*row.b-b)*ab,dy=(w*row.u-u)*bb-(w*row.v-v)*ab;
      return row.w*(dx*dx+dy*dy);
    })};
  }
  function earlier(a,b){
    const i=a.findIndex((v,j)=>v!==b[j]);
    return i>=0&&a[i]<b[i];
  }
  const uniform=Array.from({length:12},(_,i)=>Math.round(i*32/11));
  function optimize(rows){
    let best=uniform,f=fit(rows,best);
    function consider(sites){
      const g=fit(rows,sites),gap=g.n*f.d-g.d*f.n;
      if(gap>0n||(gap===0n&&earlier(sites,best))){best=sites;f=g}
    }
    for(;;){
      const prev=best;
      for(let j=1;j<32;j++)if(!prev.includes(j)){
        for(let i=1;i<=10;i++){
          const s=prev.slice();s[i]=j;consider(s.sort((a,b)=>a-b));
        }
      }
      if(prev===best)break;
    }
    const costs=f.costs(),den=f.d*f.d;
    const order=Array.from({length:31},(_,i)=>i+1).sort((a,b)=>costs[a]>costs[b]?-1:costs[a]<costs[b]?1:0);
    const prefix=[0n],pick=[0,32];
    for(const j of order)prefix.push(prefix.at(-1)+costs[j]);
    function visit(i,k,sum){
      if(i+k>31||(sum+prefix[i+k]-prefix[i])*f.d<f.n*den)return;
      if(!k){consider(pick.slice().sort((a,b)=>a-b));return}
      pick.push(order[i]);
      visit(i+1,k-1,sum+costs[order[i]]);
      pick.pop();
      visit(i+1,k,sum);
    }
    visit(0,10,costs[0]+costs[32]);
    return best;
  }
  const rows=sensors(true),simple=optimize(sensors(false)),optimal=optimize(rows);
  const a=fit(rows,simple),b=fit(rows,optimal),u=fit(rows,uniform);
  const loss=z=>Number(1000000n*(b.n*z.d-z.n*b.d)/(b.n*z.d));
  const value=loss(a);
  const out={value,penalty:Number(1000000n*(b.n*a.d-a.n*b.d)/(a.n*b.d)),uniform_loss:loss(u),simple,optimal};
  if(mode==="AW"){
    const peerSimple=optimize(sensors(false,m==="A"?"W":"A"));
    const peer_value=loss(fit(rows,peerSimple));
    out.peer_value=peer_value;
    out.diff=value-peer_value;
  }
  return out;
}
if(typeof module!=="undefined")module.exports={designCheck};
