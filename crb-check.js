"use strict";
// Integer intervals for the ranking. Ordinary Numbers are only for display.
function crbCheck(obj){
  if(!obj||Object.keys(obj).sort().join()!=="a,b,distance,task"||obj.task!=="crb-array-v1"||
     ![32,64,128].includes(obj.distance))throw Error("track");
  const scale=10n**16n,r=BigInt(obj.distance*2);
  const ceil=(x,y)=>(x+y-1n)/y;
  function root(x){
    let a=x,b=(a+1n)/2n;
    while(b<a){a=b;b=(a+x/a)/2n}
    return a;
  }
  function read(sites){
    if(!Array.isArray(sites)||sites.length!==12||sites[0]!==0||sites[11]!==32||
       !sites.every((x,i)=>Number.isInteger(x)&&(!i||x>sites[i-1])))throw Error("sites");
    let s=0n,t=0n,u=0n,al=0n,ah=0n,cl=0n,ch=0n,bl=0n,bh=0n;
    for(const pos of sites){
      const m=BigInt(pos),q=m*m;
      s+=q;t+=q*m;u+=q*q;
      const d=root((r*r+q-r*m)*scale**2n),h=d+1n,z=(2n*r-m)*scale/2n;
      const n=r*m*scale**2n,v=2n*r*r*q*scale**3n;
      const a=n/h,A=ceil(n,d),b=v/(h*(h+z)),B=ceil(v,d*(d+z));
      al+=a*a;ah+=A*A;cl+=a*b;ch+=A*B;bl+=b*b;bh+=B*B;
    }
    if(s*u<=t*t||al*bl<=ch*ch)throw Error("singular");
    return {j:[s*u-t*t,u],lo:[al*bl-ch*ch,bl*scale**2n],hi:[ah*bh-cl*cl,bh*scale**2n]};
  }
  const a=read(obj.a),b=read(obj.b);
  const gap=([x,y],[u,v])=>Number(1000000n-ceil(1000000n*x*v,y*u));
  const first=gap(b.j,a.j),second=gap(a.hi,b.lo);
  // Recover angular variance in rad² using k=π per half-wavelength.
  const crb=([n,d])=>Number(d)/Number(n)/(1.5*Math.PI**2);
  return {ppm:Math.min(first,second),first,second,quadratic:[crb(a.j),crb(b.j)],spherical:[crb(a.lo),crb(b.lo)]};
}
if(typeof module!=="undefined")module.exports={crbCheck};
