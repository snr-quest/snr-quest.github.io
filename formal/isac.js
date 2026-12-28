"use strict";
// Only the two displayed terms. No simulated data, ceiling or feasibility claim.
function isacEstimate(n,db,success){
  const q={90:1.2815515655446004,95:1.6448536269514722,99:2.3263478740408408}[success];
  const gamma=10**(db/10),grid=n*n,L=Math.log2(grid);
  const leading=(1+gamma)*L/gamma;
  const extra=Math.sqrt(2*(1+gamma)*L/Math.LN2)*q/gamma;
  return {grid,L,leading,extra,total:leading+extra};
}
function renderIllustration(){
  const n=$("isacN"),snr=$("isacSNR"),reliability=$("isacReliability");
  function update(){
    const db=Number(snr.value);
    const p=isacEstimate(Number(n.value),db,Number(reliability.value));
    $("isacDb").textContent=db+" dB";
    snr.setAttribute("aria-valuetext",db+" dB");
    $("isacGrid").textContent=p.grid.toLocaleString("en-US")+t(" 个格点"," grid pairs")+"  ·  L = "+p.L;
    $("isacLeading").textContent=p.leading.toFixed(2);
    $("isacExtra").textContent="+"+p.extra.toFixed(2);
    $("isacTotal").textContent="≈ "+p.total.toFixed(2);
    $("isacShare").style.width=100*p.leading/p.total+"%";
  }
  n.onchange=reliability.onchange=snr.oninput=update;
  update();
}
