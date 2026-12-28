"use strict";
// Display the proposed exponents only. No channel, solver or fitted constants.
function airPrediction(a,gap){
  const threshold=a*(a+1)/2;
  return {slots:a*a,before:threshold-1,threshold,order:gap==="root"?3:4};
}
let airSize=4,airGap="linear";
function renderIllustration(){
  const p=airPrediction(airSize,airGap);
  for(const button of $("airAntennas").querySelectorAll("button")){
    const a=Number(button.dataset.a);
    button.setAttribute("aria-pressed",String(a===airSize));
    button.onclick=()=>{airSize=a;renderIllustration()};
  }
  for(const button of $("airGaps").querySelectorAll("button")){
    const gap=button.dataset.gap;
    button.setAttribute("aria-pressed",String(gap===airGap));
    button.onclick=()=>{airGap=gap;renderIllustration()};
  }
  const cells=$("airCells");
  cells.replaceChildren();
  cells.style.gridTemplateColumns="repeat("+airSize+",1fr)";
  for(let i=0;i<p.slots;i++){
    const tile=document.createElement("i");
    if(i<p.before)tile.className="airInstalled";
    else if(i===p.before)tile.className="airNext";
    cells.append(tile);
  }
  $("airGridNote").textContent="T = "+p.threshold+"  /  A² = "+p.slots;
  $("airBefore").textContent=p.before+t(" 个单元"," units");
  $("airAfter").textContent=p.threshold+t(" 个单元"," units");
  $("airOrder").textContent=p.order===3?"η³":"η⁴";
  $("airText").textContent={
    zero:t("两条弱径同时到达，方向仍可以不同。猜想预测达到阈值后为四阶。",
           "The weak paths arrive together but may have distinct directions. Fourth order is predicted at the threshold."),
    linear:t("时延差和场幅度以相同速度缩小。猜想预测达到阈值后为四阶。",
             "The normalized gap shrinks at the same rate as the amplitude. Fourth order is predicted at the threshold."),
    root:t("时延差缩小得较慢。相同硬件预算下，猜想预测达到阈值后为三阶。",
           "The gap shrinks more slowly. With the same hardware budget, the prediction at the threshold changes to third order.")
  }[airGap];
}
