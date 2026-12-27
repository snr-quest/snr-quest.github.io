"use strict";
// Energy outside the 16 selected orthogonal beams, for one fixed 32-element example.
function illustrativeLoss(g,t){
  const n=32;
  let captured=0;
  for(let i=0;i<16;i++){
    const bin=i<8?i:i+g,phase=2*Math.PI*(t-bin)/n;
    let re=0,im=0;
    for(let j=0;j<n;j++){
      re+=Math.cos(j*phase);
      im+=Math.sin(j*phase);
    }
    captured+=(re*re+im*im)/(n*n);
  }
  return Math.max(0,Math.min(1,1-captured));
}
function illustrativePlans(samples){
  return [samples,3*samples].map(s=>{
    const bits=Math.floor(372/s);
    return [s,bits,s*bits,372-s*bits];
  });
}
function renderIllustration(){
  if($("exGap")){
    const update=()=>{
      const g=$("exGap").valueAsNumber,u=$("exOffset").valueAsNumber;
      const loss=illustrativeLoss(g,u);
      $("exGapValue").value=String(g);
      $("exAngle").value=u.toFixed(2);
      $("exSecond").style.left=((8+g)/32*100)+"%";
      $("exMarker").style.left=((u+.5)/32*100)+"%";
      $("exLoss").textContent=(loss*100).toFixed(3)+"%";
      $("exPoint").textContent=loss<=1/16?t("达标","Within limit"):t("超限","Over limit");
      $("exPoint").classList.toggle("exMiss",loss>1/16);
    };
    $("exGap").oninput=$("exOffset").oninput=update;
    update();
  }
  if($("exSamples")){
    const field=$("exSamples"),choices=document.querySelectorAll(".exChoices button");
    const update=()=>{
      const count=field.valueAsNumber;
      $("exSampleCount").value=String(count);
      for(const button of choices)button.setAttribute("aria-pressed",String(Number(button.dataset.count)===count));
      $("exPlans").replaceChildren(...illustrativePlans(count).map(plan=>{
        const tr=node("tr");
        for(const value of plan)tr.append(node("td","",String(value)));
        return tr;
      }));
    };
    field.oninput=update;
    for(const button of choices)button.onclick=()=>{field.value=button.dataset.count;update()};
    update();
  }
}
