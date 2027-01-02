// Independent signed-prefix rotation controls. No donor code.
function check(ok,msg){if(!ok)throw Error(msg);}
function choose(n,j){let c=1;for(let i=1;i<=j;i++)c=c*(n+1-i)/i;return c;}
function sums(k,mask){
 const ans=[];
 for(let shift=0;shift<k;shift++){
  let t=1,s=1;
  for(let j=0;j<k;j++){if(mask&(1<<((shift+j)%k)))t=-t;s+=t;}
  ans.push(s);
 }return ans;
}
function formula(k,M){
 let out=0;
 for(let j=1;j<k;j++){let T=k-2*j;if((T+1)%M!==0&&(1-T)%M!==0)out+=choose(k-1,j);}
 return out;
}
let pairs=0,words=0;
for(let k=3;k<=13;k+=2){
 const rows=[];
 for(let mask=1;mask<2**k;mask++){
  const s=sums(k,mask),neg=mask.toString(2).split("1").length-1;
  if(neg%2===1)check(s.includes(0),"antiperiodic zero");
  else {
   let t=1,T=1;
   for(let j=0;j<k-1;j++){if(mask&(1<<j))t=-t;T+=t;}
   check(s.includes(T+1)&&s.includes(1-T)&&s.every(a=>a===T+1||a===1-T),"periodic values");
  }
  rows.push(s);words++;
 }
 for(let M=2;M<=23;M++){
  const direct=rows.filter(s=>s.every(x=>x%M!==0)).length;
  check(direct===formula(k,M),"modular count");pairs++;
 }
 const old=2**(k-1)-1-choose(k,(k-1)/2);
 check(rows.filter(s=>s.every(x=>x!==0)).length===old,"exact-zero count");
}
check(formula(7,3)===21&&formula(7,9)===28,"specific counts");
check(sums(7,3)[0]===6&&sums(7,3).every(x=>x!==0),"exact-zero falsifier");
const gaps=[1n,1n,2n,2n,2n,2n,2n];let e=0n,N=1n;
for(const g of gaps){e+=g;N+=2n**e}
check(N===5463n&&N===3n*1821n,"binary witness");
console.log(JSON.stringify({pairs,words,k7mod3:formula(7,3),k7mod9:formula(7,9),binary:String(N)}));
