// Independent check of the sharp example and the free-search near miss.
function failures(S) {
  if (new Set(S).size !== S.length || !S.every(x => /^[012]{11}$/.test(x))) throw Error('shape')
  let bad=0
  for(let i=0;i<S.length;i++) for(let j=0;j<i;j++) for(let k=0;k<j;k++)
    if(![...S[i]].some((a,t)=>new Set([a,S[j][t],S[k][t]]).size===3)) bad++
  return bad
}
const all=Array.from({length:27},(_,j)=>{
  const i=j%9,c=Math.floor(j/9),a=i%3,b=Math.floor(i/3),p=(a+b)%3,m=(a+2*b)%3,t=c>>1
  return [a,b,p,(p+c%2)%3,m,(m+c)%3,(m+2*c)%3,a,(a+t)%3,(a+2*t)%3,c].join('')
})
const keep=all.filter((_,i)=>i>=18||(i<9?i%3!==0:i%3!==2))
const trial='10020211112 02202111011 01121011200 11002002012 12102012112 22101222221 20221100012 10101001020 20010212020 20011010022 02021021110 11212220220 10100102210 00222022022 02020020221 20200221022 20010000101 12200000111 01002220000 00102210110 21212011221 10121222101 11220221202 00011202211 21012002202 10012121121 01001110012 00102121201 21122101111 21210102100 01120122120 12111120222 01110201012 02020112000 22022200210 12211001100 11221212011'.split(' ')
if(keep.length!==21||failures(keep)!==0||failures(all)!==18||trial.length!==37||failures(trial)!==27) throw Error('replay')
