# Atlas #499: exact singleton/universal prior and integer Bellman reduction

Written mathematics and integer replay, not Lean or a resolution of the unrestricted problem. Starting point: [PR #156](https://github.com/Svyable/500/pull/156), three-arrival 47/54 control. Published general upper bound 1−exp(1−e) ≈ 0.82062: https://arxiv.org/abs/2504.14251.

Take n offline slots and an n-arrival hidden graph consisting of f ≥ 1 universal arrivals and h = n−f singleton arrivals assigned uniformly without replacement to h distinct hidden offline slots, independently of the uniform arrival permutation. Offline optimum is n. The exact Bayes-optimal expected competitive ratio is
  R(n,f) = 1−f/n + f²/[n(h+1)] · (H_n−H_(f−1)).
In particular R(3,1)=47/54, R(8,4)=1793/2100. Each parameter pair has minimax ratio equal to this as well when the adversary is restricted to relabelings of the specified graph: a uniform offline label permutation symmetrizes the Bayes-optimal greedy policy, guaranteeing the same performance on all relabelings; Yao gives the converse.

Proof. Matching to a currently available neighbor weakly dominates skipping: after taking the neighbor, emulate the policy that would have skipped, losing at most its first later use of the extra occupied slot. In this prior all unused slots are symmetric at a universal arrival, including conditional on a fixed type word known to the algorithm. Every revealed singleton label is occupied after its arrival, so all currently unused slots are among the n−k labels not seen as singletons, and the next singleton is uniform among those n−k labels. Conditional on the type word, if U is the unused count and k distinct singletons have arrived, a singleton preserves the expectation of U/(n−k), whereas a universal decreases it by 1/(n−k). A universal always has room because fewer than n arrivals precede it. The terminal normalization is n−h=f. Uniform type words correspond bijectively to compositions of f into h+1 ordered gaps; by exchangeability each gap has mean f/(h+1). This gives the formula. n=1 harmless even when degree does not distinguish the types because the graph is trivial. If f=0, R=1.

Global family falsifier: reciprocal Jensen gives (H_n−H_(f−1))/(h+1) ≥ 2/(n+f). Hence loss ≤ x(1−x)/(1+x) ≤ 3−2√2, where x=f/n. Equivalently [(3−2√2)(1+x)−x(1−x)]=(x−(√2−1))² ≥0. Thus every finite prior in the entire family has R≥2√2−2>0.82062. Need intermediate degrees or hidden correlation to beat the published bound.

Exact asymptotic minimum (within this family): if f/n→t∈(0,1), R→1−t−t² log(t)/(1−t); the endpoints are both 1, since the Jensen upper bound on loss tends to zero. The minimum is 1−t*(1−t*)/(2−t*) ≈ 0.84377182685756 at the unique t*∈(0,1) solving 1−t+t(2−t)log t=0 (t*≈0.43060289781864). Indeed the loss derivative has the sign of this expression. In y=1−t the numerator becomes y+(1−y²)log(1−y); its derivative is y(−1−2log(1−y)), so it first decreases from 0, then increases to 1, and crosses zero exactly once in (0,1). Substitute the stationarity condition for the minimum ratio formula. No novelty claim.

Independent exact JavaScript control (Node or plain runner). Exhaustively counts 10,971,169 uniform scenarios across 36 pairs n≤8 varying all singleton label permutations and every uniform type word, then compares the direct greedy count to the exact rational formula by cross multiplication.

```js
let total=0;
const fact=n=>Array.from({length:n},(_,i)=>BigInt(i+1)).reduce((x,y)=>x*y,1n);
for(let n=1;n<=8;n++)for(let f=1;f<=n;f++){
  const masks=[];
  for(let x=0;x<2**n;x++){
    let s=0;for(let z=x;z;z&=z-1)s++;
    if(s===f)masks.push(x);
  }
  const h=n-f,perm=[];
  let worlds=0,score=0;
  function loop(i,seen){
    if(i<n){
      for(let j=0;j<n;j++)if(!(seen&(1<<j))){perm[i]=j;loop(i+1,seen|(1<<j));}
      return;
    }
    for(const word of masks){
      let used=0,k=0;
      for(let j=0;j<n;j++){
        let a;
        if((word>>j)&1){const free=((1<<n)-1)^used;a=free&(-free);}
        else a=1<<perm[k++];
        used|=a;
      }
      for(let z=used;z;z&=z-1)score++;
      worlds++;
    }
  }
  loop(0,0);
  const C=fact(n),Q=C*BigInt(h+1)*BigInt(n);
  const H=Array.from({length:h+1},(_,i)=>C/BigInt(f+i)).reduce((a,b)=>a+b,0n);
  const P=BigInt(h)*C*BigInt(h+1)+BigInt(f*f)*H;
  if(BigInt(score)*Q!==P*BigInt(worlds*n))throw Error([n,f,worlds,score,P,Q]);
  total+=worlds;
}
if(total!==10971169)throw Error(total);
console.log(total);
```

General exact Bellman instrument (written). A finite prior consists of hidden graphs g with integer weights w_g, each having an n-element multiset of neighborhood types; N_g(s) is the multiplicity of type s. For a vector C of counts in the observed prefix put W(C)=(n−|C|)!·Σ_g w_g Π_s (N_g(s))_(C_s), using falling factorials and zero whenever an observed count exceeds the multiplicity. Then W(C) is the total integer weight of graph + labelled permutation worlds compatible with any fixed prefix of counts C, independent of order, and Σ_s W(C+e_s)=W(C) at a nonterminal state. Policy actions don't reveal any extra information, so parameters (C,U) for matched-set U suffice. Put B=0 at terminal states; otherwise let B(C,U)=Σ_s max_a[B(C+e_s,U_a)+1_match W(C+e_s)], where choices are skip or choose a free neighbor a∈s\U and U_a is the new matched set. Backwards induction on residual length proves exact unnormalized Bayes reward. Divide B(0,∅) by n!Σ_g w_g OPT(g)>0 to obtain Yao upper bound (weighted ratio equivalent to choosing witness graph under the prior, no ratios divided incorrectly per hidden graph). Exchange argument allows dropping skip whenever a neighbor exists. Fast next check: compare this count quotient against naive graph-posterior DP for a mixed singleton/degree-two/universal fixture before scanning stronger priors.
