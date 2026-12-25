import DifferencePhase
import Mathlib.Tactic
set_option maxHeartbeats 1000000

open Finset
open B3DifferencePhase
namespace B3DifferenceDefect

/-- The actual positive-difference owner condition, not a mere cardinality
    test on a proposed distance support. -/
def IsB2 (A : Finset ℤ) : Prop :=
  Set.InjOn (fun p : ℤ×ℤ => p.1-p.2) ↑(positivePairs A)

theorem owner {A : Finset ℤ} (hB : IsB2 A)
    {x y u v : ℤ} (hx:x∈A) (hy:y∈A) (hu:u∈A) (hv:v∈A)
    (hxy:y<x) (huv:v<u) (he:x-y=u-v) : x=u ∧ y=v := by
  have h1 : (x,y)∈positivePairs A := by simp [positivePairs,hx,hy,hxy]
  have h2 : (u,v)∈positivePairs A := by simp [positivePairs,hu,hv,huv]
  exact Prod.mk.inj (hB h1 h2 he)

theorem isB2_of_isB3 {A : Finset ℤ} (h : GreenB3.IsB3 A) : IsB2 A :=
  positivePairs_inj h

theorem pair_perm {A:Finset ℤ} (hB:IsB2 A) {a b c d:ℤ}
    (ha:a∈A) (hb:b∈A) (hc:c∈A) (hd:d∈A)
    (h:a+b=c+d) : (a=c ∧ b=d) ∨ (a=d ∧ b=c) := by
  rcases lt_trichotomy a c with hlt|he|hgt
  · right
    have ho := owner hB hc ha hb hd hlt (by omega) (by omega)
    omega
  · left
    omega
  · right
    have ho := owner hB ha hc hd hb hgt (by omega) (by omega)
    omega

def genuine (A : Finset ℤ) (b a : ℤ) : Finset ℤ :=
  (intervalInterior A b a).image (fun c=>c-b) ∪
    (intervalInterior A b a).image (fun c=>a-c)

def localBad (A : Finset ℤ) (b a : ℤ) : Finset ℤ :=
  candidate (a-b) (positiveDiff A) \ genuine A b a

theorem mem_genuine {A:Finset ℤ} {a b p:ℤ} :
    p∈genuine A b a ↔
      p+b∈intervalInterior A b a ∨ a-p∈intervalInterior A b a := by
  simp only [genuine,mem_union,mem_image]
  constructor
  · rintro (⟨c,hc,h⟩|⟨c,hc,h⟩)
    · left; rwa [show p+b=c by omega]
    · right; rwa [show a-p=c by omega]
  · rintro (h|h)
    · exact Or.inl ⟨p+b,h,by omega⟩
    · exact Or.inr ⟨a-p,h,by omega⟩

theorem genuine_subset {A:Finset ℤ} {a b:ℤ}
    (ha:a∈A) (hb:b∈A) : genuine A b a ⊆ candidate (a-b) (positiveDiff A) := by
  intro p hp
  rw [mem_genuine] at hp
  simp only [intervalInterior,mem_filter] at hp
  simp only [candidate,mem_filter,mem_positiveDiff]
  rcases hp with ⟨hp,h1,h2⟩|⟨hp,h1,h2⟩
  · exact ⟨⟨by omega,p+b,hp,b,hb,by omega⟩,by omega,by omega,
      by omega,a,ha,p+b,hp,by omega⟩
  · exact ⟨⟨by omega,a,ha,a-p,hp,by omega⟩,by omega,by omega,
      by omega,a-p,hp,b,hb,by omega⟩

theorem genuine_disjoint {A:Finset ℤ} {a b:ℤ}
    (hB:IsB2 A) (ha:a∈A) (hb:b∈A) :
    Disjoint ((intervalInterior A b a).image (fun c=>c-b))
      ((intervalInterior A b a).image (fun c=>a-c)) := by
  rw [Finset.disjoint_left]
  intro p hp hq
  rw [mem_image] at hp hq
  obtain ⟨x,hx,h1⟩ := hp
  obtain ⟨y,hy,h2⟩ := hq
  simp only [intervalInterior,mem_filter] at hx hy
  have h := owner hB hx.1 hb ha hy.1 hx.2.1 hy.2.2 (by omega)
  omega

theorem genuine_card {A:Finset ℤ} {a b:ℤ}
    (hB:IsB2 A) (ha:a∈A) (hb:b∈A) :
    (genuine A b a).card=2*(intervalInterior A b a).card := by
  rw [genuine,card_union_of_disjoint (genuine_disjoint hB ha hb),
    card_image_of_injective _ (fun x y h=>by omega),
    card_image_of_injective _ (fun x y h=>by omega)]
  omega

/-- Every spurious split remembers its unique actual interval. -/
def ledger (A:Finset ℤ) : Finset ((ℤ×ℤ)×ℤ) :=
  (positivePairs A).biUnion fun q =>
    (localBad A q.2 q.1).image fun p=>(q,p)

theorem mem_ledger {A:Finset ℤ} {a b p:ℤ} :
    ((a,b),p)∈ledger A ↔ (a,b)∈positivePairs A ∧ p∈localBad A b a := by
  simp [ledger]

theorem ledger_card (A:Finset ℤ) :
    (ledger A).card=∑ q∈positivePairs A,(localBad A q.2 q.1).card := by
  rw [ledger,card_biUnion]
  · apply sum_congr rfl
    intro q _
    exact card_image_of_injective _ (fun x y h => (Prod.mk.inj h).2)
  · intro q _ r _ hne
    change Disjoint ((localBad A q.2 q.1).image fun p=>(q,p))
      ((localBad A r.2 r.1).image fun p=>(r,p))
    rw [Finset.disjoint_left]
    intro t ht hu
    rw [mem_image] at ht hu
    obtain ⟨p,hp,rfl⟩ := ht
    obtain ⟨p',hp',he⟩ := hu
    exact hne (Prod.mk.inj he).1.symm

def splitCount (P:Finset ℤ) : ℕ := ∑ d∈P,(candidate d P).card

def defect (A:Finset ℤ) : ℕ :=
  splitCount (positiveDiff A) - 2*A.card.choose 3

theorem splitCount_eq {A:Finset ℤ} (hB:IsB2 A) :
    splitCount (positiveDiff A)=2*A.card.choose 3+(ledger A).card := by
  classical
  unfold splitCount
  rw [positiveDiff_image,Finset.sum_image hB]
  rw [←positiveDiff_image,ledger_card]
  calc
    _ = ∑ q∈positivePairs A, (2*(intervalInterior A q.2 q.1).card+
        (localBad A q.2 q.1).card) := by
      apply sum_congr rfl
      intro q hq
      simp only [positivePairs,mem_filter,mem_product] at hq
      have h := card_sdiff_add_card_eq_card (genuine_subset hq.1.1 hq.1.2)
      change (localBad A q.2 q.1).card+(genuine A q.2 q.1).card =
        (candidate (q.1-q.2) (positiveDiff A)).card at h
      rw [genuine_card hB hq.1.1 hq.1.2] at h
      omega
    _ = _ := by
      rw [sum_add_distrib,←mul_sum,←rankTriples_fibers,rankTriples_choose]

theorem ledger_eq_defect {A:Finset ℤ} (hB:IsB2 A) :
    (ledger A).card=defect A := by
  unfold defect
  rw [splitCount_eq hB]
  omega

/-- The signed two-positive/one-negative collision shape gives exactly
    one spurious split iff the two triple multisets differ. -/
theorem genuine_collision_iff {A:Finset ℤ} (hB:IsB2 A)
    {x y u v a b:ℤ} (hx:x∈A) (hy:y∈A) (hu:u∈A) (hv:v∈A)
    (ha:a∈A) (hb:b∈A) (hp:y<x) (hq:v<u)
    (hs:x-y+u-v=a-b) :
    x-y∈genuine A b a ↔ ({x,u,b}:Multiset ℤ)={y,v,a} := by
  constructor
  · intro h
    rw [mem_genuine] at h
    simp only [intervalInterior,mem_filter] at h
    rcases h with ⟨hc,h1,h2⟩|⟨hc,h1,h2⟩
    · have ho := owner hB hx hy hc hb hp (by omega) (by omega)
      have ho' := owner hB hu hv ha hc hq (by omega) (by omega)
      apply GreenB3.multiset_triple_eq_iff_perm.mpr
      exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega,by omega,by omega⟩)))
    · have ho := owner hB hx hy ha hc hp (by omega) (by omega)
      have ho' := owner hB hu hv hc hb hq (by omega) (by omega)
      apply GreenB3.multiset_triple_eq_iff_perm.mpr
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega,by omega,by omega⟩))))
  · intro h
    rw [GreenB3.multiset_triple_eq_iff_perm] at h
    rw [mem_genuine]
    rcases h with h|h|h|h|h|h
    · omega
    · omega
    · omega
    · left
      rw [intervalInterior,mem_filter]
      have he : x-y+b=x := by omega
      exact ⟨by simpa [he] using hx,by omega,by omega⟩
    · right
      rw [intervalInterior,mem_filter]
      have he : a-(x-y)=u := by omega
      exact ⟨by simpa [he] using hu,by omega,by omega⟩
    · omega


abbrev PairTriple := ((ℤ×ℤ)×(ℤ×ℤ))×(ℤ×ℤ)

def collisions (A:Finset ℤ) : Finset PairTriple :=
  (((A×ˢA)×ˢ(A×ˢA))×ˢ(A×ˢA)).filter fun t =>
    t.1.1.1+t.1.2.1+t.2.1=t.1.1.2+t.1.2.2+t.2.2 ∧
    ({t.1.1.1,t.1.2.1,t.2.1}:Multiset ℤ)≠
      {t.1.1.2,t.1.2.2,t.2.2}

def normal (A:Finset ℤ) : Finset PairTriple :=
  (collisions A).filter fun t =>
    t.1.1.2<t.1.1.1 ∧ t.1.2.2<t.1.2.1 ∧ t.2.1<t.2.2

def normalMap (t:PairTriple) : (ℤ×ℤ)×ℤ :=
  ((t.2.2,t.2.1),t.1.1.1-t.1.1.2)

theorem normal_image {A:Finset ℤ} (hB:IsB2 A) :
    (normal A).image normalMap=ledger A := by
  ext z
  rcases z with ⟨⟨a,b⟩,p⟩
  rw [mem_image,mem_ledger]
  constructor
  · rintro ⟨⟨⟨⟨x,y⟩,⟨u,v⟩⟩,⟨b',a'⟩⟩,ht,he⟩
    simp only [normalMap,Prod.mk.injEq] at he
    obtain ⟨⟨rfl,rfl⟩,rfl⟩ := he
    simp only [normal,collisions,mem_filter,mem_product] at ht
    obtain ⟨⟨⟨⟨⟨hx,hy⟩,⟨hu,hv⟩⟩,⟨hb,ha⟩⟩,hs,hn⟩,hp,hq,hba⟩ := ht
    refine ⟨by simp [positivePairs,ha,hb,hba],mem_sdiff.mpr ⟨?_,?_⟩⟩
    · simp only [candidate,mem_filter,mem_positiveDiff]
      exact ⟨⟨by omega,x,hx,y,hy,rfl⟩,by omega,by omega,
        by omega,u,hu,v,hv,by omega⟩
    · intro hg
      exact hn ((genuine_collision_iff hB hx hy hu hv ha hb hp hq (by omega)).mp hg)
  · rintro ⟨hab,hbad⟩
    simp only [positivePairs,mem_filter,mem_product] at hab
    obtain ⟨⟨ha,hb⟩,hba⟩ := hab
    obtain ⟨hc,hn⟩ := mem_sdiff.mp hbad
    simp only [candidate,mem_filter,mem_positiveDiff] at hc
    obtain ⟨⟨_,x,hx,y,hy,he⟩,hp,hq,_,u,hu,v,hv,he'⟩ := hc
    refine ⟨(( (x,y),(u,v)),(b,a)),?_,?_⟩
    · simp only [normal,collisions,mem_filter,mem_product]
      refine ⟨⟨⟨⟨⟨hx,hy⟩,⟨hu,hv⟩⟩,⟨hb,ha⟩⟩,by omega,?_⟩,
        by omega,by omega,hba⟩
      intro heq
      have hg := (genuine_collision_iff hB hx hy hu hv ha hb (by omega) (by omega)
        (by omega)).mpr heq
      rw [he] at hg
      exact hn hg
    · simp [normalMap,he]

theorem normal_inj {A:Finset ℤ} (hB:IsB2 A) :
    Set.InjOn normalMap ↑(normal A) := by
  intro t ht r hr he
  rcases t with ⟨⟨⟨x,y⟩,⟨u,v⟩⟩,⟨b,a⟩⟩
  rcases r with ⟨⟨⟨x',y'⟩,⟨u',v'⟩⟩,⟨b',a'⟩⟩
  simp only [normalMap,Prod.mk.injEq] at he
  obtain ⟨⟨rfl,rfl⟩,he⟩ := he
  simp only [mem_coe,normal,collisions,mem_filter,mem_product] at ht hr
  obtain ⟨⟨⟨⟨⟨hx,hy⟩,⟨hu,hv⟩⟩,⟨hb,ha⟩⟩,hs,hn⟩,hp,hq,hba⟩ := ht
  obtain ⟨⟨⟨⟨⟨hx',hy'⟩,⟨hu',hv'⟩⟩,⟨_,_⟩⟩,hs',hn'⟩,hp',hq',_⟩ := hr
  obtain ⟨rfl,rfl⟩ := owner hB hx hy hx' hy' hp hp' he
  obtain ⟨rfl,rfl⟩ := owner hB hu hv hu' hv' hq hq' (by omega)
  rfl

theorem normal_card {A:Finset ℤ} (hB:IsB2 A) :
    (normal A).card=defect A := by
  rw [←ledger_eq_defect hB,←normal_image hB,card_image_of_injOn (normal_inj hB)]

def rotate (t:PairTriple) : PairTriple := ((t.1.2,t.2),t.1.1)
def flip (t:PairTriple) : PairTriple :=
  (((t.1.1.2,t.1.1.1),(t.1.2.2,t.1.2.1)),(t.2.2,t.2.1))

theorem rotate_mem {A:Finset ℤ} (t:PairTriple) :
    rotate t∈collisions A ↔ t∈collisions A := by
  rcases t with ⟨⟨⟨x,y⟩,⟨u,v⟩⟩,⟨b,a⟩⟩
  simp only [rotate,collisions,mem_filter,mem_product,ne_eq,
    GreenB3.multiset_triple_eq_iff_perm]
  constructor
  · rintro ⟨⟨⟨⟨hu,hv⟩,⟨hb,ha⟩⟩,⟨hx,hy⟩⟩,hs,hn⟩
    exact ⟨⟨⟨⟨hx,hy⟩,⟨hu,hv⟩⟩,⟨hb,ha⟩⟩,by omega,by omega⟩
  · rintro ⟨⟨⟨⟨hx,hy⟩,⟨hu,hv⟩⟩,⟨hb,ha⟩⟩,hs,hn⟩
    exact ⟨⟨⟨⟨hu,hv⟩,⟨hb,ha⟩⟩,⟨hx,hy⟩⟩,by omega,by omega⟩

theorem flip_mem {A:Finset ℤ} (t:PairTriple) :
    flip t∈collisions A ↔ t∈collisions A := by
  rcases t with ⟨⟨⟨x,y⟩,⟨u,v⟩⟩,⟨b,a⟩⟩
  simp only [flip,collisions,mem_filter,mem_product]
  constructor
  · rintro ⟨⟨⟨⟨hy,hx⟩,⟨hv,hu⟩⟩,⟨ha,hb⟩⟩,hs,hn⟩
    exact ⟨⟨⟨⟨hx,hy⟩,⟨hu,hv⟩⟩,⟨hb,ha⟩⟩,hs.symm,Ne.symm hn⟩
  · rintro ⟨⟨⟨⟨hx,hy⟩,⟨hu,hv⟩⟩,⟨hb,ha⟩⟩,hs,hn⟩
    exact ⟨⟨⟨⟨hy,hx⟩,⟨hv,hu⟩⟩,⟨ha,hb⟩⟩,hs.symm,Ne.symm hn⟩

theorem collision_ne {A:Finset ℤ} (hB:IsB2 A) {t:PairTriple}
    (ht:t∈collisions A) :
    t.1.1.1≠t.1.1.2 ∧ t.1.2.1≠t.1.2.2 ∧ t.2.1≠t.2.2 := by
  rcases t with ⟨⟨⟨x,y⟩,⟨u,v⟩⟩,⟨b,a⟩⟩
  simp only [collisions,mem_filter,mem_product] at ht
  obtain ⟨⟨⟨⟨hx,hy⟩,⟨hu,hv⟩⟩,⟨hb,ha⟩⟩,hs,hn⟩ := ht
  change x≠y ∧ u≠v ∧ b≠a
  refine ⟨?_,?_,?_⟩
  · intro he
    have h := pair_perm hB hu hb hv ha (by omega)
    apply hn
    rw [GreenB3.multiset_triple_eq_iff_perm]
    rcases h with h|h <;> omega
  · intro he
    have h := pair_perm hB hx hb hy ha (by omega)
    apply hn
    rw [GreenB3.multiset_triple_eq_iff_perm]
    rcases h with h|h <;> omega
  · intro he
    have h := pair_perm hB hx hu hy hv (by omega)
    apply hn
    rw [GreenB3.multiset_triple_eq_iff_perm]
    rcases h with h|h <;> omega

def turn (t:PairTriple) (i:Fin 3) (b:Bool) : PairTriple :=
  let u := if i.val=0 then t else if i.val=1 then rotate t else rotate (rotate t)
  if b then flip u else u

def orbitMap (q:PairTriple×(Fin 3×Bool)) : PairTriple :=
  turn q.1 q.2.1 q.2.2

theorem orbit_image {A:Finset ℤ} (hB:IsB2 A) :
    ((normal A)×ˢ((univ:Finset (Fin 3))×ˢ(univ:Finset Bool))).image orbitMap =
      collisions A := by
  ext t
  rw [mem_image]
  constructor
  · rintro ⟨⟨r,⟨i,b⟩⟩,hr,rfl⟩
    simp only [mem_product,mem_univ,and_true,normal,mem_filter] at hr
    have hc := hr.1
    fin_cases i <;> cases b <;> simp [orbitMap,turn,rotate_mem,flip_mem,hc]
  · intro ht
    have hn := collision_ne hB ht
    have hs : t.1.1.1+t.1.2.1+t.2.1=t.1.1.2+t.1.2.2+t.2.2 :=
      (mem_filter.mp ht).2.1
    rcases t with ⟨⟨⟨x,y⟩,⟨u,v⟩⟩,⟨b,a⟩⟩
    simp only at hn hs
    have memN (r:PairTriple) (hr:r∈collisions A)
        (h1:r.1.1.2<r.1.1.1) (h2:r.1.2.2<r.1.2.1) (h3:r.2.1<r.2.2) :
        r∈normal A := mem_filter.mpr ⟨hr,h1,h2,h3⟩
    by_cases hx : y<x
    · by_cases hu : v<u
      · have hN : (((x,y),(u,v)),(b,a))∈normal A :=
          memN _ ht hx hu (by change b<a; omega)
        exact ⟨⟨(((x,y),(u,v)),(b,a)),(0,false)⟩,
          by simp [hN],by simp [orbitMap,turn]⟩
      · by_cases hb : a<b
        · have hr := (rotate_mem (A:=A) (((x,y),(u,v)),(b,a))).mpr ht
          have hr' := (rotate_mem (A:=A) (rotate (((x,y),(u,v)),(b,a)))).mpr hr
          let r := rotate (rotate (((x,y),(u,v)),(b,a)))
          have hN : r∈normal A := memN _ hr' (by dsimp [r,rotate]; omega)
            (by dsimp [r,rotate]; omega) (by dsimp [r,rotate]; omega)
          exact ⟨(r,(1,false)),by simp [hN],by simp [orbitMap,turn,r,rotate]⟩
        · let r := flip (rotate (((x,y),(u,v)),(b,a)))
          have hr := (rotate_mem (A:=A) (((x,y),(u,v)),(b,a))).mpr ht
          have hN : r∈normal A := memN _ ((flip_mem _).mpr hr)
            (by dsimp [r,rotate,flip]; omega) (by dsimp [r,rotate,flip]; omega)
            (by dsimp [r,rotate,flip]; omega)
          exact ⟨(r,(2,true)),by simp [hN],by simp [orbitMap,turn,r,rotate,flip]⟩
    · by_cases hu : v<u
      · by_cases hb : a<b
        · let r := rotate (((x,y),(u,v)),(b,a))
          have hN : r∈normal A := memN _ ((rotate_mem _).mpr ht)
            (by dsimp [r,rotate]; omega) (by dsimp [r,rotate]; omega)
            (by dsimp [r,rotate]; omega)
          exact ⟨(r,(2,false)),by simp [hN],by simp [orbitMap,turn,r,rotate]⟩
        · let r := flip (rotate (rotate (((x,y),(u,v)),(b,a))))
          have hr := (rotate_mem _).mpr ((rotate_mem _).mpr ht)
          have hN : r∈normal A := memN _ ((flip_mem _).mpr hr)
            (by dsimp [r,rotate,flip]; omega) (by dsimp [r,rotate,flip]; omega)
            (by dsimp [r,rotate,flip]; omega)
          exact ⟨(r,(1,true)),by simp [hN],by simp [orbitMap,turn,r,rotate,flip]⟩
      · let r := flip (((x,y),(u,v)),(b,a))
        have hN : r∈normal A := memN _ ((flip_mem _).mpr ht)
          (by dsimp [r,flip]; omega) (by dsimp [r,flip]; omega)
          (by dsimp [r,flip]; omega)
        exact ⟨(r,(0,true)),by simp [hN],by simp [orbitMap,turn,r,flip]⟩

theorem orbit_inj {A:Finset ℤ} :
    Set.InjOn orbitMap
      ↑((normal A)×ˢ((univ:Finset (Fin 3))×ˢ(univ:Finset Bool))) := by
  intro t ht r hr he
  rcases t with ⟨⟨⟨⟨x,y⟩,⟨u,v⟩⟩,⟨b,a⟩⟩,⟨i,k⟩⟩
  rcases r with ⟨⟨⟨⟨x',y'⟩,⟨u',v'⟩⟩,⟨b',a'⟩⟩,⟨j,l⟩⟩
  simp only [mem_coe,mem_product,mem_univ,and_true,normal,mem_filter] at ht hr
  obtain ⟨_,hp,hq,hba⟩ := ht
  obtain ⟨_,hp',hq',hba'⟩ := hr
  fin_cases i <;> fin_cases j <;> cases k <;> cases l <;>
    simp [orbitMap,turn,rotate,flip,Prod.mk.injEq] at he ⊢ <;> omega

theorem collision_count {A:Finset ℤ} (hB:IsB2 A) :
    (collisions A).card=6*defect A := by
  rw [←orbit_image hB,card_image_of_injOn orbit_inj,card_product,card_product,
    card_univ,Fintype.card_fin,card_univ,Fintype.card_bool,normal_card hB]
  omega

theorem defect_zero_iff {A:Finset ℤ} (hB:IsB2 A) :
    defect A=0 ↔ GreenB3.IsB3 A := by
  constructor
  · intro hz a ha b hb c hc d hd e he f hf hsum
    by_contra h
    have hc' : (((a,d),(b,e)),(c,f))∈collisions A := by
      simp [collisions,ha,hb,hc,hd,he,hf,hsum]
      simpa only [Multiset.insert_eq_cons] using h
    have hcard := collision_count hB
    rw [hz,mul_zero] at hcard
    simp [card_eq_zero.mp hcard] at hc'
  · intro h
    unfold defect splitCount
    rw [positiveDiff_ordered_triples h]
    omega


def crossEdges (A:Finset ℤ) (D:ℤ) : Finset (ℤ×ℤ) :=
  ((interior D A)×ˢ(reflect D (interior D A))).filter fun q =>
    |q.1-q.2|∈positiveDiff A

def edgeMap (D:ℤ) (q:ℤ×ℤ) : (ℤ×ℤ)×ℤ :=
  if q.2<q.1 then ((q.1,0),q.2) else ((D,D-q.2),q.1)

theorem phase_disjoint {A:Finset ℤ} {D:ℤ}
    (hN:Normalized D A) (hB:IsB2 A) :
    Disjoint (interior D A) (reflect D (interior D A)) := by
  rw [Finset.disjoint_left]
  intro x hx hy
  rw [mem_reflect,mem_interior] at hy
  rw [mem_interior] at hx
  have he := owner hB hx.1 hN.1 hN.2.1 hy.1 hx.2.1 (by omega) (by omega)
  omega

theorem edgeMap_mem {A:Finset ℤ} {D:ℤ} (hN:Normalized D A) (hB:IsB2 A)
    {q:ℤ×ℤ} (hq:q∈crossEdges A D) : edgeMap D q∈ledger A := by
  rcases q with ⟨x,y⟩
  simp only [crossEdges,mem_filter,mem_product,mem_reflect,mem_interior] at hq
  obtain ⟨⟨⟨hx,hx0,hxD⟩,⟨hy,hy0,hyD⟩⟩,he⟩ := hq
  have hxy : x≠y := by
    intro h
    have he := owner hB hx hN.1 hN.2.1 hy hx0 (by omega) (by omega)
    omega
  by_cases hlt : y<x
  · rw [edgeMap,ite_eq_left hlt,mem_ledger]
    refine ⟨by simp [positivePairs,hx,hN.1,hx0],mem_sdiff.mpr ⟨?_,?_⟩⟩
    · rw [candidate,mem_filter]
      refine ⟨?_,by omega,by omega,?_⟩
      · exact mem_positiveDiff.mpr ⟨by omega,D,hN.2.1,D-y,hy,by omega⟩
      · simpa [abs_of_pos (show 0<x-y by omega)] using he
    · intro hg
      rw [mem_genuine] at hg
      simp only [intervalInterior,mem_filter,add_zero] at hg
      rcases hg with ⟨hh,h1,h2⟩|⟨hh,h1,h2⟩
      · have ho := owner hB hh hN.1 hN.2.1 hy h1 (by omega) (by omega)
        omega
      · have ho := owner hB hx hh hN.2.1 hy (by omega) (by omega) (by omega)
        omega
  · have hgt : x<y := by omega
    rw [edgeMap,ite_eq_right hlt,mem_ledger]
    refine ⟨by simp [positivePairs,hN.2.1,hy,show D-y<D by omega],
      mem_sdiff.mpr ⟨?_,?_⟩⟩
    · rw [candidate,mem_filter]
      refine ⟨mem_positiveDiff.mpr ⟨hx0,x,hx,0,hN.1,by omega⟩,by omega,by omega,?_⟩
      have heq : D-(D-y)-x=|x-y| := by rw [abs_of_neg (show x-y<0 by omega)]; omega
      rwa [heq]
    · intro hg
      rw [mem_genuine] at hg
      simp only [intervalInterior,mem_filter] at hg
      rcases hg with ⟨hh,h1,h2⟩|⟨hh,h1,h2⟩
      · have ho := owner hB hh hy hx hN.1 (by omega) hx0 (by omega)
        omega
      · have ho := owner hB hN.2.1 hh hx hN.1 (by omega) hx0 (by omega)
        omega

theorem edgeMap_inj {A:Finset ℤ} {D:ℤ} :
    Set.InjOn (edgeMap D) ↑(crossEdges A D) := by
  intro q hq r hr he
  rcases q with ⟨x,y⟩
  rcases r with ⟨u,v⟩
  simp only [mem_coe,crossEdges,mem_filter,mem_product,mem_reflect,mem_interior] at hq hr
  have hxD := hq.1.1.2.2
  have huD := hr.1.1.2.2
  by_cases h1 : y<x <;> by_cases h2 : v<u
  · simp only [edgeMap,ite_eq_left h1,ite_eq_left h2,Prod.mk.injEq] at he
    exact Prod.ext he.1.1 he.2
  · simp only [edgeMap,ite_eq_left h1,ite_eq_right h2,Prod.mk.injEq] at he
    omega
  · simp only [edgeMap,ite_eq_right h1,ite_eq_left h2,Prod.mk.injEq] at he
    omega
  · simp only [edgeMap,ite_eq_right h1,ite_eq_right h2,Prod.mk.injEq] at he
    exact Prod.ext he.2 (by omega)

theorem edgeMap_not_diameter {A:Finset ℤ} {D:ℤ} {q:ℤ×ℤ}
    (hq:q∈crossEdges A D) : (edgeMap D q).1≠(D,0) := by
  rcases q with ⟨x,y⟩
  simp only [crossEdges,mem_filter,mem_product,mem_reflect,mem_interior] at hq
  have hxD := hq.1.1.2.2
  have hy0 := hq.1.2.2.1
  by_cases h : y<x
  · rw [edgeMap,ite_eq_left h]
    intro he
    have h' := congrArg Prod.fst he
    change x=D at h'
    omega
  · rw [edgeMap,ite_eq_right h]
    intro he
    have h' := congrArg Prod.snd he
    change D-y=0 at h'
    omega

/-- Price the entire diameter decoder failure by distinct actual local
    split defects. Extra candidates use the diameter fiber; cross edges
    inject into strictly different fibers. -/
theorem diameter_repair_budget {A:Finset ℤ} {D:ℤ}
    (hN:Normalized D A) (hB:IsB2 A) (hD:0<D) :
    (localBad A 0 D).card+(crossEdges A D).card≤defect A := by
  let E := (localBad A 0 D).image fun p=>((D,(0:ℤ)),p)
  let C := (crossEdges A D).image (edgeMap D)
  have hE : E⊆ledger A := by
    intro t ht
    obtain ⟨p,hp,rfl⟩ := mem_image.mp ht
    exact mem_ledger.mpr ⟨by simp [positivePairs,hN.1,hN.2.1,hD],hp⟩
  have hC : C⊆ledger A := by
    intro t ht
    obtain ⟨q,hq,rfl⟩ := mem_image.mp ht
    exact edgeMap_mem hN hB hq
  have hdisj : Disjoint E C := by
    rw [Finset.disjoint_left]
    intro t ht hu
    obtain ⟨p,hp,rfl⟩ := mem_image.mp ht
    obtain ⟨q,hq,he⟩ := mem_image.mp hu
    exact edgeMap_not_diameter hq (congrArg Prod.fst he)
  have hcardE : E.card=(localBad A 0 D).card :=
    card_image_of_injective _ (fun x y h=> (Prod.mk.inj h).2)
  have hcardC : C.card=(crossEdges A D).card :=
    card_image_of_injOn edgeMap_inj
  calc
    _ = (E∪C).card := by rw [card_union_of_disjoint hdisj,hcardE,hcardC]
    _ ≤ (ledger A).card := card_le_card (union_subset hE hC)
    _ = _ := ledger_eq_defect hB

theorem interior_card {A:Finset ℤ} {D:ℤ}
    (hN:Normalized D A) (hD:0<D) :
    (interior D A).card=A.card-2 := by
  have hset : interior D A=A\{0,D} := by
    ext x
    simp only [mem_interior,mem_sdiff,mem_insert,mem_singleton]
    constructor
    · rintro ⟨hx,h0,hD'⟩
      exact ⟨hx,by omega⟩
    · rintro ⟨hx,hne⟩
      have h := hN.2.2 x hx
      exact ⟨hx,by omega,by omega⟩
  have hsub : ({0,D}:Finset ℤ)⊆A := by
    intro x hx
    simp only [mem_insert,mem_singleton] at hx
    rcases hx with rfl|rfl
    · exact hN.1
    · exact hN.2.1
  rw [hset,card_sdiff_of_subset hsub]
  simp [show (0:ℤ)≠D by omega]

theorem diameter_genuine {A:Finset ℤ} {D:ℤ} :
    genuine A 0 D=interior D A∪reflect D (interior D A) := by
  ext x
  rw [mem_genuine,mem_union,mem_reflect]
  simp [intervalInterior,mem_interior]

theorem observable_extras {A:Finset ℤ} {D:ℤ}
    (hN:Normalized D A) (hB:IsB2 A) (hD:0<D) :
    (localBad A 0 D).card=(candidate D (positiveDiff A)).card-2*(A.card-2) := by
  rw [localBad,card_sdiff_of_subset (genuine_subset hN.2.1 hN.1),
    genuine_card hB hN.2.1 hN.1,sub_zero]
  change (candidate D (positiveDiff A)).card-2*(B3DifferencePhase.interior D A).card =
    (candidate D (positiveDiff A)).card-2*(A.card-2)
  rw [interior_card hN hD]

/-- A support-only lower bound on all true within-phase edges: both
    cliques have exactly n−2 vertices and their union lies in C_D. -/
theorem diameter_balanced_cliques {A:Finset ℤ} {D:ℤ}
    (hN:Normalized D A) (hB:IsB2 A) (hD:0<D) :
    let X:=interior D A
    let Y:=reflect D X
    X⊆candidate D (positiveDiff A) ∧ Y⊆candidate D (positiveDiff A) ∧
    Disjoint X Y ∧ X.card=A.card-2 ∧ Y.card=A.card-2 ∧
    (∀ x∈X,∀ y∈X,x<y → y-x∈positiveDiff A) ∧
    (∀ x∈Y,∀ y∈Y,x<y → y-x∈positiveDiff A) := by
  dsimp
  have hsub := genuine_subset hN.2.1 hN.1
  rw [diameter_genuine,sub_zero] at hsub
  refine ⟨fun x hx=>hsub (mem_union_left _ hx),
    fun x hx=>hsub (mem_union_right _ hx),phase_disjoint hN hB,
    interior_card hN hD,?_,?_,?_⟩
  · rw [reflect,card_image_of_injective _ (fun x y h=>by omega)]
    exact interior_card hN hD
  · intro x hx y hy hxy
    exact mem_positiveDiff.mpr ⟨by omega,y,(mem_interior.mp hy).1,
      x,(mem_interior.mp hx).1,rfl⟩
  · intro x hx y hy hxy
    rw [mem_reflect,mem_interior] at hx hy
    exact mem_positiveDiff.mpr ⟨by omega,D-x,hx.1,D-y,hy.1,by omega⟩

#print axioms phase_disjoint
#print axioms edgeMap_mem
#print axioms edgeMap_inj
#print axioms edgeMap_not_diameter
#print axioms diameter_repair_budget
#print axioms interior_card
#print axioms diameter_genuine
#print axioms observable_extras
#print axioms diameter_balanced_cliques


/-- Unordered support-only candidate graph edges, as actual two-element
    subsets. No reconstruction is used in computing this finset. -/
def graphEdges (P C:Finset ℤ) : Finset (Finset ℤ) :=
  (C.powersetCard 2).filter fun S =>
    ((S×ˢS).filter fun q=>q.1<q.2 ∧ q.2-q.1∈P).Nonempty

theorem clique_edges_subset {P C X:Finset ℤ} (hX:X⊆C)
    (hclique:∀ x∈X,∀ y∈X,x<y → y-x∈P) :
    X.powersetCard 2⊆graphEdges P C := by
  intro S hS
  obtain ⟨hSX,h2⟩ := mem_powersetCard.mp hS
  refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨hSX.trans hX,h2⟩,?_⟩
  obtain ⟨x,y,hne,rfl⟩ := card_eq_two.mp h2
  have hx : x∈X := hSX (by simp)
  have hy : y∈X := hSX (by simp)
  by_cases h : x<y
  · exact ⟨(x,y),mem_filter.mpr ⟨mem_product.mpr ⟨by simp,by simp⟩,
        h,hclique x hx y hy h⟩⟩
  · have h' : y<x := by omega
    exact ⟨(y,x),mem_filter.mpr ⟨mem_product.mpr ⟨by simp,by simp⟩,
        h',hclique y hy x hx h'⟩⟩

theorem diameter_edge_lower {A:Finset ℤ} {D:ℤ}
    (hN:Normalized D A) (hB:IsB2 A) (hD:0<D) :
    2*(A.card-2).choose 2≤
      (graphEdges (positiveDiff A) (candidate D (positiveDiff A))).card := by
  let X:=interior D A
  let Y:=reflect D X
  have h := diameter_balanced_cliques hN hB hD
  change X⊆candidate D (positiveDiff A) ∧ Y⊆candidate D (positiveDiff A) ∧
    Disjoint X Y ∧ X.card=A.card-2 ∧ Y.card=A.card-2 ∧
    (∀ x∈X,∀ y∈X,x<y → y-x∈positiveDiff A) ∧
    (∀ x∈Y,∀ y∈Y,x<y → y-x∈positiveDiff A) at h
  obtain ⟨hx,hy,hd,hcx,hcy,hclx,hcly⟩ := h
  have hdx : Disjoint (X.powersetCard 2) (Y.powersetCard 2) := by
    rw [Finset.disjoint_left]
    intro S hS hT
    obtain ⟨hS,h2⟩ := mem_powersetCard.mp hS
    obtain ⟨hT,_⟩ := mem_powersetCard.mp hT
    obtain ⟨x,hx⟩ := card_pos.mp (by omega : 0<S.card)
    exact Finset.disjoint_left.mp hd (hS hx) (hT hx)
  calc
    _ = (X.powersetCard 2∪Y.powersetCard 2).card := by
      rw [card_union_of_disjoint hdx,card_powersetCard,card_powersetCard,hcx,hcy]
      omega
    _ ≤ _ := card_le_card (union_subset (clique_edges_subset hx hclx)
      (clique_edges_subset hy hcly))

def badSupport : Finset ℤ := {1,3,5,6,7,8}

/-- A proposed support passes raw size and defect checks, but not the
    balanced two-clique lower edge test. -/
theorem bad_support_control :
    badSupport.card=6 ∧ splitCount badSupport=9 ∧
    (candidate 8 badSupport).card=4 ∧
    (graphEdges badSupport (candidate 8 badSupport)).card=1 := by decide +kernel

theorem bad_support_no_realization {A:Finset ℤ}
    (hN:Normalized 8 A) (hB:IsB2 A) (hn:A.card=4) :
    positiveDiff A≠badSupport := by
  intro hP
  have h := diameter_edge_lower hN hB (by norm_num)
  rw [hn,hP,bad_support_control.2.2.2] at h
  norm_num at h

#print axioms clique_edges_subset
#print axioms diameter_edge_lower
#print axioms bad_support_control
#print axioms bad_support_no_realization


/-- Equivalence to the actual positive histogram multiplicity law. -/
theorem isB2_histogram_iff {A:Finset ℤ} :
    IsB2 A ↔ ∀ d>0, GreenB3.diffCount A d≤1 := by
  constructor
  · intro h d hd
    rw [GreenB3.diffCount,card_le_one]
    intro p hp q hq
    simp only [mem_filter,mem_product] at hp hq
    have hp' : p∈positivePairs A := by
      simp only [positivePairs,mem_filter,mem_product]
      exact ⟨hp.1,by omega⟩
    have hq' : q∈positivePairs A := by
      simp only [positivePairs,mem_filter,mem_product]
      exact ⟨hq.1,by omega⟩
    exact h hp' hq' (hp.2.trans hq.2.symm)
  · intro h p hp q hq he
    simp only [mem_coe,positivePairs,mem_filter,mem_product] at hp hq
    let d:=p.1-p.2
    have hd : 0<d := by dsimp [d]; omega
    have hc := h d hd
    rw [GreenB3.diffCount,card_le_one] at hc
    exact hc p (mem_filter.mpr ⟨mem_product.mpr hp.1,rfl⟩)
      q (mem_filter.mpr ⟨mem_product.mpr hq.1,he.symm⟩)

theorem isB2_of_card {A:Finset ℤ}
    (h:(positiveDiff A).card=(positivePairs A).card) : IsB2 A := by
  apply injOn_of_card_image_eq
  rwa [←positiveDiff_image]

def sharpA : Finset ℤ := {0,1,3}

/-- Equality in the repair budget already for three marks: exactly one
    cross edge and no extra candidates. The repeated split p=q is counted. -/
theorem sharp_repair_control :
    IsB2 sharpA ∧ defect sharpA=1 ∧ (collisions sharpA).card=6 ∧
      (localBad sharpA 0 3).card=0 ∧ (crossEdges sharpA 3).card=1 := by
  refine ⟨isB2_of_card (by decide +kernel),?_⟩
  decide +kernel

#print axioms isB2_histogram_iff
#print axioms isB2_of_card
#print axioms sharp_repair_control

end B3DifferenceDefect

#print axioms B3DifferenceDefect.owner
#print axioms B3DifferenceDefect.isB2_of_isB3
#print axioms B3DifferenceDefect.pair_perm
#print axioms B3DifferenceDefect.genuine_subset
#print axioms B3DifferenceDefect.genuine_disjoint
#print axioms B3DifferenceDefect.genuine_card
#print axioms B3DifferenceDefect.ledger_card
#print axioms B3DifferenceDefect.splitCount_eq
#print axioms B3DifferenceDefect.ledger_eq_defect
#print axioms B3DifferenceDefect.genuine_collision_iff
#print axioms B3DifferenceDefect.normal_image
#print axioms B3DifferenceDefect.normal_inj
#print axioms B3DifferenceDefect.normal_card
#print axioms B3DifferenceDefect.rotate_mem
#print axioms B3DifferenceDefect.flip_mem
#print axioms B3DifferenceDefect.collision_ne
#print axioms B3DifferenceDefect.orbit_image
#print axioms B3DifferenceDefect.orbit_inj
#print axioms B3DifferenceDefect.collision_count
#print axioms B3DifferenceDefect.defect_zero_iff
