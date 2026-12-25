import DifferencePhase
import Mathlib.Tactic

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
  exact Prod.mk.inj_iff.mp (hB h1 h2 he)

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
  simp only [flip,collisions,mem_filter,mem_product,ne_eq,
    GreenB3.multiset_triple_eq_iff_perm]
  constructor
  · rintro ⟨⟨⟨⟨hy,hx⟩,⟨hv,hu⟩⟩,⟨ha,hb⟩⟩,hs,hn⟩
    exact ⟨⟨⟨⟨hx,hy⟩,⟨hu,hv⟩⟩,⟨hb,ha⟩⟩,by omega,by omega⟩
  · rintro ⟨⟨⟨⟨hx,hy⟩,⟨hu,hv⟩⟩,⟨hb,ha⟩⟩,hs,hn⟩
    exact ⟨⟨⟨⟨hy,hx⟩,⟨hv,hu⟩⟩,⟨ha,hb⟩⟩,by omega,by omega⟩

theorem collision_ne {A:Finset ℤ} (hB:IsB2 A) {t:PairTriple}
    (ht:t∈collisions A) :
    t.1.1.1≠t.1.1.2 ∧ t.1.2.1≠t.1.2.2 ∧ t.2.1≠t.2.2 := by
  rcases t with ⟨⟨⟨x,y⟩,⟨u,v⟩⟩,⟨b,a⟩⟩
  simp only [collisions,mem_filter,mem_product] at ht
  obtain ⟨⟨⟨⟨hx,hy⟩,⟨hu,hv⟩⟩,⟨hb,ha⟩⟩,hs,hn⟩ := ht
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
      · exact ⟨⟨(( (x,y),(u,v)),(b,a)),(0,false)⟩,
          by simp [memN _ ht hx hu (by omega)],by simp [orbitMap,turn]⟩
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
      simp [collisions,ha,hb,hc,hd,he,hf,hsum,h]
    have hcard := collision_count hB
    rw [hz,mul_zero] at hcard
    simpa [card_eq_zero.mp hcard] using hc'
  · intro h
    unfold defect splitCount
    rw [positiveDiff_ordered_triples h]
    omega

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
