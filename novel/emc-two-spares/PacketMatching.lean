import Overlap

/-! Capacity-one packet matching on the actual two-omission clique.
The local row resources of Overlap are insufficient even in the
star-dominant regime. A finite compatible full-hole matching
shows exactly where the missing capacity lives. -/
open Finset Rainbow FarEMC
namespace PacketMatchingEMC

variable {α : Type*} [DecidableEq α]

def clique (S P : Finset α) (r : ℕ) := (S \ P).powersetCard r
def escapes (S P C : Finset α) (r : ℕ) := clique S P r \ star S C r
def holes (S P C : Finset α) (r : ℕ) := star S C r \ clique S P r
def singleHoles (S P C : Finset α) (r : ℕ) :=
  (holes S P C r).filter fun e => (e ∩ C).card = 1
def rowPackets (S P C : Finset α) (k : ℕ) :=
  C ×ˢ ((S \ C).powersetCard k \ ((S \ P) \ C).powersetCard k)

theorem actual_clique_admissible {S P : Finset α} {k : ℕ}
    (hp : P ⊆ S) (cp : P.card = 2) (hn : S.card = 4*k+13) :
    MatchingBound (clique S P (k+3)) 3 := by
  intro A sub pair
  have hsub : A.biUnion id ⊆ S \ P := by
    intro x hx
    obtain ⟨e,he,hx⟩ := mem_biUnion.mp hx
    exact (mem_powersetCard.mp (sub he)).1 hx
  have hd : (↑A : Set _).PairwiseDisjoint id := fun e he f hf ne => pair e he f hf ne
  have hcard : (A.biUnion id).card = A.card*(k+3) := by
    rw [card_biUnion hd,sum_congr rfl (show ∀ e∈A,(id e).card=k+3 from
      fun e he=>(mem_powersetCard.mp (sub he)).2),sum_const,nsmul_eq_mul,Nat.cast_id]
  have hle := card_le_card hsub
  rw [hcard,card_sdiff_of_subset hp,cp,hn] at hle
  by_contra! h
  have hm:=Nat.mul_le_mul_right (k+3) (show 4≤A.card by omega)
  omega

theorem escapes_eq (S P C : Finset α) (r : ℕ) :
    escapes S P C r = ((S \ P) \ C).powersetCard r := by
  ext e
  constructor
  · intro he
    obtain ⟨hF,hstar⟩:=mem_sdiff.mp he
    obtain ⟨hV,hr⟩:=mem_powersetCard.mp hF
    have hS:e⊆S:=hV.trans sdiff_subset
    have hSC:e∈(S \ C).powersetCard r := by
      by_contra h
      exact hstar (mem_sdiff.mpr ⟨mem_powersetCard.mpr ⟨hS,hr⟩,h⟩)
    exact mem_powersetCard.mpr ⟨fun x hx=>mem_sdiff.mpr
      ⟨hV hx,(mem_sdiff.mp ((mem_powersetCard.mp hSC).1 hx)).2⟩,hr⟩
  · intro he
    obtain ⟨hV,hr⟩:=mem_powersetCard.mp he
    refine mem_sdiff.mpr ⟨mem_powersetCard.mpr ⟨hV.trans sdiff_subset,hr⟩,?_⟩
    intro hs
    exact (mem_sdiff.mp hs).2 (mem_powersetCard.mpr
      ⟨fun x hx=>mem_sdiff.mpr ⟨(hV.trans (sdiff_subset.trans sdiff_subset)) hx,(mem_sdiff.mp (hV hx)).2⟩,hr⟩)

/-- Each singleton-centre hole has one and only one row packet.
There is no multiplicity benefit from relabelling the same hole. -/
theorem packet_image {S P C : Finset α} (hc : C ⊆ S \ P) (k : ℕ) :
    (rowPackets S P C k).image (fun p=>insert p.1 p.2)=singleHoles S P C (k+1) := by
  ext e
  constructor
  · intro he
    obtain ⟨⟨i,T⟩,hp,rfl⟩:=mem_image.mp he
    obtain ⟨hi,hT⟩:=mem_product.mp hp
    obtain ⟨hT,hbad⟩:=mem_sdiff.mp hT
    obtain ⟨ht,hk⟩:=mem_powersetCard.mp hT
    have hoff : i∉T:=fun h=>(mem_sdiff.mp (ht h)).2 hi
    have heS : insert i T⊆S:=insert_subset (sdiff_subset (hc hi)) (ht.trans sdiff_subset)
    have hecard : (insert i T).card=k+1:=by rw [card_insert_of_notMem hoff,hk]
    have hstar : insert i T∈star S C (k+1):=mem_sdiff.mpr
      ⟨mem_powersetCard.mpr ⟨heS,hecard⟩,fun h=>(mem_sdiff.mp ((mem_powersetCard.mp h).1
        (mem_insert_self _ _))).2 hi⟩
    have hF : insert i T∉clique S P (k+1):=by
      intro h
      exact hbad (mem_powersetCard.mpr ⟨fun x hx=>mem_sdiff.mpr
        ⟨(mem_powersetCard.mp h).1 (mem_insert_of_mem hx),(mem_sdiff.mp (ht hx)).2⟩,hk⟩)
    have hI:insert i T∩C={i}:=by
      ext x
      simp only [mem_inter,mem_insert,mem_singleton]
      constructor
      · rintro ⟨rfl|hx,hC⟩
        · rfl
        · exact False.elim ((mem_sdiff.mp (ht hx)).2 hC)
      · rintro rfl
        exact ⟨Or.inl rfl,hi⟩
    exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨hstar,hF⟩,by rw [hI,card_singleton]⟩
  · intro he
    obtain ⟨hh,hI⟩:=mem_filter.mp he
    obtain ⟨hs,hF⟩:=mem_sdiff.mp hh
    obtain ⟨hU,hn⟩:=mem_powersetCard.mp (mem_sdiff.mp hs).1
    obtain ⟨i,hi⟩:=card_eq_one.mp hI
    have hiI:i∈e∩C:=by rw [hi]; simp
    have hiC : i∈C:= (mem_inter.mp hiI).2
    have hie : i∈e:= (mem_inter.mp hiI).1
    let T:=e.erase i
    have hTsub : T⊆S\C:=by
      intro x hx
      obtain ⟨hne,hxe⟩:=mem_erase.mp hx
      refine mem_sdiff.mpr ⟨hU hxe,?_⟩
      intro hxC
      have hm:x∈e∩C:=mem_inter.mpr ⟨hxe,hxC⟩
      rw [hi,mem_singleton] at hm
      exact hne hm
    have hTk : T.card=k:=by
      unfold T
      rw [card_erase_of_mem hie,hn,Nat.add_sub_cancel]
    have hTbad : T∉((S\P)\C).powersetCard k:=by
      intro h
      have hsub : e⊆S\P:=by
        rw [←insert_erase hie]
        exact insert_subset (hc hiC) ((mem_powersetCard.mp h).1.trans sdiff_subset)
      exact hF (mem_powersetCard.mpr ⟨hsub,hn⟩)
    exact mem_image.mpr ⟨(i,T),mem_product.mpr ⟨hiC,
      mem_sdiff.mpr ⟨mem_powersetCard.mpr ⟨hTsub,hTk⟩,hTbad⟩⟩,insert_erase hie⟩

theorem packet_injective (S P C : Finset α) (k : ℕ) :
    Set.InjOn (fun p : α×Finset α=>insert p.1 p.2) (rowPackets S P C k : Set (α×Finset α)) := by
  rintro ⟨i,T⟩ hp ⟨j,U⟩ hq eq
  obtain ⟨hi,hT⟩:=mem_product.mp hp
  obtain ⟨hj,hU⟩:=mem_product.mp hq
  have hTsub: T⊆S\C:=(mem_powersetCard.mp (mem_sdiff.mp hT).1).1
  have hUsub: U⊆S\C:=(mem_powersetCard.mp (mem_sdiff.mp hU).1).1
  have off {x : α} (hx:x∈C) : x∉T ∧ x∉U:=
    ⟨fun h=>(mem_sdiff.mp (hTsub h)).2 hx,fun h=>(mem_sdiff.mp (hUsub h)).2 hx⟩
  change insert i T=insert j U at eq
  have ij:i=j:=(mem_insert.mp (eq ▸ mem_insert_self i T : i∈insert j U)).resolve_right (off hi).2
  subst j
  have ee:=congrArg (fun X:Finset α=>X.erase i) eq
  simp only [erase_insert (off hi).1,erase_insert (off hi).2] at ee
  exact Prod.ext rfl ee

theorem singleHoles_card {S P C : Finset α} (hc : C ⊆ S\P) (k : ℕ) :
    (singleHoles S P C (k+1)).card =
      C.card*((S\C).card.choose k-((S\P)\C).card.choose k) := by
  rw [←packet_image hc,card_image_iff.mpr (packet_injective S P C k),rowPackets,
    card_product,card_sdiff_of_subset,card_powersetCard,card_powersetCard]
  intro e he
  obtain ⟨h,hk⟩:=mem_powersetCard.mp he
  exact mem_powersetCard.mpr ⟨fun x hx=>mem_sdiff.mpr
    ⟨sdiff_subset ((mem_sdiff.mp (h hx)).1),(mem_sdiff.mp (h hx)).2⟩,hk⟩

/-- Exact loss of capacity in the three-centre clique for every r=k+3.
The limiting missing fraction is 2/9; no assumptions about the other
star-centre rows or about a catalogue of actual matchings are used. -/
theorem scalar_shortage (k : ℕ) :
    let E := (4*k+8).choose (k+3)
    let H := 3*((4*k+10).choose (k+2)-(4*k+8).choose (k+2))
    (3*k+7)*(3*k+8)*H + (2*k+5)*(k+1)*E = (3*k+7)*(3*k+8)*E := by
  dsimp only
  let N:=4*k+8
  let E:=N.choose (k+3)
  let B:=N.choose (k+1)
  let A:=N.choose k
  have hp : (N+2).choose (k+2)=N.choose (k+2)+2*B+A := by
    calc
      _=(N+1).choose (k+1)+(N+1).choose (k+2):=Nat.choose_succ_succ' (N+1) (k+1)
      _=_ := by
        have hL : (N+1).choose (k+1)=N.choose k+N.choose (k+1):=Nat.choose_succ_succ' N k
        have hR : (N+1).choose (k+2)=N.choose (k+1)+N.choose (k+2):=Nat.choose_succ_succ' N (k+1)
        rw [hL,hR]
        unfold A B
        omega
  have h1:=Nat.choose_succ_right_eq N (k+2)
  have h2:=Nat.choose_succ_right_eq N (k+1)
  have h3:=Nat.choose_succ_right_eq N k
  rw [show N-(k+2)=3*(k+2) by unfold N; omega] at h1
  rw [show N-(k+1)=3*k+7 by unfold N; omega] at h2
  rw [show N-k=3*k+8 by unfold N; omega] at h3
  have hEB : (k+3)*E=3*(3*k+7)*B := by
    calc
      _=3*(N.choose (k+2)*(k+2)) := by unfold E; rw [mul_comm (k+3),h1]; ring
      _=_ := by rw [h2]; unfold B; ring
  have hBA : (3*k+8)*A=B*(k+1) := by unfold A B; rw [h3]; ring
  change (3*k+7)*(3*k+8)*(3*((N+2).choose (k+2)-N.choose (k+2)))+
    (2*k+5)*(k+1)*E=(3*k+7)*(3*k+8)*E
  have hdiff : (N+2).choose (k+2)-N.choose (k+2)=2*B+A:=by omega
  rw [hdiff]
  calc
    _=(7*k+17)*(3*(3*k+7)*B)+(2*k+5)*(k+1)*E := by
      calc
        _=3*(3*k+7)*(2*(3*k+8)*B+(3*k+8)*A)+(2*k+5)*(k+1)*E:=by ring
        _=_ := by rw [hBA]; ring
    _=_ := by rw [←hEB]; ring

theorem actual_shortage {S P C : Finset α} {k : ℕ}
    (hp : P⊆S) (cp : P.card=2) (hc : C⊆S\P) (cc : C.card=3)
    (hn : S.card=4*k+13) :
    (3*k+7)*(3*k+8)*(singleHoles S P C (k+3)).card+
      (2*k+5)*(k+1)*(escapes S P C (k+3)).card =
      (3*k+7)*(3*k+8)*(escapes S P C (k+3)).card ∧
      (singleHoles S P C (k+3)).card<(escapes S P C (k+3)).card := by
  have hS: (S\C).card=4*k+10:=by rw [card_sdiff_of_subset (hc.trans sdiff_subset),hn,cc]; omega
  have hV:((S\P)\C).card=4*k+8:=by rw [card_sdiff_of_subset hc,card_sdiff_of_subset hp,hn,cp,cc]; omega
  have hH:(singleHoles S P C (k+3)).card=3*((4*k+10).choose (k+2)-(4*k+8).choose (k+2)):=by
    rw [singleHoles_card hc,cc,hS,hV]
  have hE:(escapes S P C (k+3)).card=(4*k+8).choose (k+3):=by
    rw [escapes_eq,card_powersetCard,hV]
  have hh:=scalar_shortage k
  rw [hE,hH]
  dsimp only at hh
  refine ⟨hh,?_⟩
  have hpos : 0<(2*k+5)*(k+1)*(4*k+8).choose (k+3) :=
    Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (Nat.choose_pos (by omega))
  by_contra! h
  have hm := Nat.mul_le_mul_left ((3*k+7)*(3*k+8)) h
  omega

/-- No assignment of distinct singleton-centre holes can pay all
actual escaping edges, even without a disjointness requirement. -/
theorem no_single_packet_matching {S P C : Finset α} {k : ℕ}
    (hp:P⊆S) (cp:P.card=2) (hc:C⊆S\P) (cc:C.card=3) (hn:S.card=4*k+13) :
    ¬∃ f : Finset α→Finset α,
      (∀ e∈escapes S P C (k+3),f e∈singleHoles S P C (k+3)) ∧
      Set.InjOn f (escapes S P C (k+3) : Set (Finset α)) := by
  rintro ⟨f,hf,hi⟩
  exact (Nat.not_le_of_gt (actual_shortage hp cp hc cc hn).2) (card_le_card_of_injOn f hf hi)

/-- The actual comparison is on the star-dominant side for all
r=k+3, not a deficit created by choosing the wrong extremizer. -/
theorem scalar_star_margin (k : ℕ) :
    let B:=(4*k+10).choose (k+3)
    let C:=(4*k+11).choose (k+3)
    let A:=(4*k+13).choose (k+3)
    let D:=(3*k+8)*(3*k+9)*(3*k+10)
    D*A=D*(B+C)+(k+3)*(k+2)*(k+1)*B := by
  dsimp only
  let B:=(4*k+10).choose (k+3)
  let C:=(4*k+11).choose (k+3)
  let M:=(4*k+12).choose (k+3)
  let A:=(4*k+13).choose (k+3)
  let D:=(3*k+8)*(3*k+9)*(3*k+10)
  have h1: B*(4*k+11)=C*(3*k+8) := by
    have h:=Nat.choose_mul_succ_eq (4*k+10) (k+3)
    simpa [B,C,show 4*k+10+1=4*k+11 by omega,
      show 4*k+11-(k+3)=3*k+8 by omega] using h
  have h2: C*(4*k+12)=M*(3*k+9) := by
    have h:=Nat.choose_mul_succ_eq (4*k+11) (k+3)
    simpa [C,M,show 4*k+11+1=4*k+12 by omega,
      show 4*k+12-(k+3)=3*k+9 by omega] using h
  have h3: M*(4*k+13)=A*(3*k+10) := by
    have h:=Nat.choose_mul_succ_eq (4*k+12) (k+3)
    simpa [M,A,show 4*k+12+1=4*k+13 by omega,
      show 4*k+13-(k+3)=3*k+10 by omega] using h
  change D*A=D*(B+C)+(k+3)*(k+2)*(k+1)*B
  have ha : D*A=(4*k+11)*(4*k+12)*(4*k+13)*B := by
    unfold D
    calc
      _=(3*k+8)*(3*k+9)*(A*(3*k+10)):=by ring
      _=(4*k+13)*(3*k+8)*(M*(3*k+9)):=by rw [←h3]; ring
      _=(4*k+13)*(4*k+12)*(C*(3*k+8)):=by rw [←h2]; ring
      _=_:=by rw [←h1]; ring
  have hc : D*C=(4*k+11)*(3*k+9)*(3*k+10)*B := by
    unfold D
    calc
      _=(3*k+9)*(3*k+10)*(C*(3*k+8)):=by ring
      _=_:=by rw [←h1]; ring
  have hDC : D*(B+C)=D*B+D*C:=Nat.mul_add D B C
  rw [ha,hDC,hc]
  unfold D
  ring

theorem star_dominates {S P C : Finset α} {k : ℕ}
    (hp:P⊆S) (cp:P.card=2) (hc:C⊆S\P) (cc:C.card=3) (hn:S.card=4*k+13) :
    (clique S P (k+3)).card < (star S C (k+3)).card := by
  rw [clique,card_powersetCard,card_sdiff_of_subset hp,cp,hn,
    FarEMC.size (hc.trans sdiff_subset),cc,hn]
  have hm:=scalar_star_margin k
  dsimp only at hm
  have hB : 0<(4*k+10).choose (k+3):=Nat.choose_pos (by omega)
  have hpos : 0<(k+3)*(k+2)*(k+1)*(4*k+10).choose (k+3):=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)) hB
  have h11 : 4*k+13-2=4*k+11:=by omega
  have h10 : 4*k+13-3=4*k+10:=by omega
  rw [h11,h10]
  by_contra! h
  have hle : (4*k+13).choose (k+3)≤(4*k+10).choose (k+3)+(4*k+11).choose (k+3):=by omega
  have hh:=Nat.mul_le_mul_left ((3*k+8)*(3*k+9)*(3*k+10)) hle
  omega

section Small
abbrev U13 : Finset (Fin 13) := univ
def P13 : Finset (Fin 13) := {11,12}
def C13 : Finset (Fin 13) := {0,1,2}
def E13 := escapes U13 P13 C13 3
def H13 := holes U13 P13 C13 3
def Hsingle13 := singleHoles U13 P13 C13 3
def Hmulti13 := H13 \ Hsingle13

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- All local singleton choices exist, but their total capacity is 51
for 56 escapes. This is a real admissible rank-three clique. -/
theorem small_control :
    MatchingBound (clique U13 P13 3) 3 ∧
    (clique U13 P13 3).card=165 ∧ (star U13 C13 3).card=166 ∧
    E13.card=56 ∧ Hsingle13.card=51 ∧ Hmulti13.card=6 ∧ H13.card=57 ∧
    (∀ e∈E13,∃ h∈Hsingle13,Disjoint e h) := by
  have hcounts : (clique U13 P13 3).card=165 ∧ (star U13 C13 3).card=166 ∧
      E13.card=56 ∧ Hsingle13.card=51 ∧ Hmulti13.card=6 ∧ H13.card=57 := by decide +kernel
  refine ⟨actual_clique_admissible (k:=0) (by decide) (by decide) (by decide),
    hcounts.1,hcounts.2.1,hcounts.2.2.1,hcounts.2.2.2.1,hcounts.2.2.2.2.1,hcounts.2.2.2.2.2,?_⟩
  intro e he
  refine ⟨{0,11,12},by decide +kernel,?_⟩
  rw [E13,escapes_eq] at he
  exact disjoint_left.mpr (fun x hx hh=>
    (by decide +kernel : ∀ x : Fin 13,x∈({0,11,12}:Finset (Fin 13))→x∉(U13\P13)\C13)
      x hh ((mem_powersetCard.mp he).1 hx))

/-- A one-shot matching of escapes to actual absent star edges, with
disjointness of each escape/blocker pair and no blocker reused. -/
def assignment13 : Finset (Finset (Fin 13) × Finset (Fin 13)) :=
  {({3,4,10}, {2,8,12}),
   ({3,4,5}, {2,10,12}),
   ({3,4,6}, {1,9,12}),
   ({3,4,7}, {2,5,12}),
   ({3,4,8}, {2,5,11}),
   ({3,4,9}, {2,6,11}),
   ({3,5,10}, {2,4,11}),
   ({3,5,6}, {2,8,11}),
   ({3,5,7}, {2,9,12}),
   ({3,5,8}, {2,10,11}),
   ({3,5,9}, {2,11,12}),
   ({3,6,10}, {2,7,11}),
   ({3,6,7}, {2,4,12}),
   ({3,6,8}, {2,7,12}),
   ({3,6,9}, {1,4,11}),
   ({3,7,10}, {1,5,12}),
   ({3,7,8}, {2,9,11}),
   ({3,7,9}, {1,11,12}),
   ({3,8,10}, {1,7,11}),
   ({3,8,9}, {1,6,12}),
   ({3,9,10}, {0,6,12}),
   ({4,5,10}, {2,3,11}),
   ({4,5,6}, {0,7,11}),
   ({4,5,7}, {1,9,11}),
   ({4,5,8}, {2,6,12}),
   ({4,5,9}, {0,7,12}),
   ({4,6,10}, {1,8,12}),
   ({4,6,7}, {1,8,11}),
   ({4,6,8}, {1,10,12}),
   ({4,6,9}, {2,3,12}),
   ({4,7,10}, {0,8,11}),
   ({4,7,8}, {1,10,11}),
   ({4,7,9}, {1,6,11}),
   ({4,8,10}, {0,11,12}),
   ({4,8,9}, {1,3,12}),
   ({4,9,10}, {1,5,11}),
   ({5,6,10}, {1,3,11}),
   ({5,6,7}, {0,10,11}),
   ({5,6,8}, {1,7,12}),
   ({5,6,9}, {1,4,12}),
   ({5,7,10}, {1,2,12}),
   ({5,7,8}, {1,2,11}),
   ({5,7,9}, {0,8,12}),
   ({5,8,10}, {0,9,12}),
   ({5,8,9}, {0,10,12}),
   ({5,9,10}, {0,6,11}),
   ({6,7,10}, {0,5,11}),
   ({6,7,8}, {0,9,11}),
   ({6,7,9}, {0,5,12}),
   ({6,8,10}, {0,4,11}),
   ({6,8,9}, {0,4,12}),
   ({6,9,10}, {0,3,12}),
   ({7,8,10}, {0,2,12}),
   ({7,8,9}, {0,3,11}),
   ({7,9,10}, {0,2,11}),
   ({8,9,10}, {0,1,12})}
theorem assignment13_verified :
    assignment13.card=56 ∧ assignment13.image Prod.fst=E13 ∧
    assignment13.image Prod.snd⊆H13 ∧ (assignment13.image Prod.snd).card=56 ∧
    ((assignment13.image Prod.snd)\Hsingle13).card=5 ∧
    (∀ p∈assignment13,Disjoint p.1 p.2) := by decide +kernel

/-- Any compatible injection paying all escapes uses at least five
multi-centre holes, and the displayed matching attains that number. -/
theorem five_multi_necessary (f : Finset (Fin 13)→Finset (Fin 13))
    (_hf : ∀ e∈E13,f e∈H13) (hi : Set.InjOn f (E13 : Set (Finset (Fin 13)))) :
    5≤((E13.image f)\Hsingle13).card := by
  have hcard : (E13.image f).card=56 := by
    rw [card_image_iff.mpr hi,small_control.2.2.2.1]
  have hle : ((E13.image f)∩Hsingle13).card≤51 := by
    exact (card_le_card inter_subset_right).trans (by rw [small_control.2.2.2.2.1])
  have hs:=card_sdiff_add_card_inter (E13.image f) Hsingle13
  omega

/-- The same capacity obstruction at the existing rank-eight target. -/
theorem rank_eight_control :
    (31:ℕ).choose 8=7888725 ∧ (33:ℕ).choose 8-(30:ℕ).choose 8=8031231 ∧
    (28:ℕ).choose 8=3108105 ∧
    3*((30:ℕ).choose 7-(28:ℕ).choose 7)=2555280 ∧
    (28:ℕ).choose 8-3*((30:ℕ).choose 7-(28:ℕ).choose 7)=552825 := by decide +kernel
end Small

#print axioms actual_clique_admissible
#print axioms escapes_eq
#print axioms packet_image
#print axioms packet_injective
#print axioms singleHoles_card
#print axioms scalar_shortage
#print axioms actual_shortage
#print axioms no_single_packet_matching
#print axioms scalar_star_margin
#print axioms star_dominates
#print axioms small_control
#print axioms assignment13_verified
#print axioms five_multi_necessary
#print axioms rank_eight_control
end PacketMatchingEMC
