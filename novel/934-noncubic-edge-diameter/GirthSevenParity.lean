/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GirthSevenContacts
import Mathlib.Data.Fin.VecNotation

namespace Erdos934Subcubic
open Finset SimpleGraph
set_option maxHeartbeats 5000000
set_option linter.unusedSectionVars false
variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- A simple chain of length three is geodesic in girth seven. -/
theorem path3_dist (hg : GirthSeven G) {a b c d : V}
    (hab : G.Adj a b) (hbc : G.Adj b c) (hcd : G.Adj c d)
    (hac : a≠c) (had : a≠d) (hbd : b≠d) :
    G.dist a d=3 := by
  let w : G.Walk a d := Walk.cons hab (Walk.cons hbc (Walk.cons hcd Walk.nil))
  have hw : w.IsPath := by
    simp [w,Walk.isPath_def,hab.ne,hbc.ne,hcd.ne,hac,had,hbd]
  have hd := G.dist_le w
  change G.dist a d≤3 at hd
  have hreach : G.Reachable a d := ⟨w⟩
  obtain ⟨p,hp⟩ := hreach.exists_walk_length_eq_dist
  have hp' : p.IsPath := p.isPath_of_length_eq_dist hp
  have he := congrArg Walk.length (short_paths_unique_g7 G hg hw hp' (by change 3+p.length≤6; omega))
  change 3=p.length at he
  omega

/-- A simple chain of length four cannot have a shortcut of
length at most two in girth seven. -/
theorem path4_ge_three (hg : GirthSeven G) {a b c d e : V}
    (hab : G.Adj a b) (hbc : G.Adj b c) (hcd : G.Adj c d) (hde : G.Adj d e)
    (hac : a≠c) (had : a≠d) (hae : a≠e)
    (hbd : b≠d) (hbe : b≠e) (hce : c≠e) :
    3≤G.dist a e := by
  let w : G.Walk a e := Walk.cons hab (Walk.cons hbc (Walk.cons hcd (Walk.cons hde Walk.nil)))
  have hw : w.IsPath := by
    simp [w,Walk.isPath_def,hab.ne,hbc.ne,hcd.ne,hde.ne,hac,had,hae,hbd,hbe,hce]
  by_contra! hn
  have hreach : G.Reachable a e := ⟨w⟩
  obtain ⟨p,hp⟩ := hreach.exists_walk_length_eq_dist
  have hp' : p.IsPath := p.isPath_of_length_eq_dist hp
  have he := congrArg Walk.length (short_paths_unique_g7 G hg hw hp' (by change 4+p.length≤6; omega))
  change 4=p.length at he
  omega

theorem mem_opp_contact {u v x y : V} {b c : Bool} :
    ((u,v),(x,(y,(b,c))))∈OppContacts G ↔
      G.Adj u v ∧ x∈edgeLayer G u v 3 ∧ y∈edgeLayer G u v 3 ∧ G.Adj x y ∧
      G.dist (sideVertex u v b) x=3 ∧ G.dist (sideVertex u v c) y=3 ∧ b≠c := by
  simp only [OppContacts,Contacts,mem_filter,mem_taggedUnion,mem_orderedRoots,
    mem_inter,G.mem_neighborFinset,product_eq_sprod,mem_product,SideSet,mem_univ,true_and]
  tauto

/-- Recover the simple eight-cycle from its marked root edge,
opposite directed edge, and two chosen root-side paths. This is
an actual graph correspondence, not a symmetry assumption. -/
theorem opposite_contact_cycle (hf : ¬HasFarEdges G 4) (hg : GirthSeven G)
    {u v x y : V} (huv : G.Adj u v) (hx : x∈edgeLayer G u v 3) (hy : y∈edgeLayer G u v 3)
    (hxy : G.Adj x y) (hux : G.dist u x=3) (hvy : G.dist v y=3) :
    ∃ w, Cycle8Word G w ∧ w 0=u ∧ w 1=v ∧ w 5=x ∧ w 4=y := by
  obtain ⟨a,b,hua,hab,hbx⟩ := route_three_exists G hux
  obtain ⟨c,d,hvc,hcd,hdy⟩ := route_three_exists G hvy
  obtain ⟨ha,hb⟩ := route_three_layers G hx (flag:=true) hua hab hbx
  obtain ⟨hc,hd⟩ := route_three_layers G hy (flag:=false) hvc hcd hdy
  have hu : u∈edgeLayer G u v 0 := (edgeLayer_mem G).mpr ⟨adj_active G huv.symm,by simp [edgeDepth]⟩
  have hv : v∈edgeLayer G u v 0 := (edgeLayer_mem G).mpr ⟨adj_active G huv,by simp [edgeDepth]⟩
  have hac : a≠c := by
    intro he
    subst c
    exact layer_one_not_both G (fun w hw=>by have h:=hg w hw; omega) huv hua hvc
  have hub : G.dist u b=2 := by
    have h1 := hab.diff_dist_adj (u:=u)
    have h2 := hbx.diff_dist_adj (u:=u)
    rw [G.dist_eq_one_iff_adj.mpr hua] at h1
    omega
  have hvd : G.dist v d=2 := by
    have h1 := hcd.diff_dist_adj (u:=v)
    have h2 := hdy.diff_dist_adj (u:=v)
    rw [G.dist_eq_one_iff_adj.mpr hvc] at h1
    omega
  have hbd : b≠d := by
    intro he
    subst d
    exact edge_two_not_both G hf hg huv hb hub hvd
  let w : Fin 8→V := ![u,v,c,d,y,x,b,a]
  have hi : Function.Injective w := by
    intro i j he
    fin_cases i <;> fin_cases j <;> simp [w] at he ⊢
    · exact (huv.ne he).elim
    · exact (edgeLayer_ne G (by decide : (0:ℕ)≠1) hu hc he).elim
    · exact (edgeLayer_ne G (by decide : (0:ℕ)≠2) hu hd he).elim
    · exact (edgeLayer_ne G (by decide : (0:ℕ)≠3) hu hy he).elim
    · exact (edgeLayer_ne G (by decide : (0:ℕ)≠3) hu hx he).elim
    · exact (edgeLayer_ne G (by decide : (0:ℕ)≠2) hu hb he).elim
    · exact (edgeLayer_ne G (by decide : (0:ℕ)≠1) hu ha he).elim
    · exact (huv.ne.symm he).elim
    · exact (edgeLayer_ne G (by decide : (0:ℕ)≠1) hv hc he).elim
    · exact (edgeLayer_ne G (by decide : (0:ℕ)≠2) hv hd he).elim
    · exact (edgeLayer_ne G (by decide : (0:ℕ)≠3) hv hy he).elim
    · exact (edgeLayer_ne G (by decide : (0:ℕ)≠3) hv hx he).elim
    · exact (edgeLayer_ne G (by decide : (0:ℕ)≠2) hv hb he).elim
    · exact (edgeLayer_ne G (by decide : (0:ℕ)≠1) hv ha he).elim
    · exact (edgeLayer_ne G (by decide : (1:ℕ)≠0) hc hu he).elim
    · exact (edgeLayer_ne G (by decide : (1:ℕ)≠0) hc hv he).elim
    · exact (edgeLayer_ne G (by decide : (1:ℕ)≠2) hc hd he).elim
    · exact (edgeLayer_ne G (by decide : (1:ℕ)≠3) hc hy he).elim
    · exact (edgeLayer_ne G (by decide : (1:ℕ)≠3) hc hx he).elim
    · exact (edgeLayer_ne G (by decide : (1:ℕ)≠2) hc hb he).elim
    · exact (hac.symm he).elim
    · exact (edgeLayer_ne G (by decide : (2:ℕ)≠0) hd hu he).elim
    · exact (edgeLayer_ne G (by decide : (2:ℕ)≠0) hd hv he).elim
    · exact (edgeLayer_ne G (by decide : (2:ℕ)≠1) hd hc he).elim
    · exact (edgeLayer_ne G (by decide : (2:ℕ)≠3) hd hy he).elim
    · exact (edgeLayer_ne G (by decide : (2:ℕ)≠3) hd hx he).elim
    · exact (hbd.symm he).elim
    · exact (edgeLayer_ne G (by decide : (2:ℕ)≠1) hd ha he).elim
    · exact (edgeLayer_ne G (by decide : (3:ℕ)≠0) hy hu he).elim
    · exact (edgeLayer_ne G (by decide : (3:ℕ)≠0) hy hv he).elim
    · exact (edgeLayer_ne G (by decide : (3:ℕ)≠1) hy hc he).elim
    · exact (edgeLayer_ne G (by decide : (3:ℕ)≠2) hy hd he).elim
    · exact (hxy.ne.symm he).elim
    · exact (edgeLayer_ne G (by decide : (3:ℕ)≠2) hy hb he).elim
    · exact (edgeLayer_ne G (by decide : (3:ℕ)≠1) hy ha he).elim
    · exact (edgeLayer_ne G (by decide : (3:ℕ)≠0) hx hu he).elim
    · exact (edgeLayer_ne G (by decide : (3:ℕ)≠0) hx hv he).elim
    · exact (edgeLayer_ne G (by decide : (3:ℕ)≠1) hx hc he).elim
    · exact (edgeLayer_ne G (by decide : (3:ℕ)≠2) hx hd he).elim
    · exact (hxy.ne he).elim
    · exact (edgeLayer_ne G (by decide : (3:ℕ)≠2) hx hb he).elim
    · exact (edgeLayer_ne G (by decide : (3:ℕ)≠1) hx ha he).elim
    · exact (edgeLayer_ne G (by decide : (2:ℕ)≠0) hb hu he).elim
    · exact (edgeLayer_ne G (by decide : (2:ℕ)≠0) hb hv he).elim
    · exact (edgeLayer_ne G (by decide : (2:ℕ)≠1) hb hc he).elim
    · exact (hbd he).elim
    · exact (edgeLayer_ne G (by decide : (2:ℕ)≠3) hb hy he).elim
    · exact (edgeLayer_ne G (by decide : (2:ℕ)≠3) hb hx he).elim
    · exact (edgeLayer_ne G (by decide : (2:ℕ)≠1) hb ha he).elim
    · exact (edgeLayer_ne G (by decide : (1:ℕ)≠0) ha hu he).elim
    · exact (edgeLayer_ne G (by decide : (1:ℕ)≠0) ha hv he).elim
    · exact (hac he).elim
    · exact (edgeLayer_ne G (by decide : (1:ℕ)≠2) ha hd he).elim
    · exact (edgeLayer_ne G (by decide : (1:ℕ)≠3) ha hy he).elim
    · exact (edgeLayer_ne G (by decide : (1:ℕ)≠3) ha hx he).elim
    · exact (edgeLayer_ne G (by decide : (1:ℕ)≠2) ha hb he).elim
  refine ⟨w,⟨hi,?_⟩,rfl,rfl,rfl,rfl⟩
  intro i
  fin_cases i <;> simp [w] 
  · exact huv
  · exact hvc
  · exact hcd
  · exact hdy
  · exact hxy.symm
  · exact hbx.symm
  · exact hab.symm
  · exact hua.symm

/-- An eight-cycle has exactly the two contact orientations over
its fixed directed root edge and choice of directed opposite edge. -/
theorem cycle8_contact (hg : GirthSeven G) {w : Fin 8→V}
    (hw : Cycle8Word G w) :
    ((w 0,w 1),(w 5,(w 4,(true,false))))∈OppContacts G ∧
    ((w 0,w 1),(w 4,(w 5,(false,true))))∈OppContacts G := by
  have hn : ∀ {i j : Fin 8},i≠j→w i≠w j := fun h he=>h (hw.1 he)
  have hux : G.dist (w 0) (w 5)=3 := path3_dist G hg
    (hw.2 7).symm (hw.2 6).symm (hw.2 5).symm (hn (by decide)) (hn (by decide)) (hn (by decide))
  have hvy : G.dist (w 1) (w 4)=3 := path3_dist G hg
    (hw.2 1) (hw.2 2) (hw.2 3) (hn (by decide)) (hn (by decide)) (hn (by decide))
  have huy : 3≤G.dist (w 0) (w 4) := path4_ge_three G hg
    (hw.2 0) (hw.2 1) (hw.2 2) (hw.2 3)
    (hn (by decide)) (hn (by decide)) (hn (by decide)) (hn (by decide)) (hn (by decide)) (hn (by decide))
  have hvx : 3≤G.dist (w 1) (w 5) := path4_ge_three G hg
    (hw.2 1) (hw.2 2) (hw.2 3) (hw.2 4)
    (hn (by decide)) (hn (by decide)) (hn (by decide)) (hn (by decide)) (hn (by decide)) (hn (by decide))
  have hx : w 5∈edgeLayer G (w 0) (w 1) 3 :=
    (edgeLayer_mem G).mpr ⟨adj_active G (hw.2 4),by unfold edgeDepth; omega⟩
  have hy : w 4∈edgeLayer G (w 0) (w 1) 3 :=
    (edgeLayer_mem G).mpr ⟨adj_active G (hw.2 3),by unfold edgeDepth; omega⟩
  exact ⟨(mem_opp_contact G).mpr ⟨hw.2 0,hx,hy,(hw.2 4).symm,hux,hvy,by decide⟩,
    (mem_opp_contact G).mpr ⟨hw.2 0,hy,hx,hw.2 4,hvy,hux,by decide⟩⟩

theorem cycle8_contact_unique (hg : GirthSeven G) {w z : Fin 8→V}
    (hw : Cycle8Word G w) (hz : Cycle8Word G z)
    (h0 : w 0=z 0) (h1 : w 1=z 1) (h4 : w 4=z 4) (h5 : w 5=z 5) : w=z := by
  have h := (mem_opp_contact G).mp (cycle8_contact G hg hw).1
  have hz7 : G.Adj (w 0) (z 7) := by rw [h0]; exact (hz.2 7).symm
  have hz5 : G.Adj (z 6) (w 5) := by rw [h5]; exact (hz.2 5).symm
  have hz2 : G.Adj (w 1) (z 2) := by rw [h1]; exact hz.2 1
  have hz4 : G.Adj (z 3) (w 4) := by rw [h4]; exact hz.2 3
  obtain ⟨h7,h6⟩ := route_three_unique G hg h.2.2.2.2.1 (hw.2 7).symm
    (hw.2 6).symm (hw.2 5).symm hz7 (hz.2 6).symm hz5
  obtain ⟨h2,h3⟩ := route_three_unique G hg h.2.2.2.2.2.1 (hw.2 1)
    (hw.2 2) (hw.2 3) hz2 (hz.2 2) hz4
  funext i
  fin_cases i <;> assumption

theorem opp_contacts_card (hf : ¬HasFarEdges G 4) (hg : GirthSeven G) :
    (OppContacts G).card=2*(cycle8Words G).card := by
  classical
  let S := (cycle8Words G).product (univ : Finset Bool)
  let f := fun p : (Fin 8→V)×Bool=>
    if p.2 then ((p.1 0,p.1 1),(p.1 5,(p.1 4,(true,false)))) else
      ((p.1 0,p.1 1),(p.1 4,(p.1 5,(false,true))))
  have him : S.image f=OppContacts G := by
    ext e
    constructor
    · intro he
      obtain ⟨⟨w,b⟩,hp,rfl⟩ := mem_image.mp he
      have hw := (mem_filter.mp (mem_product.mp hp).1).2
      cases b
      · exact (cycle8_contact G hg hw).2
      · exact (cycle8_contact G hg hw).1
    · rintro he
      rcases e with ⟨⟨u,v⟩,x,y,b,c⟩
      obtain ⟨huv,hx,hy,hxy,hbx,hcy,hbc⟩ := (mem_opp_contact G).mp he
      cases b <;> cases c <;> try contradiction
      · obtain ⟨w,hw,h0,h1,h5,h4⟩ := opposite_contact_cycle G hf hg huv hy hx hxy.symm hcy hbx
        exact mem_image.mpr ⟨(w,false),mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _,hw⟩,mem_univ _⟩,
          by simp [f,h0,h1,h5,h4]⟩
      · obtain ⟨w,hw,h0,h1,h5,h4⟩ := opposite_contact_cycle G hf hg huv hx hy hxy hbx hcy
        exact mem_image.mpr ⟨(w,true),mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _,hw⟩,mem_univ _⟩,
          by simp [f,h0,h1,h5,h4]⟩
  have hinj : Set.InjOn f (S:Set ((Fin 8→V)×Bool)) := by
    rintro ⟨w,b⟩ hw ⟨z,c⟩ hz he
    have hw' := (mem_filter.mp (mem_product.mp hw).1).2
    have hz' := (mem_filter.mp (mem_product.mp hz).1).2
    cases b <;> cases c <;> simp [f] at he ⊢
    · exact cycle8_contact_unique G hg hw' hz' he.1.1 he.1.2 he.2.1 he.2.2
    · exact cycle8_contact_unique G hg hw' hz' he.1.1 he.1.2 he.2.2 he.2.1
  rw [←him,card_image_iff.mpr hinj]
  change ((cycle8Words G).product (univ : Finset Bool)).card=2*(cycle8Words G).card
  rw [product_eq_sprod,card_product,card_univ,Fintype.card_bool,mul_comm]

theorem mem_extra_event {u v x y : V} :
    ((u,v),(x,y))∈ExtraEvents G ↔
      G.Adj u v ∧ x∈RootDoubles G (u,v) ∧ y∈edgeLayer G u v 3 ∧ G.Adj x y := by
  simp only [ExtraEvents,mem_taggedUnion,mem_orderedRoots,mem_inter,G.mem_neighborFinset]
  tauto

/-- A double-to-single inner contact is exactly a (3,4,4) theta
with the root at one long-arm edge. -/
theorem theta_contact (_hc : CubicOnSupport G) (hf : ¬HasFarEdges G 4)
    (hg : GirthSeven G) (_hm : G.edgeFinset.card=51) {w : ThetaTuple V}
    (hw : ThetaWord G w) :
    ((w.1 0,w.2.1 1),(w.1 3,w.2.2 3))∈ExtraEvents G ∧
    ((w.2.1 1,w.1 0),(w.1 3,w.2.2 3))∈ExtraEvents G := by
  obtain ⟨hp,hq,hr,h0q,h0r,hlq,hlr,hpq,hpr,hqr⟩ := hw
  have hpne : ∀ {i j : Fin 4},i≠j→w.1 i≠w.1 j := fun h he=>h (hp.1 he)
  have hqne : ∀ {i j : Fin 5},i≠j→w.2.1 i≠w.2.1 j := fun h he=>h (hq.1 he)
  have hrne : ∀ {i j : Fin 5},i≠j→w.2.2 i≠w.2.2 j := fun h he=>h (hr.1 he)
  have hrt : G.Adj (w.1 0) (w.2.1 1) := by rw [h0q]; exact hq.2.1
  have hrx := path3_dist G hg hp.2.1 hp.2.2.1 hp.2.2.2
    (hpne (by decide)) (hpne (by decide)) (hpne (by decide))
  have htx : G.dist (w.2.1 1) (w.1 3)=3 := by
    rw [hlq]
    exact path3_dist G hg hq.2.2.1 hq.2.2.2.1 hq.2.2.2.2
      (hqne (by decide)) (hqne (by decide)) (hqne (by decide))
  have hry : G.dist (w.1 0) (w.2.2 3)=3 := by
    rw [h0r]
    exact path3_dist G hg hr.2.1 hr.2.2.1 hr.2.2.2.1
      (hrne (by decide)) (hrne (by decide)) (hrne (by decide))
  have hty : 3≤G.dist (w.2.1 1) (w.2.2 3) := by
    have htr : G.Adj (w.2.1 1) (w.2.2 0) := by rw [←h0r]; exact hrt.symm
    exact path4_ge_three G hg htr hr.2.1 hr.2.2.1 hr.2.2.2.1
      (hqr 1 1 (by decide) (by decide)) (hqr 1 2 (by decide) (by decide))
      (hqr 1 3 (by decide) (by decide)) (hrne (by decide)) (hrne (by decide)) (hrne (by decide))
  have hxy : G.Adj (w.1 3) (w.2.2 3) := by rw [hlr]; exact hr.2.2.2.2.symm
  have hx : w.1 3∈edgeLayer G (w.1 0) (w.2.1 1) 3 :=
    (edgeLayer_mem G).mpr ⟨adj_active G hxy.symm,by unfold edgeDepth; omega⟩
  have hy : w.2.2 3∈edgeLayer G (w.1 0) (w.2.1 1) 3 :=
    (edgeLayer_mem G).mpr ⟨adj_active G hxy,by unfold edgeDepth; omega⟩
  have hdx := (double_iff_sides G hf hg hrt hx).mpr ⟨hrx,htx⟩
  have hswap : ∀ k,edgeLayer G (w.2.1 1) (w.1 0) k=edgeLayer G (w.1 0) (w.2.1 1) k :=
    fun k=>edgeLayer_swap G _ _ k
  have hx' : w.1 3∈edgeLayer G (w.2.1 1) (w.1 0) 3 := by rwa [hswap]
  have hy' : w.2.2 3∈edgeLayer G (w.2.1 1) (w.1 0) 3 := by rwa [hswap]
  exact ⟨(mem_extra_event G).mpr ⟨hrt,hdx,hy,hxy⟩,
    (mem_extra_event G).mpr ⟨hrt.symm,(double_iff_sides G hf hg hrt.symm hx').mpr ⟨htx,hrx⟩,hy',hxy⟩⟩

/-- Every actual extra event chooses its singleton side uniquely.
The other two paths form its two longer arms, and no vertex
coincidences are possible. -/
theorem extra_event_theta (_hc : CubicOnSupport G) (hf : ¬HasFarEdges G 4)
    (hg : GirthSeven G) (_hm : G.edgeFinset.card=51)
    {r t x y : V} (hrt : G.Adj r t) (hx : x∈RootDoubles G (r,t))
    (hy : y∈edgeLayer G r t 3) (hxy : G.Adj x y) (hry : G.dist r y=3) :
    ∃ w,ThetaWord G w ∧ w.1 0=r ∧ w.2.1 1=t ∧ w.1 3=x ∧ w.2.2 3=y := by
  have hx3 := (mem_filter.mp hx).1
  have ⟨hrx,htx⟩ := (double_iff_sides G hf hg hrt hx3).mp hx
  obtain ⟨a,b,hra,hab,hbx⟩ := route_three_exists G hrx
  obtain ⟨c,d,htc,hcd,hdx⟩ := route_three_exists G htx
  obtain ⟨e,f,hre,hef,hfy⟩ := route_three_exists G hry
  obtain ⟨ha,hb⟩ := route_three_layers G hx3 (flag:=true) hra hab hbx
  obtain ⟨hc',hd⟩ := route_three_layers G hx3 (flag:=false) htc hcd hdx
  obtain ⟨he,hf'⟩ := route_three_layers G hy (flag:=true) hre hef hfy
  have hr : r∈edgeLayer G r t 0 := (edgeLayer_mem G).mpr ⟨adj_active G hrt.symm,by simp [edgeDepth]⟩
  have ht : t∈edgeLayer G r t 0 := (edgeLayer_mem G).mpr ⟨adj_active G hrt,by simp [edgeDepth]⟩
  have hg6 : GirthSix G := fun w hw=>by have h:=hg w hw; omega
  have hac : a≠c := by
    intro h; subst c
    exact layer_one_not_both G hg6 hrt hra htc
  have hce : c≠e := by
    intro h; subst e
    exact layer_one_not_both G hg6 hrt hre htc
  have hrb : G.dist r b=2 := by
    have h1 := hab.diff_dist_adj (u:=r)
    have h2 := hbx.diff_dist_adj (u:=r)
    rw [G.dist_eq_one_iff_adj.mpr hra] at h1
    omega
  have htd : G.dist t d=2 := by
    have h1 := hcd.diff_dist_adj (u:=t)
    have h2 := hdx.diff_dist_adj (u:=t)
    rw [G.dist_eq_one_iff_adj.mpr htc] at h1
    omega
  have hrf : G.dist r f=2 := by
    have h1 := hef.diff_dist_adj (u:=r)
    have h2 := hfy.diff_dist_adj (u:=r)
    rw [G.dist_eq_one_iff_adj.mpr hre] at h1
    omega
  have hbd : b≠d := by
    intro h; subst d
    exact edge_two_not_both G hf hg hrt hb hrb htd
  have hdf : d≠f := by
    intro h; subst f
    exact edge_two_not_both G hf hg hrt hd hrf htd
  have hbf : b≠f := by
    intro h; subst f
    let P := Walk.cons hbx.symm (Walk.cons hfy Walk.nil)
    let Q := Walk.cons hxy Walk.nil
    have hp : P.IsPath := by simp [P,Walk.isPath_def,hbx.ne.symm,hfy.ne,hxy.ne]
    have hq : Q.IsPath := by simp [Q,Walk.isPath_def,hxy.ne]
    have hh := congrArg Walk.length (short_paths_unique_g7 G hg hp hq (by simp [P,Q]))
    simp [P,Q] at hh
  have hae : a≠e := by
    intro h; subst e
    let P := Walk.cons hab (Walk.cons hbx Walk.nil)
    let Q := Walk.cons hef (Walk.cons hfy (Walk.cons hxy.symm Walk.nil))
    have hn : a≠x := edgeLayer_ne G (by decide : (1:ℕ)≠3) ha hx3
    have hn' : a≠y := edgeLayer_ne G (by decide : (1:ℕ)≠3) ha hy
    have hfx : f≠x := edgeLayer_ne G (by decide : (2:ℕ)≠3) hf' hx3
    have hp : P.IsPath := by simp [P,Walk.isPath_def,hab.ne,hbx.ne,hn]
    have hq : Q.IsPath := by simp [Q,Walk.isPath_def,hef.ne,hfy.ne,hxy.ne.symm,hn,hn',hfx]
    have hh := congrArg Walk.length (short_paths_unique_g7 G hg hp hq (by simp [P,Q]))
    simp [P,Q] at hh
  let P : Fin 4→V := ![r,a,b,x]
  let Q : Fin 5→V := ![r,t,c,d,x]
  let R : Fin 5→V := ![r,e,f,y,x]
  have hPinj : Function.Injective P := by
    intro i j heq
    fin_cases i <;> fin_cases j <;> simp [P] at heq ⊢
    · exact (edgeLayer_ne G (by decide : (0:ℕ)≠1) hr ha heq).elim
    · exact (edgeLayer_ne G (by decide : (0:ℕ)≠2) hr hb heq).elim
    · exact (edgeLayer_ne G (by decide : (0:ℕ)≠3) hr hx3 heq).elim
    · exact (edgeLayer_ne G (by decide : (1:ℕ)≠0) ha hr heq).elim
    · exact (edgeLayer_ne G (by decide : (1:ℕ)≠2) ha hb heq).elim
    · exact (edgeLayer_ne G (by decide : (1:ℕ)≠3) ha hx3 heq).elim
    · exact (edgeLayer_ne G (by decide : (2:ℕ)≠0) hb hr heq).elim
    · exact (edgeLayer_ne G (by decide : (2:ℕ)≠1) hb ha heq).elim
    · exact (edgeLayer_ne G (by decide : (2:ℕ)≠3) hb hx3 heq).elim
    · exact (edgeLayer_ne G (by decide : (3:ℕ)≠0) hx3 hr heq).elim
    · exact (edgeLayer_ne G (by decide : (3:ℕ)≠1) hx3 ha heq).elim
    · exact (edgeLayer_ne G (by decide : (3:ℕ)≠2) hx3 hb heq).elim
  have hQinj : Function.Injective Q := by
    intro i j heq
    fin_cases i <;> fin_cases j <;> simp [Q] at heq ⊢
    · exact (hrt.ne heq).elim
    · exact (edgeLayer_ne G (by decide : (0:ℕ)≠1) hr hc' heq).elim
    · exact (edgeLayer_ne G (by decide : (0:ℕ)≠2) hr hd heq).elim
    · exact (edgeLayer_ne G (by decide : (0:ℕ)≠3) hr hx3 heq).elim
    · exact (hrt.ne.symm heq).elim
    · exact (edgeLayer_ne G (by decide : (0:ℕ)≠1) ht hc' heq).elim
    · exact (edgeLayer_ne G (by decide : (0:ℕ)≠2) ht hd heq).elim
    · exact (edgeLayer_ne G (by decide : (0:ℕ)≠3) ht hx3 heq).elim
    · exact (edgeLayer_ne G (by decide : (1:ℕ)≠0) hc' hr heq).elim
    · exact (edgeLayer_ne G (by decide : (1:ℕ)≠0) hc' ht heq).elim
    · exact (edgeLayer_ne G (by decide : (1:ℕ)≠2) hc' hd heq).elim
    · exact (edgeLayer_ne G (by decide : (1:ℕ)≠3) hc' hx3 heq).elim
    · exact (edgeLayer_ne G (by decide : (2:ℕ)≠0) hd hr heq).elim
    · exact (edgeLayer_ne G (by decide : (2:ℕ)≠0) hd ht heq).elim
    · exact (edgeLayer_ne G (by decide : (2:ℕ)≠1) hd hc' heq).elim
    · exact (edgeLayer_ne G (by decide : (2:ℕ)≠3) hd hx3 heq).elim
    · exact (edgeLayer_ne G (by decide : (3:ℕ)≠0) hx3 hr heq).elim
    · exact (edgeLayer_ne G (by decide : (3:ℕ)≠0) hx3 ht heq).elim
    · exact (edgeLayer_ne G (by decide : (3:ℕ)≠1) hx3 hc' heq).elim
    · exact (edgeLayer_ne G (by decide : (3:ℕ)≠2) hx3 hd heq).elim
  have hRinj : Function.Injective R := by
    intro i j heq
    fin_cases i <;> fin_cases j <;> simp [R] at heq ⊢
    · exact (edgeLayer_ne G (by decide : (0:ℕ)≠1) hr he heq).elim
    · exact (edgeLayer_ne G (by decide : (0:ℕ)≠2) hr hf' heq).elim
    · exact (edgeLayer_ne G (by decide : (0:ℕ)≠3) hr hy heq).elim
    · exact (edgeLayer_ne G (by decide : (0:ℕ)≠3) hr hx3 heq).elim
    · exact (edgeLayer_ne G (by decide : (1:ℕ)≠0) he hr heq).elim
    · exact (edgeLayer_ne G (by decide : (1:ℕ)≠2) he hf' heq).elim
    · exact (edgeLayer_ne G (by decide : (1:ℕ)≠3) he hy heq).elim
    · exact (edgeLayer_ne G (by decide : (1:ℕ)≠3) he hx3 heq).elim
    · exact (edgeLayer_ne G (by decide : (2:ℕ)≠0) hf' hr heq).elim
    · exact (edgeLayer_ne G (by decide : (2:ℕ)≠1) hf' he heq).elim
    · exact (edgeLayer_ne G (by decide : (2:ℕ)≠3) hf' hy heq).elim
    · exact (edgeLayer_ne G (by decide : (2:ℕ)≠3) hf' hx3 heq).elim
    · exact (edgeLayer_ne G (by decide : (3:ℕ)≠0) hy hr heq).elim
    · exact (edgeLayer_ne G (by decide : (3:ℕ)≠1) hy he heq).elim
    · exact (edgeLayer_ne G (by decide : (3:ℕ)≠2) hy hf' heq).elim
    · exact (hxy.ne.symm heq).elim
    · exact (edgeLayer_ne G (by decide : (3:ℕ)≠0) hx3 hr heq).elim
    · exact (edgeLayer_ne G (by decide : (3:ℕ)≠1) hx3 he heq).elim
    · exact (edgeLayer_ne G (by decide : (3:ℕ)≠2) hx3 hf' heq).elim
    · exact (hxy.ne heq).elim
  refine ⟨(P,Q,R),⟨⟨hPinj,hra,hab,hbx⟩,⟨hQinj,hrt,htc,hcd,hdx⟩,
    ⟨hRinj,hre,hef,hfy,hxy.symm⟩,rfl,rfl,rfl,rfl,?_,?_,?_⟩,rfl,rfl,rfl,rfl⟩
  · intro i hi j hj
    fin_cases i <;> fin_cases j <;> norm_num [IntFour] at hi <;> norm_num [IntFive] at hj <;> simp [P,Q]
    · exact edgeLayer_ne G (by decide : (1:ℕ)≠0) ha ht
    · exact hac
    · exact edgeLayer_ne G (by decide : (1:ℕ)≠2) ha hd
    · exact edgeLayer_ne G (by decide : (2:ℕ)≠0) hb ht
    · exact edgeLayer_ne G (by decide : (2:ℕ)≠1) hb hc'
    · exact hbd
  · intro i hi j hj
    fin_cases i <;> fin_cases j <;> norm_num [IntFour] at hi <;> norm_num [IntFive] at hj <;> simp [P,R]
    · exact hae
    · exact edgeLayer_ne G (by decide : (1:ℕ)≠2) ha hf'
    · exact edgeLayer_ne G (by decide : (1:ℕ)≠3) ha hy
    · exact edgeLayer_ne G (by decide : (2:ℕ)≠1) hb he
    · exact hbf
    · exact edgeLayer_ne G (by decide : (2:ℕ)≠3) hb hy
  · intro i j hi hj
    fin_cases i <;> fin_cases j <;> norm_num [IntFive] at hi <;> norm_num [IntFive] at hj <;> simp [Q,R]
    · exact edgeLayer_ne G (by decide : (0:ℕ)≠1) ht he
    · exact edgeLayer_ne G (by decide : (0:ℕ)≠2) ht hf'
    · exact edgeLayer_ne G (by decide : (0:ℕ)≠3) ht hy
    · exact hce
    · exact edgeLayer_ne G (by decide : (1:ℕ)≠2) hc' hf'
    · exact edgeLayer_ne G (by decide : (1:ℕ)≠3) hc' hy
    · exact edgeLayer_ne G (by decide : (2:ℕ)≠1) hd he
    · exact hdf
    · exact edgeLayer_ne G (by decide : (2:ℕ)≠3) hd hy


theorem theta_contact_unique (hg : GirthSeven G) {w z : ThetaTuple V}
    (hw : ThetaWord G w) (hz : ThetaWord G z)
    (h0 : w.1 0=z.1 0) (ht : w.2.1 1=z.2.1 1)
    (hx : w.1 3=z.1 3) (hy : w.2.2 3=z.2.2 3) : w=z := by
  obtain ⟨hp,hq,hr,h0q,h0r,hlq,hlr,hpq,hpr,hqr⟩ := hw
  obtain ⟨hp',hq',hr',h0q',h0r',hlq',hlr',hpq',hpr',hqr'⟩ := hz
  have hpne : ∀ {i j : Fin 4},i≠j→w.1 i≠w.1 j := fun h he=>h (hp.1 he)
  have hqne : ∀ {i j : Fin 5},i≠j→w.2.1 i≠w.2.1 j := fun h he=>h (hq.1 he)
  have hrne : ∀ {i j : Fin 5},i≠j→w.2.2 i≠w.2.2 j := fun h he=>h (hr.1 he)
  have hrx := path3_dist G hg hp.2.1 hp.2.2.1 hp.2.2.2
    (hpne (by decide)) (hpne (by decide)) (hpne (by decide))
  have htx : G.dist (w.2.1 1) (w.1 3)=3 := by
    rw [hlq]
    exact path3_dist G hg hq.2.2.1 hq.2.2.2.1 hq.2.2.2.2
      (hqne (by decide)) (hqne (by decide)) (hqne (by decide))
  have hry : G.dist (w.1 0) (w.2.2 3)=3 := by
    rw [h0r]
    exact path3_dist G hg hr.2.1 hr.2.2.1 hr.2.2.2.1
      (hrne (by decide)) (hrne (by decide)) (hrne (by decide))
  have hp0 : G.Adj (w.1 0) (z.1 1) := by rw [h0]; exact hp'.2.1
  have hp3 : G.Adj (z.1 2) (w.1 3) := by rw [hx]; exact hp'.2.2.2
  have hq0 : G.Adj (w.2.1 1) (z.2.1 2) := by rw [ht]; exact hq'.2.2.1
  have hq3 : G.Adj (z.2.1 3) (w.1 3) := by rw [hx,hlq']; exact hq'.2.2.2.2
  have hr0 : G.Adj (w.1 0) (w.2.2 1) := by rw [h0r]; exact hr.2.1
  have hr0' : G.Adj (w.1 0) (z.2.2 1) := by rw [h0,h0r']; exact hr'.2.1
  have hr3 : G.Adj (z.2.2 2) (w.2.2 3) := by rw [hy]; exact hr'.2.2.2.1
  have hqx : G.Adj (w.2.1 3) (w.1 3) := by rw [hlq]; exact hq.2.2.2.2
  obtain ⟨hp1,hp2⟩ := route_three_unique G hg hrx hp.2.1 hp.2.2.1 hp.2.2.2 hp0 hp'.2.2.1 hp3
  obtain ⟨hq2,hq3'⟩ := route_three_unique G hg htx hq.2.2.1 hq.2.2.2.1 hqx hq0 hq'.2.2.2.1 hq3
  obtain ⟨hr1,hr2⟩ := route_three_unique G hg hry hr0 hr.2.2.1 hr.2.2.2.1 hr0' hr'.2.2.1 hr3
  have hq00 : w.2.1 0=z.2.1 0 := h0q.symm.trans (h0.trans h0q')
  have hr00 : w.2.2 0=z.2.2 0 := h0r.symm.trans (h0.trans h0r')
  have hq44 : w.2.1 4=z.2.1 4 := hlq.symm.trans (hx.trans hlq')
  have hr44 : w.2.2 4=z.2.2 4 := hlr.symm.trans (hx.trans hlr')
  apply Prod.ext
  · funext i; fin_cases i <;> assumption
  · apply Prod.ext
    · funext i; fin_cases i <;> assumption
    · funext i; fin_cases i <;> assumption

theorem theta_single_side (hc : CubicOnSupport G) (hf : ¬HasFarEdges G 4)
    (hg : GirthSeven G) (hm : G.edgeFinset.card=51) {w : ThetaTuple V}
    (hw : ThetaWord G w) :
    G.dist (w.1 0) (w.2.2 3)=3 ∧ G.dist (w.2.1 1) (w.2.2 3)≠3 := by
  obtain ⟨huv,hx,hy,hxy⟩ := (mem_extra_event G).mp (theta_contact G hc hf hg hm hw).1
  have hr := hw.2.2.1
  have h0r := hw.2.2.2.2.1
  have hrne : ∀ {i j : Fin 5},i≠j→w.2.2 i≠w.2.2 j := fun h he=>h (hr.1 he)
  have hry : G.dist (w.1 0) (w.2.2 3)=3 := by
    rw [h0r]
    exact path3_dist G hg hr.2.1 hr.2.2.1 hr.2.2.2.1
      (hrne (by decide)) (hrne (by decide)) (hrne (by decide))
  refine ⟨hry,fun h=>?_⟩
  have hd := (double_iff_sides G hf hg huv hy).mpr ⟨hry,h⟩
  exact no_double_double_inner G hc hf hg hm huv (mem_filter.mp hx).1 hy hxy
    (mem_filter.mp hx).2 (mem_filter.mp hd).2

/-- The theta and the root orientation are recovered exactly; the
two long arms can be exchanged before choosing the root, but not
after. This provides the final factor of eight in the parity cut. -/
theorem extra_contacts_card (hc : CubicOnSupport G) (hf : ¬HasFarEdges G 4)
    (hg : GirthSeven G) (hm : G.edgeFinset.card=51) :
    (ExtraEvents G).card=2*(thetaWords G).card := by
  classical
  let S := (thetaWords G).product (univ : Finset Bool)
  let f := fun p : ThetaTuple V×Bool=>
    if p.2 then ((p.1.1 0,p.1.2.1 1),(p.1.1 3,p.1.2.2 3)) else
      ((p.1.2.1 1,p.1.1 0),(p.1.1 3,p.1.2.2 3))
  have him : S.image f=ExtraEvents G := by
    ext e
    constructor
    · intro he
      obtain ⟨⟨w,b⟩,hp,rfl⟩ := mem_image.mp he
      have hw := (mem_filter.mp (mem_product.mp hp).1).2
      cases b
      · exact (theta_contact G hc hf hg hm hw).2
      · exact (theta_contact G hc hf hg hm hw).1
    · rintro he
      rcases e with ⟨⟨u,v⟩,x,y⟩
      obtain ⟨huv,hx,hy,hxy⟩ := (mem_extra_event G).mp he
      have hyD := ((edgeLayer_mem G).mp hy).2
      have hside : G.dist u y=3 ∨ G.dist v y=3 := by unfold edgeDepth at hyD; omega
      rcases hside with huy|hvy
      · obtain ⟨w,hw,h0,ht,hX,hY⟩ := extra_event_theta G hc hf hg hm huv hx hy hxy huy
        exact mem_image.mpr ⟨(w,true),mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _,hw⟩,mem_univ _⟩,
          by simp [f,h0,ht,hX,hY]⟩
      · have hswap : ∀ k,edgeLayer G v u k=edgeLayer G u v k := fun k=>edgeLayer_swap G v u k
        have hx' : x∈RootDoubles G (v,u) := by
          simp only [RootDoubles,mem_filter] at hx ⊢
          rw [hswap,hswap]
          exact hx
        obtain ⟨w,hw,h0,ht,hX,hY⟩ := extra_event_theta G hc hf hg hm huv.symm hx' (by rwa [hswap]) hxy hvy
        exact mem_image.mpr ⟨(w,false),mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _,hw⟩,mem_univ _⟩,
          by simp [f,h0,ht,hX,hY]⟩
  have hinj : Set.InjOn f (S:Set (ThetaTuple V×Bool)) := by
    rintro ⟨w,b⟩ hw ⟨z,c⟩ hz he
    have hw' := (mem_filter.mp (mem_product.mp hw).1).2
    have hz' := (mem_filter.mp (mem_product.mp hz).1).2
    have hW := theta_single_side G hc hf hg hm hw'
    have hZ := theta_single_side G hc hf hg hm hz'
    cases b <;> cases c <;> simp [f] at he ⊢
    · exact theta_contact_unique G hg hw' hz' he.1.2 he.1.1 he.2.1 he.2.2
    · exact (hW.2 (by rw [he.1.1,he.2.2]; exact hZ.1)).elim
    · exact (hW.2 (by rw [he.1.2,he.2.2]; exact hZ.1)).elim
    · exact theta_contact_unique G hg hw' hz' he.1.1 he.1.2 he.2.1 he.2.2
  rw [←him,card_image_iff.mpr hinj]
  change ((thetaWords G).product (univ : Finset Bool)).card=2*(thetaWords G).card
  rw [product_eq_sprod,card_product,card_univ,Fintype.card_bool,mul_comm]

/-- Exact actual graph parity contradiction. All contact terms
are charged by bijections on original graph walks and edges. -/
theorem no_girth_seven_51 (hc : CubicOnSupport G) (hf : ¬HasFarEdges G 4)
    (hg : GirthSeven G) (hm : G.edgeFinset.card=51) : False := by
  classical
  let _ : LinearOrder V := LinearOrder.lift' (Fintype.equivFin V) (Fintype.equivFin V).injective
  have ha := weighted_contact_budget G hc hf hg hm
  rw [←double_events_card,←contacts_card,←extra_events_card] at ha
  have hs := contact_split G
  have hsame := same_contacts_card G hc hf hg
  have hO := opp_contacts_card G hf hg
  have hJ := extra_contacts_card G hc hf hg hm
  obtain ⟨b,hB⟩ := double_events_even G
  obtain ⟨c,hC⟩ := cycle8_words_divisible G
  obtain ⟨t,hT⟩ := theta_words_divisible G
  omega

#print axioms opp_contacts_card
#print axioms extra_contacts_card
#print axioms no_girth_seven_51
end Erdos934Subcubic
