module

public import Spider.Relocate
public import Spider.Seam

@[expose] public section

namespace Patterson
open Mixed Rofa
set_option maxHeartbeats 3000000

private theorem joinCopies (i j a : Nat) :
    List.replicate i a ++ List.replicate j a = List.replicate (i+j) a := by
  induction i with
  | zero => simp
  | succ i ih => simp [Nat.succ_add,List.replicate_succ,ih]

private theorem cutCopies (k j a : Nat) (hj : j<k) :
    List.replicate k a = List.replicate j a ++ a :: List.replicate (k-1-j) a := by
  rw [← List.replicate_succ,joinCopies,show j+(k-1-j+1)=k by omega]

/-- Select the leg carrying zero, then move it back into its original slot. -/
theorem assemble {n p k : Nat} (hn : 0<n) (hp : 1≤p) (hk : 1≤k)
    (long : ∀ d, 0<d → d≤2*n → ∃ f, Graceful (Legs (2*n) (p-1) k n) f ∧ f d=0)
    (short : ∀ d, d≤n → ∃ f, Graceful (Legs n p (k-1) n) f ∧ f d=0) :
    ZeroRotatable (List.replicate p (2*n) ++ List.replicate k n) := by
  intro i hi
  simp only [List.sum_append,List.sum_replicate_nat] at hi
  by_cases l : 0<i ∧ i≤p*(2*n)
  · obtain ⟨j,y,hj,hy,e⟩ := decode (a:=0) (n:=2*n) (k:=p) (x:=i)
      (by omega) (by omega) (by omega)
    have H := long (y+1) (by omega) (by omega)
    rw [cutCopies p j _ hj,List.append_assoc,List.cons_append]
    have E : i=if y+1=0 then 0 else (List.replicate j (2*n)).sum+(y+1) := by
      simp only [List.sum_replicate_nat]; split <;> omega
    rw [E]
    apply relocate (by intro t ht; simp only [List.mem_replicate] at ht; omega)
      (by intro t ht; simp only [List.mem_append,List.mem_replicate] at ht; omega)
      (by omega) (by omega)
    rw [← List.append_assoc,joinCopies,show j+(p-1-j)=p-1 by omega]
    exact H
  obtain ⟨j,d,hj,hd,e⟩ : ∃ j d, j<k ∧ d≤n ∧
      i=if d=0 then 0 else p*(2*n)+j*n+d := by
    by_cases q : i=0
    · exact ⟨0,0,by omega,by omega,by simp [q]⟩
    obtain ⟨j,y,hj,hy,e⟩ := decode (a:=p*(2*n)) (k:=k) (n:=n) (x:=i)
      (by omega) (by omega) hi
    exact ⟨j,y+1,hj,by omega,by split <;> omega⟩
  have H := short d hd
  rw [cutCopies k j _ hj,← List.append_assoc]
  have E : i=if d=0 then 0 else (List.replicate p (2*n) ++ List.replicate j n).sum+d := by
    simpa only [List.sum_append,List.sum_replicate_nat] using e
  rw [E]
  apply relocate (by intro t ht; simp only [List.mem_append,List.mem_replicate] at ht; omega)
    (by intro t ht; simp only [List.mem_replicate] at ht; omega) (by omega) hd
  rw [List.append_assoc,joinCopies,show j+(k-1-j)=k-1 by omega]
  exact H

theorem longSeedHit {n p k d : Nat} (hn : 3≤n) (hk : p≤capacity (2*p+k))
    (pd : 0<d) (hd : d≤2*n) :
    ∃ f, Graceful (Legs (2*n) p k n) f ∧ f d=0 := by
    obtain ⟨y,rfl⟩ : ∃ y, d=y+1 := ⟨d-1,by omega⟩
    have seed : ∃ g, Alpha (2*n) g ∧ g (y+1)=0 ∧ (2*n)/2<g 0+n := by
      by_cases t : y=0
      · obtain ⟨g,h,b,_,z⟩ := reverseBlock (n:=2*n) (m:=2) (by omega)
          (start _ _ (by omega) (by omega))
        exact ⟨g,h,by simpa [t] using z,by omega⟩
      obtain ⟨g,h,z⟩ := position (2*n) (y+1) (by omega) (by omega)
      have r : g 0≠0 := by
        intro q
        have := adjacent h (by omega) (by omega : y+1≤2*n) (by omega : 0≤2*n) z q
        omega
      exact ⟨g,h,z,by omega⟩
    obtain ⟨g,h,z,b⟩ := seed
    exact fusedOffset hk (by omega) hd h z b

/-- Any number of doubled legs with at least 2p−1 ordinary legs for p pairs
including one available for the prescribed zero. -/
theorem doubled (n p k : Nat) (hn : 3≤n) (ok : n≠4) (hp : 1≤p) (hk : 2*p≤k+1) :
    ZeroRotatable (List.replicate p (2*n) ++ List.replicate k n) := by
  apply assemble (by omega) hp (by omega)
  · exact fun _ pd hd => longSeedHit hn (capOld (by omega)) pd hd
  intro d hd
  obtain ⟨g,h,z⟩ := position n d hd (by omega)
  exact fusedOffset (capOld (by omega)) (by omega) hd h z (by omega)

/-- The one-path seed cannot supply the central zero for length four.
This only rules out a construction, not a graceful labeling of the spider. -/
theorem noCenterSeed : ¬ Hits 4 2 := by
  rintro ⟨g,h,z⟩
  have b0 := h.bound 0 (by decide)
  have b1 := h.bound 1 (by decide)
  have b3 := h.bound 3 (by decide)
  have b4 := h.bound 4 (by decide)
  have v (i j : Nat) (l : i≤4) (r : j≤4) (p : i%2=j%2) (n : i≠j) : g i≠g j :=
    fun e => n (h.inj i j l r p e)
  have e02 := v 0 2 (by decide) (by decide) (by decide) (by decide)
  have e04 := v 0 4 (by decide) (by decide) (by decide) (by decide)
  have e24 := v 2 4 (by decide) (by decide) (by decide) (by decide)
  have e13 := v 1 3 (by decide) (by decide) (by decide) (by decide)
  have d (i j : Nat) (l : i<4) (r : j<4) (n : i≠j) : sum g i≠sum g j :=
    fun e => n (h.diff i j l r e)
  have d02 := d 0 2 (by decide) (by decide) (by decide)
  have d13 := d 1 3 (by decide) (by decide) (by decide)
  have d03 := d 0 3 (by decide) (by decide) (by decide)
  unfold cap at b0 b1 b3 b4
  simp only [sum,Nat.reduceAdd] at d02 d13 d03
  omega
