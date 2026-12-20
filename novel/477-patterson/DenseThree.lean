import AllDoubled
namespace Patterson
open Mixed

/-- The eight-block construction is the first recursive improvement. -/
theorem allDoubledThree (n k : Nat) (hn : 0<n) (hk : 3≤k) :
    ZeroRotatable (List.replicate 3 (2*n) ++ List.replicate k n) :=
  allDoubledCapacity n 3 k hn (by decide) (by omega)
    (Nat.le_trans (by decide +kernel : 3≤capacity 8) (capMono (by omega)))

end Patterson
