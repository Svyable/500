/-
Copyright 2026 Sven Hardy Benson.
SPDX-License-Identifier: Apache-2.0
-/
import Bridge
import E13
import E14
import E17Main

/-!
# Proofs of `e(13,4) = 7936`, `e(14,4) = 15992` and `e(17,4) = 128888`

Each certificate file proves its value in the bitmask model; `Bridge` turns
that into the set-family statement of `Challenge`.
-/

namespace Kleitman

theorem e_13_4 : IsGreatest (matchingFreeSizes 13 4) 7936 :=
  isGreatest_of_mask
    (fun L hnd hlt hno => E13.e13.1 L hnd (fun m hm => by simpa using hlt m hm) hno)
    (by
      obtain ⟨L, h1, h2, h3, h4⟩ := E13.e13.2
      exact ⟨L, h1, fun m hm => by simpa using h2 m hm, h3, h4⟩)

theorem e_14_4 : IsGreatest (matchingFreeSizes 14 4) 15992 :=
  isGreatest_of_mask
    (fun L hnd hlt hno => E14.e14.1 L hnd (fun m hm => by simpa using hlt m hm) hno)
    (by
      obtain ⟨L, h1, h2, h3, h4⟩ := E14.e14.2
      exact ⟨L, h1, fun m hm => by simpa using h2 m hm, h3, h4⟩)

theorem e_17_4 : IsGreatest (matchingFreeSizes 17 4) 128888 :=
  isGreatest_of_mask
    (fun L hnd hlt hno => E17.e17.1 L hnd (fun m hm => by simpa using hlt m hm) hno)
    (by
      obtain ⟨L, h1, h2, h3, h4⟩ := E17.e17.2
      exact ⟨L, h1, fun m hm => by simpa using h2 m hm, h3, h4⟩)

end Kleitman

#print axioms Kleitman.e_13_4
#print axioms Kleitman.e_14_4
#print axioms Kleitman.e_17_4
