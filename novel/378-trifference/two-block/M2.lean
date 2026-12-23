import Matrix
namespace Trifference.ThreeBlock.Matrix
set_option maxHeartbeats 0
set_option maxRecDepth 10000
private def pick (_a : Nat) : Nat := 67
private def cert (x : Nat) : Nat :=
  let s := (0xc8eac5ea83cdafdbdc412003b425e847 >>> (16 * (x % 8))) % 65536
  let k := (x*s + s*s) % 2147483647 % 49
  pick ((0x0 >>> (1 * k)) % 2)

theorem cover2 : ∃ cert, covers 2 cert = true := by
  exact ⟨cert, by decide +kernel⟩
end Trifference.ThreeBlock.Matrix
