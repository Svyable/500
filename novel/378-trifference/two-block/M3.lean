import Matrix
namespace Trifference.ThreeBlock.Matrix
set_option maxHeartbeats 0
set_option maxRecDepth 10000
private def pick (a : Nat) : Nat := (if a < 1 then 4295 else (if a < 2 then 4325 else 5315))
private def cert (x : Nat) : Nat :=
  let s := (0xc8e34f8065b8a289bb2decd40052557620031210b7d93eb6b425ec2ac5eae9052632819b75c81f5adafb3a55a193c739fb625a1014892263b6c185efd554d40083cd3f6987116fe6dc417433 >>> (16 * (x % 38))) % 65536
  let k := (x*s + s*s) % 2147483647 % 229
  pick ((0x2000000000002000002000008200000000000000000000000000000404000000000000800000000000000800 >>> (2 * k)) % 4)

theorem cover3 : ∃ cert, covers 3 cert = true := by
  exact ⟨cert, by decide +kernel⟩
end Trifference.ThreeBlock.Matrix
