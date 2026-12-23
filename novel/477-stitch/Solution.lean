import Repair
import Exact
namespace Stitch

theorem rules : Statement :=
  ⟨fun _ _ _ _ => glue,fun _ => rev,fun _ _ _ k => extend k,fun _ => plain,
   fun _ _ _ _ _ _ => insert⟩
theorem criterion : ∀ T x y k, Good T → x≤T.a → y≤T.b → 0<k →
    (Good (fan T x y k) ↔ Cut T x y) := fun _ _ _ _ => exactFan
theorem compatible : Batch := batch
theorem collection : GridExtension := family
theorem coordinates : Transpose := transpose
theorem coordinated : Repair := repair
theorem necessary : Separation := separation
theorem displacement : Far := far

#print axioms rules
#print axioms criterion
#print axioms compatible
#print axioms collection
#print axioms coordinates
#print axioms coordinated
#print axioms necessary
#print axioms displacement
end Stitch
