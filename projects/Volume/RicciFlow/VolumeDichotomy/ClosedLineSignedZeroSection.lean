/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Homeomorph.Defs
import Mathlib.Tactic.Abel

/-! # The zero section of a signed real action

The zero-section coordinate of a point is obtained by flowing backwards
through its own height. This construction uses only the given action and
height, so both coordinates stay on the same original slice.
-/
noncomputable section
open Function
namespace RicciFlow.VolumeDichotomy
variable {X : Type*} [TopologicalSpace X]

/-- Coordinates for a real action that adds its parameter to the signed height. -/
def closedLineSignedZeroSectionHomeomorph (w : X → ℝ) (hw : Continuous w)
    (φ : ℝ → X → X) (hφ : Continuous (uncurry φ)) (zero : ∀ x, φ 0 x = x)
    (add : ∀ a b x, φ a (φ b x) = φ (a + b) x)
    (height : ∀ a x, w (φ a x) = w x + a) : ({x : X // w x = 0} × ℝ) ≃ₜ X := by
  let proj (x : X) : {z : X // w z = 0} :=
    ⟨φ (-w x) x, (height (-w x) x).trans (add_neg_cancel _)⟩
  have cp : Continuous proj := (hφ.comp (hw.neg.prodMk continuous_id)).subtype_mk _
  refine { toFun := fun p => φ p.2 p.1.val, invFun := fun x => (proj x,w x),
           left_inv := ?_, right_inv := ?_,
           continuous_toFun := ?_, continuous_invFun := cp.prodMk hw }
  · rintro ⟨x,a⟩
    apply Prod.ext
    · apply Subtype.ext
      change φ (-w (φ a x.val)) (φ a x.val) = x.val
      rw [height,x.property,zero_add,add,neg_add_cancel,zero]
    · change w (φ a x.val) = a
      rw [height,x.property,zero_add]
  · intro x
    change φ (w x) (φ (-w x) x) = x
    rw [add,add_neg_cancel,zero]
  · exact hφ.comp (continuous_snd.prodMk (continuous_subtype_val.comp continuous_fst))

/-- In zero-section coordinates the action translates the real factor and preserves
the chosen horizontal representative. -/
theorem closedLine_signed_zero_section_translation (w : X → ℝ) (hw : Continuous w)
    (φ : ℝ → X → X) (hφ : Continuous (uncurry φ)) (zero : ∀ x, φ 0 x = x)
    (add : ∀ a b x, φ a (φ b x) = φ (a + b) x) (height : ∀ a x, w (φ a x) = w x + a) :
    let e := closedLineSignedZeroSectionHomeomorph w hw φ hφ zero add height
    ∀ a x, e.symm (φ a x) = ((e.symm x).1, (e.symm x).2 + a) := by
  intro e a x
  apply Prod.ext
  · apply Subtype.ext
    change φ (-w (φ a x)) (φ a x) = φ (-w x) x
    rw [height,add]
    congr 1
    abel
  · exact height a x

end RicciFlow.VolumeDichotomy
