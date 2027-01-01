/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedGradientActionCompletion

/-! # Translation of the actual atlas points in the completed product coordinates -/
noncomputable section
open UniformSpace
namespace RicciFlow.VolumeDichotomy

/-- The signed flow fixes the completed transverse coordinate of every regular point,
and the real coordinate there equals its original height. -/
theorem closedLine_signed_translation_in_product_coordinates {M X Y : Type*}
    [MetricSpace X] [MetricSpace Y] (m : M → Y) (w : M → ℝ) (φ : ℝ → M → M)
    (zero : ∀ x, φ 0 x = x) (add : ∀ a b x, φ a (φ b x) = φ (a + b) x)
    (e : WithLp 2 (X × ℝ) ≃ᵢ Y)
    (base : ∀ x : M, ∃ z : X, ∀ a, e (WithLp.toLp 2 (z,a)) = m (φ a (φ (-w x) x))) :
    (∀ x, (e.symm (m x)).ofLp.2 = w x) ∧
    ∀ a x, (e.symm (m (φ a x))).ofLp = ((e.symm (m x)).ofLp.1,w x+a) := by
  have orbit (x : M) : ∃ z : X, ∀ a, e (WithLp.toLp 2 (z,w x+a)) = m (φ a x) := by
    obtain ⟨z,hz⟩ := base x
    refine ⟨z,fun a => ?_⟩
    rw [hz,add,show w x + a + -w x = a by ring]
  have coordinates (a : ℝ) (x : M) : ∃ z : X,
      (e.symm (m x)).ofLp = (z,w x) ∧ (e.symm (m (φ a x))).ofLp = (z,w x+a) := by
    obtain ⟨z,hz⟩ := orbit x
    have initial : e (WithLp.toLp 2 (z,w x)) = m x := by simpa only [add_zero,zero] using hz 0
    refine ⟨z,?_,?_⟩
    · rw [← initial,e.symm_apply_apply]
    · rw [← hz a,e.symm_apply_apply]
  refine ⟨fun x => ?_,fun a x => ?_⟩
  · obtain ⟨z,first,_⟩ := coordinates 0 x
    exact congrArg Prod.snd first
  · obtain ⟨z,first,last⟩ := coordinates a x
    rw [first,last]

end RicciFlow.VolumeDichotomy
