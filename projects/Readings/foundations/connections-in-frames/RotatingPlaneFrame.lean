/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic

/-! # An orthonormal frame turning in a Euclidean plane -/

noncomputable section
namespace RicciFlow.Geometry.RotatingPlaneFrame

abbrev Plane := ℝ × ℝ

def first (θ : ℝ) : Plane := (Real.cos θ, Real.sin θ)
def second (θ : ℝ) : Plane := (-Real.sin θ, Real.cos θ)
def dot (v w : Plane) : ℝ := v.1 * w.1 + v.2 * w.2

-- BEGIN READER orthonormal
theorem orthonormal (θ : ℝ) :
    dot (first θ) (first θ) = 1 ∧ dot (second θ) (second θ) = 1 ∧
      dot (first θ) (second θ) = 0 := by
  dsimp [first, second, dot]
  have h := Real.sin_sq_add_cos_sq θ
  exact ⟨by nlinarith, by nlinarith, by ring⟩
-- END READER orthonormal

-- BEGIN READER moving_basis
theorem moving_basis {θ : ℝ → ℝ} {t ω : ℝ} (hθ : HasDerivAt θ ω t) :
    HasDerivAt (fun s => first (θ s)) (ω • second (θ t)) t ∧
      HasDerivAt (fun s => second (θ s)) ((-ω) • first (θ t)) t := by
  have hc := (Real.hasDerivAt_cos (θ t)).comp t hθ
  have hs := (Real.hasDerivAt_sin (θ t)).comp t hθ
  constructor
  · convert hc.prodMk hs using 1 <;> first | rfl | (ext <;> simp [second] <;> ring)
  · convert hs.neg.prodMk hc using 1 <;> first | rfl | (ext <;> simp [first] <;> ring)
-- END READER moving_basis

-- BEGIN READER differentiate_components
theorem differentiate_components {θ a b : ℝ → ℝ} {t ω u v : ℝ}
    (hθ : HasDerivAt θ ω t) (ha : HasDerivAt a u t) (hb : HasDerivAt b v t) :
    HasDerivAt (fun s => a s • first (θ s) + b s • second (θ s))
      ((u - ω * b t) • first (θ t) + (v + ω * a t) • second (θ t)) t := by
  obtain ⟨h₁, h₂⟩ := moving_basis hθ
  convert (ha.smul h₁).add (hb.smul h₂) using 1
  ext <;> simp [first, second] <;> ring
-- END READER differentiate_components

-- BEGIN READER parallel_components
theorem parallel_components {θ : ℝ → ℝ} {t ω : ℝ} (hθ : HasDerivAt θ ω t)
    (w : Plane) :
    HasDerivAt (fun s => dot w (first (θ s))) (ω * dot w (second (θ t))) t ∧
      HasDerivAt (fun s => dot w (second (θ s))) (-ω * dot w (first (θ t))) t := by
  have hc := (Real.hasDerivAt_cos (θ t)).comp t hθ
  have hs := (Real.hasDerivAt_sin (θ t)).comp t hθ
  constructor
  · convert (hc.const_mul w.1).add (hs.const_mul w.2) using 1 <;>
      first | rfl | (dsimp [dot, second]; ring)
  · convert (hs.neg.const_mul w.1).add (hc.const_mul w.2) using 1 <;>
      first | rfl | (dsimp [dot, first]; ring)
-- END READER parallel_components

-- BEGIN READER reconstruct
theorem reconstruct (w : Plane) (θ : ℝ) :
    dot w (first θ) • first θ + dot w (second θ) • second θ = w := by
  have h := Real.sin_sq_add_cos_sq θ
  ext <;> simp [dot, first, second] <;> nlinarith [congrArg (fun u : ℝ => w.1 * u) h,
    congrArg (fun u : ℝ => w.2 * u) h]
-- END READER reconstruct
end RicciFlow.Geometry.RotatingPlaneFrame
