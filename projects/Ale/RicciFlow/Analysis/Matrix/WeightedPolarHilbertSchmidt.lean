/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted for new contributions by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Matrix.WeightedPolarDifferential
import RicciFlow.Analysis.InnerProductSpace.FiniteWeightedL2

/-! # Full finite-direction estimate for weighted polar centers

The directional estimate is summed in the Euclidean norm, using Minkowski
rather than a number-of-directions bound. For an orthonormal basis of the base
these are the exact Hilbert--Schmidt derivative norms. All matrix norms in the
formula are the named Frobenius norm, while calculus retains operator topology.
-/

open scoped Matrix.Norms.L2Operator Topology
open Filter
namespace Matrix

variable {n ι E α : Type*} [Fintype n] [DecidableEq n] [Fintype ι] [Fintype α]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The weighted polar derivative satisfies the full finite-direction L2 bound,
with no loss depending on the number of directions or branches. Taking `v` to
be an orthonormal basis gives the full Hilbert--Schmidt bound in the blueprint. -/
theorem sqrt_sum_sq_fderiv_weightedPolarCenter_le
    {w : ι → E → ℝ} {B : ι → E → Matrix n n ℝ} {x : E}
    (hw : ∀ i, DifferentiableAt ℝ (w i) x) (hB : ∀ i, DifferentiableAt ℝ (B i) x)
    (hw0 : ∀ i, 0 ≤ w i x) (hs : ∀ᶠ y in 𝓝 x, ∑ i, w i y = 1)
    {R : Matrix n n ℝ} (hR : R ∈ orthogonalGroup n ℝ) {δ : ℝ} (hδ : δ < 1)
    (hnear : ∀ i, frobeniusNorm (B i x - R) ≤ δ) (v : α → E) :
    Real.sqrt (∑ j, (frobeniusNorm (fderiv ℝ
      (fun y => weightedPolarCenter (fun i => w i y) (fun i => B i y)) x (v j)))^2) ≤
      (1 - δ)⁻¹ * ((∑ i, w i x * Real.sqrt
        (∑ j, (frobeniusNorm (fderiv ℝ (B i) x (v j)))^2)) +
        δ * ∑ i, Real.sqrt (∑ j, (fderiv ℝ (w i) x (v j))^2)) := by
  have hsum : ∑ i, w i x ≠ 0 := by rw [hs.self_of_nhds]; norm_num
  obtain ⟨i, _, _⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum
  have hδ0 : 0 ≤ δ := (frobeniusNorm_nonneg _).trans (hnear i)
  have h := Real.sqrt_sum_sq_le_weighted
    (fun j => frobeniusNorm (fderiv ℝ
      (fun y => weightedPolarCenter (fun i => w i y) (fun i => B i y)) x (v j)))
    (fun i j => frobeniusNorm (fderiv ℝ (B i) x (v j)))
    (fun i j => |fderiv ℝ (w i) x (v j)|) (fun i => w i x)
    (fun _ => frobeniusNorm_nonneg _) (fun _ _ => frobeniusNorm_nonneg _)
    (fun _ _ => abs_nonneg _) hw0 hδ0 (by positivity : 0 ≤ (1 - δ)⁻¹)
    (fun j => frobeniusNorm_fderiv_weightedPolarCenter_le hw hB hw0 hs hR hδ hnear (v j))
  simpa only [sq_abs] using h

end Matrix
