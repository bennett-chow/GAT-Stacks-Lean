/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.LieGroup.CoordinateDifferential
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.Calculus.MeanValue

/-! # Stability of actual invariant group ODEs in fixed coordinates -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Manifold Set Metric
open scoped Manifold ContDiff NNReal
namespace LieGroup
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {Q : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q]

/-- Actual group trajectories with close velocities remain close in a fixed
coordinate ball. Frame and derivative bounds are exactly those produced by
`exists_coordinateInvariantFrame_bounds`; no velocity derivatives enter. -/
theorem dist_coordinates_le_of_invariant_odes
    (c : Q ≃ₘ^∞⟮𝓘(ℝ, Q), I⟯ G) (z₀ : Q) (R : ℝ) (C D M : ℝ≥0)
    (hC : ∀ z ∈ closedBall z₀ R, ‖coordinateInvariantFrame c z‖ ≤ C)
    (hD : ∀ z ∈ closedBall z₀ R, ‖fderiv ℝ (coordinateInvariantFrame c) z‖ ≤ D)
    {γ η : ℝ → G} {b d : ℝ → E}
    (hγ : ∀ t ∈ Icc (0 : ℝ) 1, HasMFDerivAt 𝓘(ℝ, ℝ) I γ t
      ((1 : ℝ →L[ℝ] ℝ).smulRight
        (mulInvariantVectorField (I := I) (show GroupLieAlgebra I G from b t) (γ t))))
    (hη : ∀ t ∈ Icc (0 : ℝ) 1, HasMFDerivAt 𝓘(ℝ, ℝ) I η t
      ((1 : ℝ →L[ℝ] ℝ).smulRight
        (mulInvariantVectorField (I := I) (show GroupLieAlgebra I G from d t) (η t))))
    (hγstay : ∀ t ∈ Icc (0 : ℝ) 1, c.symm (γ t) ∈ closedBall z₀ R)
    (hηstay : ∀ t ∈ Icc (0 : ℝ) 1, c.symm (η t) ∈ closedBall z₀ R)
    (hinit : γ 0 = η 0)
    (hd : ∀ t ∈ Icc (0 : ℝ) 1, ‖d t‖ ≤ M) {ε : ℝ}
    (hb : ∀ t ∈ Icc (0 : ℝ) 1, ‖b t - d t‖ ≤ ε) :
    ∀ t ∈ Icc (0 : ℝ) 1, dist (c.symm (γ t)) (c.symm (η t)) ≤
      gronwallBound 0 (D * M) (C * ε) t := by
  let B := coordinateInvariantFrame c
  let u : ℝ → Q := fun t => c.symm (γ t)
  let v : ℝ → Q := fun t => c.symm (η t)
  have hu (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : HasDerivAt u (B (u t) (b t)) t :=
    hasDerivAt_coordinates_of_invariant_ode c (b t) (hγ t ht)
  have hv (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : HasDerivAt v (B (v t) (d t)) t :=
    hasDerivAt_coordinates_of_invariant_ode c (d t) (hη t ht)
  have hB : LipschitzOnWith D B (closedBall z₀ R) :=
    Convex.lipschitzOnWith_of_nnnorm_fderiv_le
      (fun z _ => (contDiff_coordinateInvariantFrame c).differentiable (by simp) z)
      hD (convex_closedBall z₀ R)
  have hlip (t : ℝ) (ht : t ∈ Ico (0 : ℝ) 1) :
      LipschitzOnWith (D * M) (fun z => B z (d t)) (closedBall z₀ R) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro z hz w hw
    calc
      dist (B z (d t)) (B w (d t)) = ‖(B z - B w) (d t)‖ := by
        rw [dist_eq_norm, sub_apply]
      _ ≤ ‖B z - B w‖ * ‖d t‖ := (B z - B w).le_opNorm _
      _ ≤ ((D : ℝ) * dist z w) * M := mul_le_mul
        (by simpa only [dist_eq_norm] using hB.dist_le_mul z hz w hw)
        (hd t ⟨ht.1, ht.2.le⟩) (norm_nonneg _) (mul_nonneg D.coe_nonneg dist_nonneg)
      _ = (D * M : ℝ≥0) * dist z w := by simp only [NNReal.coe_mul]; ring
  have hforcing (t : ℝ) (ht : t ∈ Ico (0 : ℝ) 1) :
      dist (B (u t) (b t)) (B (u t) (d t)) ≤ C * ε := by
    rw [dist_eq_norm, ← map_sub]
    exact (B (u t)).le_of_opNorm_le_of_le (hC _ (hγstay t ⟨ht.1, ht.2.le⟩))
      (hb t ⟨ht.1, ht.2.le⟩)
  have he := dist_le_of_approx_trajectories_ODE_of_mem
    (v := fun t z => B z (d t)) (s := fun _ => closedBall z₀ R) hlip
    (fun t ht => (hu t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hu t ⟨ht.1, ht.2.le⟩).hasDerivWithinAt) hforcing
    (fun t ht => hγstay t ⟨ht.1, ht.2.le⟩)
    (fun t ht => (hv t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hv t ⟨ht.1, ht.2.le⟩).hasDerivWithinAt)
    (fun _ _ => le_of_eq (dist_self _)) (fun t ht => hηstay t ⟨ht.1, ht.2.le⟩)
    (show dist (u 0) (v 0) ≤ 0 by simp only [u, v, hinit, dist_self, le_refl])
  simpa only [add_zero, sub_zero, NNReal.coe_mul, u, v] using he

end LieGroup
