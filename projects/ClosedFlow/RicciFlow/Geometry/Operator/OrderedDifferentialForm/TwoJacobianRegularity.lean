/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Operator.OrderedDifferentialForm.ActualJacobianCharge
import RicciFlow.Geometry.Operator.OrderedDifferentialForm.JacobianIdentity
import RicciFlow.Geometry.Operator.Gradient.FamilyPairing

/-! # Original-model regularity of the ordered two-Jacobian

The actual ordered differential tensor and the actual gradient Gram have
exactly the same normalized square norm. Polarization then gives joint
smoothness of its positive regularization on the original model, including
critical points and the original time faces. No PDE or kernel is transported.
-/
set_option autoImplicit false
noncomputable section
open Bundle Set Manifold DifferentialGeometry DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Operator
open RicciFlow.Geometry.Metric.Family
open scoped Manifold ContDiff Matrix
namespace RicciFlow.Geometry.Operator
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- The actual normalized two-form square is the scalar gradient Gram
polynomial, on any finite model and without a noncritical-point assumption. -/
theorem normSq_orderedDifferentialTensor_two_div_two_eq_gradient_gram
    (g : SmoothRiemannianMetric I M) (y : Fin 2 → ℝ → M → ℝ) (t : ℝ) (x : M) :
    normSq0S g x 2 (orderedDifferentialTensor y t x) / 2 =
      g.inner x (gradientFun g (y 0 t) x) (gradientFun g (y 0 t) x) *
        g.inner x (gradientFun g (y 1 t) x) (gradientFun g (y 1 t) x) -
          (g.inner x (gradientFun g (y 0 t) x) (gradientFun g (y 1 t) x)) ^ 2 := by
  have hh := normSq_ordered_differentials_eq_factorial_gram g (fun i => y i t) x
  change normSq0S g x 2 (orderedDifferentialTensor y t x) = _ at hh
  norm_num only [Nat.factorial, Nat.cast_ofNat] at hh
  rw [hh]
  simp only [Matrix.det_fin_two, Matrix.of_apply]
  rw [g.symm x (gradientFun g (y 1 t) x) (gradientFun g (y 0 t) x)]
  ring

variable [T2Space M] [I.Boundaryless]

/-- The exact normalized ordered two-form energy is jointly smooth on
the original arbitrary time set. -/
theorem orderedDifferentialTensor_two_energy_contMDiffOn
    (g : ℝ → SmoothRiemannianMetric I M) (y : Fin 2 → ℝ → M → ℝ)
    {D : Set ℝ} (hg : LocallySmoothOn g D)
    (hy : ∀ i, ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞
      (Function.uncurry (y i)) (D ×ˢ (univ : Set M))) :
    ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞
      (fun p : ℝ × M => normSq0S (g p.1) p.2 2
        (orderedDifferentialTensor y p.1 p.2) / 2) (D ×ˢ univ) := by
  have hp (i j : Fin 2) := contMDiffOn_gradient_pairing_family g hg (hy i) (hy j)
  apply (((hp 0 0).mul (hp 1 1)).sub ((hp 0 1).pow 2)).congr
  intro p _hp
  exact normSq_orderedDifferentialTensor_two_div_two_eq_gradient_gram (g p.1) y p.1 p.2

/-- The actual ordered Jacobian is jointly continuous even at zero
regularization and critical points. -/
theorem regularizedOrderedTwoJacobian_continuousOn
    (g : ℝ → SmoothRiemannianMetric I M) (y : Fin 2 → ℝ → M → ℝ)
    {D : Set ℝ} (hg : LocallySmoothOn g D)
    (hy : ∀ i, ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞
      (Function.uncurry (y i)) (D ×ˢ (univ : Set M))) (β : ℝ) :
    ContinuousOn (Function.uncurry (regularizedOrderedTwoJacobian g y β)) (D ×ˢ univ) := by
  have hP := (orderedDifferentialTensor_two_energy_contMDiffOn g y hg hy).continuousOn
  apply (hP.add (continuousOn_const (c := β ^ 2))).sqrt.congr
  intro p _hp
  rfl

/-- Smoothness of the original coordinate family and original metric
produces the regularized ordered Jacobian's joint smoothness. -/
theorem regularizedOrderedTwoJacobian_contMDiffOn
    (g : ℝ → SmoothRiemannianMetric I M) (y : Fin 2 → ℝ → M → ℝ)
    {D : Set ℝ} (hg : LocallySmoothOn g D)
    (hy : ∀ i, ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞
      (Function.uncurry (y i)) (D ×ˢ (univ : Set M))) {β : ℝ} (hβ : 0 < β) :
    ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞
      (Function.uncurry (regularizedOrderedTwoJacobian g y β)) (D ×ˢ univ) := by
  have hP := orderedDifferentialTensor_two_energy_contMDiffOn g y hg hy
  intro p hp
  have hpos : 0 < normSq0S (g p.1) p.2 2 (orderedDifferentialTensor y p.1 p.2) / 2 +
      β ^ 2 := add_pos_of_nonneg_of_pos
    (div_nonneg (normSq0S_nonneg _ _ _ _) (by norm_num)) (sq_pos_of_pos hβ)
  change ContMDiffWithinAt (𝓘(ℝ).prod I) 𝓘(ℝ) ∞
    (fun z : ℝ × M => Real.sqrt
      (normSq0S (g z.1) z.2 2 (orderedDifferentialTensor y z.1 z.2) / 2 + β ^ 2))
    (D ×ˢ univ) p
  exact (Real.contDiffAt_sqrt hpos.ne').comp_contMDiffWithinAt
    (f := fun z : ℝ × M =>
      normSq0S (g z.1) z.2 2 (orderedDifferentialTensor y z.1 z.2) / 2 + β ^ 2)
    ((hP p hp).add (contMDiffWithinAt_const (c := β ^ 2)))
end RicciFlow.Geometry.Operator
