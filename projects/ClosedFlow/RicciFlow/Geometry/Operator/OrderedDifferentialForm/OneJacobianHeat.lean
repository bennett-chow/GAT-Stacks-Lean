/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Operator.OrderedDifferentialForm.TwoJacobianRegularity
import RicciFlow.Geometry.Operator.Gradient.RegularizedLength

/-! # The first original differential has a nonpositive heat residual

This is the prefix-one part of Bamler III, arXiv:2009.03243v2,
`eq_square_omega_Kato_Lp_bound` and `Lem_R_omega_n2_omega`. The ordered
Hessian-pair sum is empty, so the actual Ricci/caloric equations imply the
sign on both closed time faces, without a Hessian-energy input.
-/
set_option autoImplicit false
noncomputable section
open Bundle Set Manifold DifferentialGeometry DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.PDE.RicciFlow
open scoped Manifold ContDiff BigOperators
namespace RicciFlow.Geometry.Operator
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- The actual regularized length of the first differential. -/
def regularizedGradientLength (g : ℝ → SmoothRiemannianMetric I M)
    (u : ℝ → M → ℝ) (b t : ℝ) (x : M) : ℝ :=
  Real.sqrt (normGradSqFun (g t) (u t) x + b ^ 2)

/-- The one-form normalization agrees with the actual gradient length,
without smoothness or noncritical-point assumptions. -/
theorem normSq_orderedDifferentialTensor_one_eq_normGradSq
    (g : SmoothRiemannianMetric I M) (u : ℝ → M → ℝ) (t : ℝ) (x : M) :
    normSq0S g x 1 (orderedDifferentialTensor (fun _ : Fin 1 => u) t x) =
      normGradSqFun g (u t) x := by
  have hh := normSq_ordered_differentials_eq_factorial_gram g
    (fun _ : Fin 1 => u t) x
  change normSq0S g x 1 (orderedDifferentialTensor (fun _ : Fin 1 => u) t x) = _ at hh
  simp only [show ((1 : ℕ).factorial : ℝ) = 1 by norm_num, one_mul,
    Matrix.det_fin_one, Matrix.of_apply] at hh
  exact hh

/-- Regularization changes the actual length by at most b, uniformly also
at critical points. -/
theorem regularizedGradientLength_sub_unregularized_mem_Icc
    (g : ℝ → SmoothRiemannianMetric I M) (u : ℝ → M → ℝ)
    {b : ℝ} (hb : 0 ≤ b) (t : ℝ) (x : M) :
    regularizedGradientLength g u b t x - regularizedGradientLength g u 0 t x ∈
      Icc (0 : ℝ) b := by
  let P := normGradSqFun (g t) (u t) x
  have hP : 0 ≤ P := normGradSqFun_nonneg _ _ _
  change Real.sqrt (P + b ^ 2) - Real.sqrt (P + 0 ^ 2) ∈ Icc (0 : ℝ) b
  simp only [zero_pow (by decide : 2 ≠ 0), add_zero]
  constructor
  · exact sub_nonneg.mpr (Real.sqrt_le_sqrt (by nlinarith only [sq_nonneg b]))
  · have hsq0 := Real.sq_sqrt hP
    have hsq1 := Real.sq_sqrt (add_nonneg hP (sq_nonneg b))
    have hprod := mul_nonneg (Real.sqrt_nonneg P) hb
    have hh : Real.sqrt (P + b ^ 2) ≤ Real.sqrt P + b := by
      apply (sq_le_sq₀ (Real.sqrt_nonneg _) (add_nonneg (Real.sqrt_nonneg _) hb)).mp
      nlinarith only [hsq0, hsq1, hprod]
    linarith only [hh]

variable [T2Space M] [I.Boundaryless]

/-- The actual length is jointly continuous for every regularization,
including zero. -/
theorem regularizedGradientLength_continuousOn
    (g : ℝ → SmoothRiemannianMetric I M) (u : ℝ → M → ℝ)
    {D : Set ℝ} (hg : RicciFlow.Geometry.Metric.Family.LocallySmoothOn g D)
    (hu : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞
      (Function.uncurry u) (D ×ˢ (univ : Set M))) (b : ℝ) :
    ContinuousOn (Function.uncurry (regularizedGradientLength g u b)) (D ×ˢ univ) := by
  have hq := contMDiffOn_gradient_energy_of_joint_metric_within_normed g hg.contMDiffOn hu
  apply (hq.continuousOn.add (continuousOn_const (c := b ^ 2))).sqrt.congr
  intro p _hp
  rfl

/-- A positive regularization is jointly smooth on the original time set. -/
theorem regularizedGradientLength_contMDiffOn
    (g : ℝ → SmoothRiemannianMetric I M) (u : ℝ → M → ℝ)
    {D : Set ℝ} (hg : RicciFlow.Geometry.Metric.Family.LocallySmoothOn g D)
    (hu : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞
      (Function.uncurry u) (D ×ˢ (univ : Set M))) {b : ℝ} (hb : 0 < b) :
    ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞
      (Function.uncurry (regularizedGradientLength g u b)) (D ×ˢ univ) := by
  exact sqrt_gradient_energy_contMDiffOn_family g hg.contMDiffOn hu (sq_pos_of_pos hb)

omit [I.Boundaryless] in
/-- The prefix-one Hessian-pair source vanishes identically. -/
theorem orderedDifferentialPairSum_one_eq_zero
    (g : ℝ → SmoothRiemannianMetric I M) (u : ℝ → M → ℝ) (t : ℝ) (x : M) :
    orderedDifferentialPairSum g (fun _ : Fin 1 => u) t x = 0 := by
  classical
  have hempty : (Finset.univ : Finset (Fin 1 × Fin 1)).filter
      (fun p => p.1 < p.2) = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro p hp
    have hlt := (Finset.mem_filter.mp hp).2
    exact (lt_irrefl p.1) ((Subsingleton.elim p.2 p.1) ▸ hlt)
  simp only [orderedDifferentialPairSum, hempty, Finset.sum_empty, Finset.sum_const_zero]

/-- Actual Ricci flow and a caloric coordinate imply the nonpositive heat
residual of its regularized length, including both closed time faces. -/
theorem regularizedGradientLength_heat_nonpos
    (g : ℝ → SmoothRiemannianMetric I M) (u : ℝ → M → ℝ)
    (c d : ℝ) (hcd : c < d)
    (hg : RicciFlow.Geometry.Flow.IsRicciFlowOn g (Icc c d))
    (hu : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞
      (Function.uncurry u) (Icc c d ×ˢ (univ : Set M)))
    (hheat : ∀ t, t ∈ Icc c d → ∀ x : M,
      HasDerivWithinAt (fun r => u r x)
        (laplacian (LeviCivita (g t)) (g t) (u t) x) (Icc c d) t)
    {b : ℝ} (hb : 0 < b) (t : ℝ) (ht : t ∈ Icc c d) (x : M) :
    derivWithin (fun r => regularizedGradientLength g u b r x) (Icc c d) t -
      laplacian (LeviCivita (g t)) (g t) (regularizedGradientLength g u b t) x ≤ 0 := by
  have hh := regularized_orderedDifferentialTensor_heat_le_pairSum g
    (fun _ : Fin 1 => u) c d hcd hg (fun _ => hu) (fun _ => hheat) x t ht
    (sq_pos_of_pos hb)
  have hraw : (-2 : ℝ) • (tensor0SSpaceFiberContinuousLinearEquiv (I := I) 1 x).symm
      (orderedDifferentialPairSum g (fun _ : Fin 1 => u) t x).toContinuousMultilinearMap = 0 := by
    rw [orderedDifferentialPairSum_one_eq_zero]
    change (-2 : ℝ) • (tensor0SSpaceFiberContinuousLinearEquiv (I := I) 1 x).symm 0 = 0
    rw [map_zero, smul_zero]
  rw [hraw, (normSq0S_eq_zero_iff (g t) x 1 0).mpr rfl] at hh
  simp only [show ((1 : ℕ).factorial : ℝ) = 1 by norm_num, div_one,
    normSq_orderedDifferentialTensor_one_eq_normGradSq, Real.sqrt_zero] at hh
  exact hh
end RicciFlow.Geometry.Operator
