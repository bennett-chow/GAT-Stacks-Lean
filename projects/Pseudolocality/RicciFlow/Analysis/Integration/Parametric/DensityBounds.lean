/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import DifferentialGeometry.Analysis.Integration.Measure.Parametric.Defs
import DifferentialGeometry.Geometry.Comparison.Volume.JacobianBounds
import DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.NormDiamond
import DifferentialGeometry.Geometry.Metric.PointwiseInner.Bounds
import Mathlib.Analysis.InnerProductSpace.GramMatrix

/-! # Uniform parametric volume density from two-sided metric bounds -/
set_option autoImplicit false
noncomputable section
open Set Bundle Manifold Matrix
open scoped Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.VolumeComparison
open DifferentialGeometry.Tensor.Coordinates
namespace RicciFlow.Analysis.Integration
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable [RiemannianBundle (fun x : M => TangentSpace I x)]

/-- The fixed model basis only changes the uniform constants. Two-sided pullback
metric bounds force uniformly positive and finite actual parametric density. -/
theorem exists_uniform_paramDensity_bounds_of_metric_bounds
    (g : SmoothRiemannianMetric I M) (hg : IsMetricNorm g) :
    ∃ m C : ℝ, 0 < m ∧ 0 < C ∧ ∀ (f : E → M) (z : E),
      (∀ v : E, (1 / 2 : ℝ) * ‖v‖ ^ 2 ≤
        g.inner (f z) (mfderiv 𝓘(ℝ, E) I f z v) (mfderiv 𝓘(ℝ, E) I f z v) ∧
        g.inner (f z) (mfderiv 𝓘(ℝ, E) I f z v) (mfderiv 𝓘(ℝ, E) I f z v) ≤
          2 * ‖v‖ ^ 2) → m ≤ paramDensity g f z ∧ paramDensity g f z ≤ C := by
  classical
  let e := toEuclidean (E := E)
  let A : ℝ := max ‖e.toContinuousLinearMap‖ 1
  let D : ℝ := max ‖e.symm.toContinuousLinearMap‖ 1
  let a : ℝ := (1 / 2 : ℝ) / A ^ 2
  let Q : ℝ := 2 * D ^ 2
  have hA : 0 < A := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hD : 0 < D := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have ha : 0 < a := div_pos (by norm_num) (sq_pos_of_pos hA)
  refine ⟨Real.sqrt (a ^ Module.finrank ℝ E),
    Real.sqrt (((Module.finrank ℝ E).factorial : ℝ) * Q ^ Module.finrank ℝ E) + 1,
    Real.sqrt_pos.mpr (pow_pos ha _), by positivity, ?_⟩
  intro f z hb
  let T : E →L[ℝ] TangentSpace I (f z) := mfderiv 𝓘(ℝ, E) I f z
  let b := chartModelBasis E
  have hgram : paramGramMatrix g f z = Matrix.gram ℝ (fun i => T (b i)) := by
    ext i j
    exact (hg.inner_eq (f z) _ _).symm
  have hps : (paramGramMatrix g f z).PosSemidef := by
    rw [hgram]
    exact Matrix.posSemidef_gram ℝ _
  have hsum (v : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) :
      ∑ i, v i • b i = e.symm v := by
    have hv : ∑ i, v i • EuclideanSpace.single i (1 : ℝ) = v := by
      simpa only [EuclideanSpace.basisFun_apply, EuclideanSpace.basisFun_repr] using
        (EuclideanSpace.basisFun (Fin (Module.finrank ℝ E)) ℝ).sum_repr v
    simp only [b, chartModelBasis_apply, ← map_smul, ← map_sum]
    exact congrArg e.symm hv
  have hray (v : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) (hv : ‖v‖ = 1) :
      a ≤ RCLike.re (dotProduct (star ⇑v) (Matrix.mulVec (paramGramMatrix g f z) ⇑v)) := by
    rw [hgram, Matrix.star_dotProduct_gram_mulVec]
    have hlin : (∑ i, v i • T (b i)) = T (e.symm v) := by
      rw [← hsum]
      simp only [map_sum, map_smul]
    rw [hlin]
    change a ≤ inner ℝ (T (e.symm v)) (T (e.symm v))
    rw [hg.inner_eq]
    have hn : 1 ≤ A * ‖e.symm v‖ := by
      calc
        1 = ‖e (e.symm v)‖ := by rw [e.apply_symm_apply, hv]
        _ ≤ ‖e.toContinuousLinearMap‖ * ‖e.symm v‖ := e.toContinuousLinearMap.le_opNorm _
        _ ≤ A * ‖e.symm v‖ :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)
    have hs : 1 ≤ A ^ 2 * ‖e.symm v‖ ^ 2 := by nlinarith [sq_nonneg (A * ‖e.symm v‖ - 1)]
    have hlow : a ≤ (1 / 2 : ℝ) * ‖e.symm v‖ ^ 2 := by
      apply (div_le_iff₀ (sq_pos_of_pos hA)).mpr
      nlinarith
    exact hlow.trans (hb (e.symm v)).1
  have hbNorm (i : Fin (Module.finrank ℝ E)) : ‖b i‖ ≤ D := by
    rw [show b i = e.symm (EuclideanSpace.single i (1 : ℝ)) from chartModelBasis_apply i]
    calc
      _ ≤ ‖e.symm.toContinuousLinearMap‖ * ‖EuclideanSpace.single i (1 : ℝ)‖ :=
        e.symm.toContinuousLinearMap.le_opNorm _
      _ ≤ D := by simp only [PiLp.norm_single, norm_one, mul_one]; exact le_max_left _ _
  have hdiag (i : Fin (Module.finrank ℝ E)) : g.inner (f z) (T (b i)) (T (b i)) ≤ Q :=
    (hb (b i)).2.trans (mul_le_mul_of_nonneg_left
      ((sq_le_sq₀ (norm_nonneg _) hD.le).2 (hbNorm i)) (by norm_num))
  have hentry (i j : Fin (Module.finrank ℝ E)) : |paramGramMatrix g f z i j| ≤ Q := by
    have hcs := g.metric_inner_cauchy_schwarz_sq (f z) (T (b i)) (T (b j))
    have hmul := mul_le_mul (hdiag i) (hdiag j)
      (metric_inner_self_nonneg g _ _) (by dsimp only [Q]; positivity)
    have hq : 0 ≤ Q := by dsimp only [Q]; positivity
    change |g.inner (f z) (T (b i)) (T (b j))| ≤ Q
    apply (sq_le_sq₀ (abs_nonneg _) hq).mp
    rw [sq_abs]
    nlinarith [hcs.trans hmul]
  constructor
  · simpa only [Fintype.card_fin, paramDensity] using
      sqrt_pow_le_sqrt_det_of_rayleigh hps ha.le hray
  · have hh := sqrt_det_le_of_entry_bound hps.det_nonneg hentry
    simp only [Fintype.card_fin] at hh
    exact hh.trans (le_add_of_nonneg_right (by norm_num : (0 : ℝ) ≤ 1))

end RicciFlow.Analysis.Integration
