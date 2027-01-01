/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Calculus.FlowExhaustion
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.ScalarDichotomy
import DifferentialGeometry.Geometry.Operator.WithBoundary.GradientGlobalSection
import DifferentialGeometry.Bundle.FiberBundleHausdorff
import DifferentialGeometry.Analysis.ODE.LinearGrowthComplete
import DifferentialGeometry.Analysis.ODE.Flow.CompactSupport

/-! # Properness of the unnormalized potential from cylindrical curvature limits

The qualitative part of Bamler–Chow–Deng–Ma–Zhang, Lemma 3.14, suffices for
the raw source contract. We use Hamilton's scalar equation to show that scalar
curvature decreases along the forward potential gradient off a compact set.
A backward orbit staying outside that compact set would stay in a positive
scalar superlevel and its potential would decrease without bound.
-/

noncomputable section
open Bundle Filter Set Manifold
open scoped Topology ContDiff Manifold
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Analysis DifferentialGeometry.Analysis.ODE
namespace BryantBlueprint.SmoothCylindricalModel
local notation "I₄" => 𝓘(ℝ, Euc 4)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (Euc 4) M] [IsManifold I₄ ∞ M]
  [T3Space M] [SigmaCompactSpace M] {g : SmoothRiemannianMetric I₄ M} {f : C^∞⟮I₄, M; ℝ⟯}

/-- A smooth steady source with the spatial
curvature limits of the round cylinder has a proper potential tending to
positive infinity on its original scale. -/
theorem raw_of_cylindrical_curvature (H : SmoothCylindricalModel g f)
    (hR : Tendsto (metricScalarAt g) (cocompact M) (𝓝 0))
    (hlap : Tendsto (fun x => ΔG g ⟨metricScalarAt g, metricScalar_smooth g⟩ x /
      metricScalarAt g x ^ 2) (cocompact M) (𝓝 0))
    (hric : Tendsto (fun x => normSq0S g x 2 (metricRicciAt g x) / metricScalarAt g x ^ 2)
      (cocompact M) (𝓝 (1 / 3 : ℝ))) :
    (∀ᶠ x in cocompact M, 0 < metricScalarAt g x) ∧ Tendsto (f : M → ℝ) (cocompact M) atTop := by
  let _ := H.connected
  let R : C^∞⟮I₄, M; ℝ⟯ := ⟨metricScalarAt g, metricScalar_smooth g⟩
  let _ := H.noncompact
  obtain ⟨q, hqratio⟩ := (hric.eventually (lt_mem_nhds (by norm_num : (0 : ℝ) < 1/3))).exists
  have hq : 0 < metricScalarAt g q := (H.scalar_nonneg q).lt_of_ne' (fun hz => by
    simp only [hz, zero_pow (by decide : 2 ≠ 0), div_zero, lt_self_iff_false] at hqratio)
  have hpos (x : M) : 0 < R x := H.scalar_positive_of_positive_at hq x
  obtain ⟨C, _, he, hb⟩ := H.exists_energy_and_gradient_bound
  have hc : 0 < C := (he q) ▸ add_pos_of_pos_of_nonneg hq (normGradSqFun_nonneg g f q)
  let V := gradFun g f
  have hV := WithBoundary.gradFun_contMDiff_total g f.contMDiff
  have hcomplete := exists_globalIntegralCurve_of_linearGrowth g H.complete V hV q
    (Real.sqrt_nonneg C) (fun x => by
      have hle := Real.sqrt_le_sqrt (hb x)
      change √(normGradSqFun g f x) ≤ _
      exact hle.trans (le_mul_of_one_le_right (Real.sqrt_nonneg C)
        (by linarith [show 0 ≤ (riemannianEDistOf g q x).toReal from ENNReal.toReal_nonneg])))
  let Φ := fun t x => curveAt V hcomplete x t
  have hsum := hlap.add ((tendsto_const_nhds (x := (2 : ℝ))).mul hric)
  have hsgn := hsum.eventually (lt_mem_nhds (by norm_num : (0 : ℝ) < 0 + 2 * (1/3)))
  obtain ⟨K, hK, hk⟩ := mem_cocompact.mp
    ((hR.eventually_lt_const (half_pos hc)).and hsgn)
  refine ⟨Eventually.of_forall hpos, tendsto_potential_of_flow M Φ
    (contMDiff_curveAt V hV hcomplete).continuous (curveAt_zero V hcomplete)
    (fun s t x => curveAt_add V (hV.of_le (by simp)) hcomplete x s t)
    f R f.contMDiff.continuous R.contMDiff.continuous hpos hR hK (half_pos hc) ?_⟩
  intro x t hxt
  let y := Φ t x
  have hy := hk hxt
  have hr : R y < C / 2 := hy.1
  have ht : 0 < ΔG g R y / R y ^ 2 + 2 * (normSq0S g y 2 (metricRicciAt g y) / R y ^ 2) := hy.2
  have hdφ (u : C^∞⟮I₄, M; ℝ⟯) := hasDerivAt_df_comp_integralCurve u u.contMDiff V
    (curveAt_integralCurve V hcomplete x) t
  refine ⟨⟨_, ?_, hdφ f⟩, ⟨_, ?_, hdφ R⟩⟩
  · change C / 2 ≤ mfderiv I₄ 𝓘(ℝ) f y (gradFun g f y)
    have h := inner_gradFun g f y (gradFun g f y)
    change normGradSqFun g f y = _ at h
    have henergy : R y + normGradSqFun g f y = C := he y
    rw [← h]
    linarith
  · have h := gradientRicciSoliton_weightedLaplacian_scalar H.steady y
    change weightedLaplacian g (-f) R y = _ at h
    rw [weightedLaplacian_apply, show gradFun g (⇑(-f)) y = -gradFun g f y from
      Connection.gradFun_neg g (f.contMDiff.mdifferentiable (by simp) y), map_neg, neg_apply,
      sub_neg_eq_add, g.symm y (gradFun g f y) (gradFun g R y), inner_gradFun] at h
    have hsumpos : 0 < ΔG g R y + 2 * normSq0S g y 2 (metricRicciAt g y) := by
      rw [← mul_div_assoc, ← add_div] at ht
      exact (div_pos_iff_of_pos_right (sq_pos_of_pos (hpos y))).mp ht
    change mvfderiv I₄ R y (gradFun g f y) ≤ (0 : ℝ)
    change ΔG g R y + mvfderiv I₄ R y (gradFun g f y) = _ at h
    linarith only [h, hsumpos]

end BryantBlueprint.SmoothCylindricalModel
