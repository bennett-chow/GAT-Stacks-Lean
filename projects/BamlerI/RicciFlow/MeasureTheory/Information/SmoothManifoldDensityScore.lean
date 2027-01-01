/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.MeasureTheory.Information.ManifoldDensityScore
import RicciFlow.Analysis.IntegralKernel.ManifoldSmoothing
import DifferentialGeometry.Bundle.PartialMfderiv.Regularity

/-!
# Intrinsic smooth density-score calculus

Joint manifold regularity supplies every coordinate hypothesis used by the
first-order density-score engine. A jointly smooth positive kernel smooths
continuous tests, and its actual logarithmic score is smooth in the sample.
Normalization is differentiated to obtain centering; it is not an assumed law
of an auxiliary score. No heat equation, Fisher bound or kernel existence is
asserted by this generic density calculus.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Set Filter MeasureTheory
open scoped Topology Manifold ContDiff

variable {E H M F G N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  [TopologicalSpace N] [ChartedSpace G N] [IsManifold J ∞ N]


namespace MeasureTheory

private theorem density_chart_regularities (k : M → N → ℝ)
    (hk : ContMDiff (I.prod J) 𝓘(ℝ, ℝ) 1 (Function.uncurry k)) (p : M) :
    ContinuousOn (fun z : E × N => k ((extChartAt I p).symm z.1) z.2)
      ((extChartAt I p).target ×ˢ univ) ∧
    ContinuousOn (fun z : E × N =>
      fderiv ℝ (fun w => k ((extChartAt I p).symm w) z.2) z.1)
      ((extChartAt I p).target ×ˢ univ) ∧
    ∀ z ∈ (extChartAt I p).target, ∀ y,
      DifferentiableAt ℝ (fun w => k ((extChartAt I p).symm w) y) z := by
  have hc : ContMDiffOn ((𝓘(ℝ, E)).prod J) 𝓘(ℝ, ℝ) 1
      (fun z : E × N => k ((extChartAt I p).symm z.1) z.2)
      ((extChartAt I p).target ×ˢ univ) := by
    exact hk.comp_contMDiffOn (((contMDiffOn_extChartAt_symm p).comp contMDiffOn_fst
      (fun _ hz => hz.1)).prodMk contMDiffOn_snd)
  refine ⟨hc.continuousOn, ?_, ?_⟩
  · intro z hz
    have ha := hc.contMDiffAt ((isOpen_extChartAt_target p).prod isOpen_univ |>.mem_nhds hz)
    exact (ha.fderiv_fst (m := 0) (by norm_num)).continuousAt.continuousWithinAt
  · intro z hz y
    have hs : ContMDiff I 𝓘(ℝ, ℝ) 1 (fun x => k x y) :=
      hk.comp (contMDiff_id.prodMk contMDiff_const)
    exact ((hs.comp_contMDiffOn (contMDiffOn_extChartAt_symm p)).contDiffOn.contDiffAt
      ((isOpen_extChartAt_target p).mem_nhds hz)).differentiableAt (by norm_num)

omit [I.Boundaryless] in
/-- A fixed pole and tangent vector give a smooth actual logarithmic score
on the sample manifold. No compactness or normalization is needed. -/
theorem contMDiff_manifoldDensityScore (k : M → N → ℝ)
    (hk : ContMDiff (I.prod J) 𝓘(ℝ, ℝ) ∞ (Function.uncurry k))
    (hpos : ∀ x y, 0 < k x y) (p : M) (v : TangentSpace I p) :
    ContMDiff J 𝓘(ℝ, ℝ) ∞ (manifoldDensityScore I k p v) := by
  have hlog : ContMDiff (J.prod I) 𝓘(ℝ, ℝ) ∞
      (Function.uncurry (fun y x => Real.log (k x y))) := by
    intro z
    exact (Real.contDiffAt_log.mpr (hpos z.2 z.1).ne').comp_contMDiffAt
      (f := fun q : N × M => k q.2 q.1) (x := z)
      ((hk.comp (contMDiff_snd.prodMk contMDiff_fst)).contMDiffAt)
  have h := hlog.tangentMap_const_apply p v (m := ∞) (by simp)
  have hh := (contMDiff_tangentBundleModelSpaceHomeomorph (I := 𝓘(ℝ, ℝ)) (n := ∞)).comp h
  convert! (contDiff_snd.contMDiff.comp hh) using 1

variable [CompactSpace N] [T2Space N] [SecondCountableTopology N]
  [MeasurableSpace N] [BorelSpace N]

/-- The actual expectation under a smooth positive density is smooth for every
continuous test, using the fixed reference measure and its actual density. -/
theorem contMDiff_integral_manifold_density (μ : Measure N) [IsFiniteMeasure μ]
    (k : M → N → ℝ) (hk : ContMDiff (I.prod J) 𝓘(ℝ, ℝ) ∞ (Function.uncurry k))
    (hpos : ∀ x y, 0 < k x y) (φ : N → ℝ) (hφ : Continuous φ) :
    ContMDiff I 𝓘(ℝ, ℝ) ∞
      (fun x => ∫ y, φ y ∂μ.withDensity (fun y => ENNReal.ofReal (k x y))) := by
  have h := hk.integral_smul_continuous μ (Function.uncurry k) φ hφ
  convert! h using 1
  ext x
  have hc : Continuous (k x) :=
    hk.continuous.comp (continuous_const.prodMk continuous_id)
  rw [integral_withDensity_eq_integral_toReal_smul hc.measurable.ennreal_ofReal (by simp)]
  apply integral_congr_ae
  filter_upwards with y
  simp only [ENNReal.toReal_ofReal (hpos x y).le, smul_eq_mul,
    Function.uncurry_apply_pair, mul_comm]

/-- Intrinsic C1 regularity gives genuine differentiability of the actual
expectation; no output derivative or normalization is assumed. -/
theorem mdifferentiableAt_integral_manifold_density_of_contMDiff
    (μ : Measure N) [IsFiniteMeasure μ] (k : M → N → ℝ)
    (hk : ContMDiff (I.prod J) 𝓘(ℝ, ℝ) 1 (Function.uncurry k))
    (hpos : ∀ x y, 0 < k x y) (φ : N → ℝ) (hφ : Continuous φ) (p : M) :
    MDifferentiableAt I 𝓘(ℝ, ℝ)
      (fun x => ∫ y, φ y ∂μ.withDensity (fun y => ENNReal.ofReal (k x y))) p := by
  obtain ⟨hc, hD, hd⟩ := density_chart_regularities k hk p
  exact mdifferentiableAt_integral_manifold_density μ k p hc hD hd hpos φ hφ

/-- Intrinsic joint C1 regularity and normalization center the actual manifold score. -/
theorem integral_manifoldDensityScore_eq_zero_of_contMDiff
    (μ : Measure N) [IsFiniteMeasure μ] (k : M → N → ℝ)
    (hk : ContMDiff (I.prod J) 𝓘(ℝ, ℝ) 1 (Function.uncurry k))
    (hpos : ∀ x y, 0 < k x y) (hnorm : ∀ x, (∫ y, k x y ∂μ) = 1)
    (p : M) (v : TangentSpace I p) :
    (∫ y, manifoldDensityScore I k p v y
      ∂μ.withDensity (fun y => ENNReal.ofReal (k p y))) = 0 := by
  obtain ⟨hc, hD, hd⟩ := density_chart_regularities k hk p
  exact integral_manifoldDensityScore_eq_zero μ k p hc hD hd hpos hnorm v

/-- The covariance derivative of a fixed-test expectation follows from intrinsic
joint C1 regularity of the normalized density. -/
theorem manifold_density_integral_directional_eq_covariance_of_contMDiff
    (μ : Measure N) [IsFiniteMeasure μ] (k : M → N → ℝ)
    (hk : ContMDiff (I.prod J) 𝓘(ℝ, ℝ) 1 (Function.uncurry k))
    (hpos : ∀ x y, 0 < k x y) (hnorm : ∀ x, (∫ y, k x y ∂μ) = 1)
    (φ : N → ℝ) (hφ : Continuous φ) (p : M) (v : TangentSpace I p) :
    mfderiv I 𝓘(ℝ, ℝ)
      (fun x => ∫ y, φ y ∂μ.withDensity (fun y => ENNReal.ofReal (k x y))) p v =
      ∫ y, (φ y - ∫ y, φ y ∂μ.withDensity (fun y => ENNReal.ofReal (k p y))) *
        manifoldDensityScore I k p v y
          ∂μ.withDensity (fun y => ENNReal.ofReal (k p y)) := by
  obtain ⟨hc, hD, hd⟩ := density_chart_regularities k hk p
  exact manifold_density_integral_directional_eq_covariance μ k p hc hD hd hpos hnorm φ hφ v

/-- Freezing the actual score before varying the pole makes the expectation's
actual tangent derivative equal to the score's second moment. -/
theorem manifold_density_frozen_score_derivative_of_contMDiff
    (μ : Measure N) [IsFiniteMeasure μ] (k : M → N → ℝ)
    (hk : ContMDiff (I.prod J) 𝓘(ℝ, ℝ) 1 (Function.uncurry k))
    (hpos : ∀ x y, 0 < k x y) (hnorm : ∀ x, (∫ y, k x y ∂μ) = 1)
    (p : M) (v : TangentSpace I p) :
    mfderiv I 𝓘(ℝ, ℝ) (fun x => ∫ y, manifoldDensityScore I k p v y
      ∂μ.withDensity (fun y => ENNReal.ofReal (k x y))) p v =
        ∫ y, (manifoldDensityScore I k p v y)^2
          ∂μ.withDensity (fun y => ENNReal.ofReal (k p y)) := by
  obtain ⟨hc, hD, hd⟩ := density_chart_regularities k hk p
  exact manifold_density_frozen_score_derivative μ k p hc hD hd hpos hnorm v

end MeasureTheory
