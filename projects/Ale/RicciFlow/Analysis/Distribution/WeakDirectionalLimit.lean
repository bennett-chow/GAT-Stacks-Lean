/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.MeasureTheory.Integral.LocallyUniformTest
import RicciFlow.MeasureTheory.Integral.CompactTest
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Const
import Mathlib.Topology.MetricSpace.Algebra
import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-! # Locally uniform limits of weak directional equations

The compact support of each test function supplies the required integral
control. Neither classical derivatives nor individual weak derivatives of
the limiting coefficients are assumed.
-/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology ContDiff
namespace MeasureTheory
variable {P F : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [MeasurableSpace P] [BorelSpace P] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {μ : Measure P} [IsLocallyFiniteMeasure μ]

/-- A weak difference of two directional derivatives passes to a locally
uniform limit of the coefficients and source. The source may be nonlinear
in the coefficients; only its actual locally uniform convergence is needed. -/
theorem weak_directional_difference_of_locally_uniform_limit
    {U : Set P} {f g h : ℕ → P → F} {fLim gLim hLim : P → F}
    (hf : ∀ n, ContinuousOn (f n) U) (hg : ∀ n, ContinuousOn (g n) U)
    (hh : ∀ n, ContinuousOn (h n) U)
    (hflim : TendstoLocallyUniformlyOn f fLim atTop U)
    (hglim : TendstoLocallyUniformlyOn g gLim atTop U)
    (hhlim : TendstoLocallyUniformlyOn h hLim atTop U)
    (u v : P)
    (hweak : ∀ n, ∀ φ : P → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ U →
      (∫ y, (fderiv ℝ φ y u) • f n y - (fderiv ℝ φ y v) • g n y ∂μ) =
        -∫ y, φ y • h n y ∂μ) :
    ∀ φ : P → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ U →
      (∫ y, (fderiv ℝ φ y u) • fLim y - (fderiv ℝ φ y v) • gLim y ∂μ) =
        -∫ y, φ y • hLim y ∂μ := by
  intro φ hφ hc hs
  have hdu : Continuous (fun y => fderiv ℝ φ y u) :=
    (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hdv : Continuous (fun y => fderiv ℝ φ y v) :=
    (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hsu : tsupport (fun y => fderiv ℝ φ y u) ⊆ U :=
    (tsupport_fderiv_apply_subset ℝ (f := φ) u).trans hs
  have hsv : tsupport (fun y => fderiv ℝ φ y v) ⊆ U :=
    (tsupport_fderiv_apply_subset ℝ (f := φ) v).trans hs
  have hu := hflim.tendsto_integral_test_smul hf hdu (hc.fderiv_apply ℝ u) hsu (μ := μ)
  have hv := hglim.tendsto_integral_test_smul hg hdv (hc.fderiv_apply ℝ v) hsv (μ := μ)
  have hw := (hhlim.tendsto_integral_test_smul hh hφ.continuous hc hs (μ := μ)).neg
  have hleft := hu.sub hv
  have hintf (n) := (hf n).integrable_smul_of_hasCompactSupport
    hdu (hc.fderiv_apply ℝ u) hsu (μ := μ)
  have hintg (n) := (hg n).integrable_smul_of_hasCompactSupport
    hdv (hc.fderiv_apply ℝ v) hsv (μ := μ)
  have hfc := hflim.continuousOn (Eventually.of_forall hf).frequently
  have hgc := hglim.continuousOn (Eventually.of_forall hg).frequently
  rw [integral_sub (hfc.integrable_smul_of_hasCompactSupport hdu (hc.fderiv_apply ℝ u) hsu)
    (hgc.integrable_smul_of_hasCompactSupport hdv (hc.fderiv_apply ℝ v) hsv)]
  apply tendsto_nhds_unique hleft
  exact hw.congr fun n => by
    rw [← integral_sub (hintf n) (hintg n), hweak n φ hφ hc hs]

end MeasureTheory
