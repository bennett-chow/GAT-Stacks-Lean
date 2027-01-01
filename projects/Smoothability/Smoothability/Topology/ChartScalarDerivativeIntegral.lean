/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.ChartScalarZeroExtension
public import TauCeti.Analysis.Calculus.FDeriv.Integral
public import TauCeti.Geometry.Manifold.ExtChartAt
public import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-! # The integral of a compactly chart-supported scalar derivative -/
public section
noncomputable section
open Set Filter MeasureTheory
open scoped Manifold ContDiff Topology
namespace Smoothability

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ F H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [BoundarylessManifold I M]

/-- The ordinary directional derivative of the original scalar pullback has
zero integral over the actual chart target, with any additive Haar measure. -/
theorem setIntegral_fderiv_chart_eq_zero (a : M) (f : M → ℝ)
    (hf : ContMDiffOn I 𝓘(ℝ) 1 f (extChartAt I a).source)
    (hc : HasCompactSupport f) (hs : tsupport f ⊆ (extChartAt I a).source)
    (μ : Measure F) [μ.IsAddHaarMeasure] (v : F) :
    (∫ y in (extChartAt I a).target,
      fderiv ℝ (f ∘ (extChartAt I a).symm) y v ∂μ) = 0 := by
  let χ := extChartAt I a
  let q := χ.target.indicator (f ∘ χ.symm)
  obtain ⟨hq, hqc⟩ := contDiff_hasCompactSupport_chart_zeroExtension a f hf hc hs
  have hDi : Integrable (fun y => fderiv ℝ q y v) μ :=
    ((hq.continuous_fderiv_apply one_ne_zero).comp
      (continuous_id.prodMk continuous_const)).integrable_of_hasCompactSupport
        (hqc.fderiv_apply ℝ v)
  have hz : (∫ y, fderiv ℝ q y v ∂μ) = 0 :=
    TauCeti.integral_apply_eq_zero_of_hasFDerivAt_off_countable
      (s := ∅) (countable_empty) hq.continuous hqc
      (fun y _ => (hq.differentiable one_ne_zero y).hasFDerivAt) v hDi
  calc
    (∫ y in χ.target, fderiv ℝ (f ∘ χ.symm) y v ∂μ) =
        ∫ y in χ.target, fderiv ℝ q y v ∂μ := by
      apply setIntegral_congr_fun (TauCeti.measurableSet_extChartAt_target a)
      intro y hy
      exact congrArg (fun L : F →L[ℝ] ℝ => L v)
        (chart_zeroExtension_eventuallyEq a f hy).fderiv_eq.symm
    _ = ∫ y, fderiv ℝ q y v ∂μ := by
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro y hy
      have hnot : y ∉ tsupport q := by
        intro h
        obtain ⟨x, hx, rfl⟩ := tsupport_chart_zeroExtension_subset a f hc hs h
        exact hy (χ.map_source (hs hx))
      rw [fderiv_of_notMem_tsupport ℝ hnot, zero_apply]
    _ = 0 := hz

end Smoothability
