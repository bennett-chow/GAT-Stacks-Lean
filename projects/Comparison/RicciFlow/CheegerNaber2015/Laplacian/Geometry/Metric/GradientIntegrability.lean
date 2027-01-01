/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import DifferentialGeometry.Geometry.Operator.Gradient.ChartPairing
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Probability.ConditionalProbability

/-! Local regularity and integrability of actual gradient pairings. -/
noncomputable section
namespace DifferentialGeometry
open Bundle Manifold MeasureTheory Filter Set
open Geometry.Operator Tensor.Coordinates
open scoped Manifold ContDiff Topology ProbabilityTheory
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- The metric pairing of gradients of two locally C¹ functions is continuous. -/
theorem continuousAt_inner_gradFun (g : SmoothRiemannianMetric I M)
    {f h : M → ℝ} {x : M}
    (hf : ContMDiffAt I 𝓘(ℝ, ℝ) 1 f x) (hh : ContMDiffAt I 𝓘(ℝ, ℝ) 1 h x) :
    ContinuousAt (fun y => g.inner y (gradFun g f y) (gradFun g h y)) x := by
  have hderiv {u : M → ℝ} (hu : ContMDiffAt I 𝓘(ℝ, ℝ) 1 u x) :
      ContinuousAt (fun y => fderiv ℝ (scalarOnE (I := I) x u) (extChartAt I x y)) x := by
    have hc : ContDiffAt ℝ 1 (scalarOnE (I := I) x u) (extChartAt I x x) := by
      unfold Tensor.Coordinates.scalarOnE
      simpa only [contMDiffWithinAt_iff_contDiffWithinAt, I.range_eq_univ,
        contDiffWithinAt_univ, scalarOnE, Function.comp_def] using (contMDiffAt_iff_source.mp hu)
    exact (hc.continuousAt_fderiv (by norm_num)).comp (continuousAt_extChartAt x)
  have hcoeff (i j : Fin (Module.finrank ℝ E)) :
      ContinuousAt (fun y => chartInvGramMatrix g x y i j) x := by
    have hb : x ∈ (trivializationAt E (TangentSpace I) x).baseSet := by
      rw [trivializationAt_baseSet_eq_chartAt_source]
      exact mem_chart_source H x
    have hn : (trivializationAt E (TangentSpace I) x).baseSet ∈ 𝓝 x := by
      rw [trivializationAt_baseSet_eq_chartAt_source]
      exact (chartAt H x).open_source.mem_nhds (mem_chart_source H x)
    exact ((chartInvGramMatrix_entry_contMDiffOn g x i j).continuousOn x hb).continuousAt hn
  have hs : ContinuousAt (fun y =>
      ∑ i, ∑ j, chartInvGramMatrix g x y i j *
        fderiv ℝ (scalarOnE (I := I) x f) (extChartAt I x y) (chartModelBasis E j) *
        fderiv ℝ (scalarOnE (I := I) x h) (extChartAt I x y) (chartModelBasis E i)) x := by
    exact tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ =>
      ((hcoeff i j).mul ((hderiv hf).clm_apply continuousAt_const)).mul
        ((hderiv hh).clm_apply continuousAt_const)
  apply hs.congr_of_eventuallyEq
  have hfe : ∀ᶠ y in 𝓝 x, MDifferentiableAt I 𝓘(ℝ, ℝ) f y :=
    ((contMDiffAt_iff_contMDiffAt_nhds (n := 1) (by decide)).mp hf).mono
      fun _ hy => hy.mdifferentiableAt (by norm_num)
  have hhe : ∀ᶠ y in 𝓝 x, MDifferentiableAt I 𝓘(ℝ, ℝ) h y :=
    ((contMDiffAt_iff_contMDiffAt_nhds (n := 1) (by decide)).mp hh).mono
      fun _ hy => hy.mdifferentiableAt (by norm_num)
  filter_upwards [hfe, hhe, (chartAt H x).open_source.mem_nhds (mem_chart_source H x)]
    with y hfy hhy hy
  exact (inner_gradientFun_eq_chartGradientBilin g x hfy hhy hy).trans
    (chartGradientBilin_apply g x y _ _)

variable [MeasurableSpace M] [OpensMeasurableSpace M] {μ : Measure M}

/-- Local C¹ regularity gives integrable gradient pairings on subsets of a compact
buffer inside the domain, for every measure finite on compact sets. -/
theorem integrableOn_inner_gradFun_of_contMDiffOn [T2Space M] [IsFiniteMeasureOnCompacts μ]
    (g : SmoothRiemannianMetric I M) {f h : M → ℝ} {U K S : Set M}
    (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U) (hSK : S ⊆ K)
    (hf : ContMDiffOn I 𝓘(ℝ, ℝ) 1 f U) (hh : ContMDiffOn I 𝓘(ℝ, ℝ) 1 h U) :
    IntegrableOn (fun x => g.inner x (gradFun g f x) (gradFun g h x)) S μ := by
  have hc : ContinuousOn (fun x => g.inner x (gradFun g f x) (gradFun g h x)) K := by
    intro x hx
    exact (continuousAt_inner_gradFun g
      (hf.contMDiffAt (hU.mem_nhds (hKU hx)))
      (hh.contMDiffAt (hU.mem_nhds (hKU hx)))).continuousWithinAt
  exact (hc.integrableOn_compact hK).mono_set hSK

end DifferentialGeometry
