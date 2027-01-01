/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Geometry.Operator.Hessian.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-! # Actual C2,1 regularity on a physical time set

Spatial slices are C2 and their actual first/second chart derivatives are
jointly continuous. Time derivatives are taken within the given set. No mixed
time-space derivative or derivative beyond the physical endpoints is required.
Finite C2 static spatial tests and C1 time-only tests supply genuine producers.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Set Filter Bundle Manifold MeasureTheory
open scoped Manifold ContDiff Topology BigOperators
namespace DifferentialGeometry.Analysis.Parabolic
open DifferentialGeometry.Tensor.Coordinates DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.DivergenceTheorem
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M]

/-- Actual C2 spatial slices with jointly continuous first and second coordinate
jets on a time set. No time or mixed derivative of a spatial jet is required. -/
structure SpatialC2On (u : ℝ → M → ℝ) (J : Set ℝ) : Prop where
  spatial : ∀ r ∈ J, ContMDiff I 𝓘(ℝ) 2 (u r)
  first : ∀ (α : M) (i : Fin (Module.finrank ℝ E)),
    ContinuousOn (fun p : ℝ × M =>
      partialDeriv i (scalarOnE (I := I) α (u p.1)) (extChartAt I α p.2))
      (J ×ˢ (chartAt H α).source)
  second : ∀ (α : M) (i j : Fin (Module.finrank ℝ E)),
    ContinuousOn (fun p : ℝ × M =>
      chartIteratedPartialDeriv (I := I) α (u p.1) i j (extChartAt I α p.2))
      (J ×ˢ (chartAt H α).source)

/-- C2,1 regularity on the actual time set, with time derivatives taken within
that set. In particular the definition imposes no two-sided endpoint jet. -/
structure ParabolicC21On (u : ℝ → M → ℝ) (J : Set ℝ) : Prop extends SpatialC2On (I := I) u J where
  continuous : ContinuousOn (Function.uncurry u) (J ×ˢ univ)
  timeDifferentiable : ∀ x, ∀ r ∈ J, DifferentiableWithinAt ℝ (fun s => u s x) J r
  timeDerivative : ContinuousOn
    (fun p : ℝ × M => derivWithin (fun s => u s p.2) J p.1) (J ×ˢ univ)

theorem SpatialC2On.mono {u : ℝ → M → ℝ} {J U : Set ℝ}
    (hu : SpatialC2On (I := I) u J) (hUJ : U ⊆ J) : SpatialC2On (I := I) u U :=
  ⟨fun r hr => hu.spatial r (hUJ hr),
    fun α i => (hu.first α i).mono (Set.prod_mono_left hUJ),
    fun α i j => (hu.second α i j).mono (Set.prod_mono_left hUJ)⟩

theorem ParabolicC21On.differentiableAt {u : ℝ → M → ℝ} {J : Set ℝ}
    (hu : ParabolicC21On (I := I) u J) {r : ℝ} (hr : J ∈ 𝓝 r) (x : M) :
    DifferentiableAt ℝ (fun s => u s x) r :=
  (hu.timeDifferentiable x r (mem_of_mem_nhds hr)).differentiableAt hr

theorem ParabolicC21On.continuousOn_timeDerivative {u : ℝ → M → ℝ} {J : Set ℝ}
    (hu : ParabolicC21On (I := I) u J) (hJ : IsOpen J) :
    ContinuousOn (fun p : ℝ × M => deriv (fun s => u s p.2) p.1) (J ×ˢ univ) := by
  apply hu.timeDerivative.congr
  intro p hp
  exact (derivWithin_of_mem_nhds (hJ.mem_nhds hp.1)).symm

theorem ParabolicC21On.mono_of_isOpen {u : ℝ → M → ℝ} {J U : Set ℝ}
    (hu : ParabolicC21On (I := I) u J) (hU : IsOpen U) (hUJ : U ⊆ J) :
    ParabolicC21On (I := I) u U where
  toSpatialC2On := hu.toSpatialC2On.mono hUJ
  continuous := hu.continuous.mono (Set.prod_mono_left hUJ)
  timeDifferentiable := fun x r hr => (hu.timeDifferentiable x r (hUJ hr)).mono hUJ
  timeDerivative := by
    apply (hu.timeDerivative.mono (Set.prod_mono_left hUJ)).congr
    intro p hp
    dsimp only
    rw [derivWithin_of_mem_nhds (hU.mem_nhds hp.1),
      derivWithin_of_mem_nhds (Filter.mem_of_superset (hU.mem_nhds hp.1) hUJ)]
end DifferentialGeometry.Analysis.Parabolic

namespace DifferentialGeometry.Analysis.Parabolic
open DifferentialGeometry.Tensor.Coordinates DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.DivergenceTheorem
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [I.Boundaryless]

theorem SpatialC2On.const_time {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) 2 f) (J : Set ℝ) :
    SpatialC2On (I := I) (fun _ => f) J := by
  have hs (α : M) {z : E} (hz : z ∈ (extChartAt I α).target) :
      ContDiffAt ℝ 2 (scalarOnE (I := I) α f) z := by
    have hc : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ) 2 (scalarOnE (I := I) α f)
        (extChartAt I α).target :=
      hf.comp_contMDiffOn (contMDiffOn_extChartAt_symm (I := I) (n := 2) α)
    exact hc.contDiffOn.contDiffAt ((isOpen_extChartAt_target α).mem_nhds hz)
  have hfirst (α : M) (i : Fin (Module.finrank ℝ E)) {z : E}
      (hz : z ∈ (extChartAt I α).target) :
      ContDiffAt ℝ 1 (partialDeriv i (scalarOnE (I := I) α f)) z :=
    (ContinuousLinearMap.apply ℝ ℝ (chartModelBasis E i)).contDiff.contDiffAt.comp z
      ((hs α hz).fderiv_right (by decide))
  have hfirstC (α : M) (i : Fin (Module.finrank ℝ E)) :
      ContinuousOn (partialDeriv i (scalarOnE (I := I) α f)) (extChartAt I α).target :=
    fun z hz => (hfirst α i hz).continuousAt.continuousWithinAt
  have hsecondC (α : M) (i j : Fin (Module.finrank ℝ E)) :
      ContinuousOn (chartIteratedPartialDeriv (I := I) α f i j) (extChartAt I α).target := by
    intro z hz
    exact ((ContinuousLinearMap.apply ℝ ℝ (chartModelBasis E i)).contDiff.contDiffAt.comp z
      ((hfirst α j hz).fderiv_right (m := 0) (by decide))).continuousAt.continuousWithinAt
  have hmove (α : M) : ContinuousOn (fun p : ℝ × M => extChartAt I α p.2)
      (J ×ˢ (chartAt H α).source) :=
    (continuousOn_extChartAt (I := I) α).comp continuousOn_snd
      (fun _ hp => by simpa only [extChartAt_source] using hp.2)
  have hm (α : M) : MapsTo (fun p : ℝ × M => extChartAt I α p.2)
      (J ×ˢ (chartAt H α).source) (extChartAt I α).target :=
    fun p hp => (extChartAt I α).map_source (by simpa only [extChartAt_source] using hp.2)
  exact ⟨fun _ _ => hf,
    fun α i => (hfirstC α i).comp (hmove α) (hm α),
    fun α i j => (hsecondC α i j).comp (hmove α) (hm α)⟩

theorem ParabolicC21On.const_time {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) 2 f) (J : Set ℝ) :
    ParabolicC21On (I := I) (fun _ => f) J where
  toSpatialC2On := SpatialC2On.const_time hf J
  continuous := (hf.continuous.comp continuous_snd).continuousOn
  timeDifferentiable := fun _ _ _ => differentiableWithinAt_const _
  timeDerivative := by
    change ContinuousOn (fun p : ℝ × M => derivWithin (fun _ : ℝ => f p.2) J p.1)
      (J ×ˢ univ)
    simp only [derivWithin_fun_const, Pi.zero_apply]
    exact continuousOn_const
end DifferentialGeometry.Analysis.Parabolic

namespace DifferentialGeometry.Analysis.Parabolic
open DifferentialGeometry.Tensor.Coordinates DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.DivergenceTheorem
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M]

theorem SpatialC2On.time_only (c : ℝ → ℝ) (J : Set ℝ) :
    SpatialC2On (I := I) (fun r (_ : M) => c r) J where
  spatial := fun _ _ => contMDiff_const
  first := by
    intro α i
    have he : (fun p : ℝ × M =>
        partialDeriv i (scalarOnE (I := I) α (fun _ => c p.1)) (extChartAt I α p.2)) =
        fun _ => 0 := by
      funext p
      change fderiv ℝ (fun _ : E => c p.1) (extChartAt I α p.2) (chartModelBasis E i) = 0
      simp only [fderiv_const_apply, zero_apply]
    rw [he]
    exact continuousOn_const
  second := by
    intro α i j
    have he : (fun p : ℝ × M => chartIteratedPartialDeriv (I := I) α
        (fun _ => c p.1) i j (extChartAt I α p.2)) = fun _ => 0 := by
      funext p
      change fderiv ℝ (fun z : E =>
        fderiv ℝ (fun _ : E => c p.1) z (chartModelBasis E j))
        (extChartAt I α p.2) (chartModelBasis E i) = 0
      simp only [fderiv_const_apply, zero_apply]
    rw [he]
    exact continuousOn_const

theorem ParabolicC21On.time_only {c : ℝ → ℝ} (hc : ContDiff ℝ 1 c)
    {J : Set ℝ} (hJ : UniqueDiffOn ℝ J) :
    ParabolicC21On (I := I) (fun r (_ : M) => c r) J where
  toSpatialC2On := SpatialC2On.time_only c J
  continuous := (hc.continuous.comp continuous_fst).continuousOn
  timeDifferentiable := fun _ r _ => ((hc.differentiable (by decide)) r).differentiableWithinAt
  timeDerivative := by
    apply ((hc.continuous_deriv (by decide)).comp continuous_fst).continuousOn.congr
    intro p hp
    exact (((hc.differentiable (by decide)) p.1).hasDerivAt.hasDerivWithinAt.derivWithin
      (hJ p.1 hp.1))
end DifferentialGeometry.Analysis.Parabolic
