/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.MeasureTheory.WassersteinOne.FiniteConvergence
import RicciFlow.MeasureTheory.WassersteinOne.PrimalMap
import Mathlib.MeasureTheory.Measure.Portmanteau

/-!
# Finite approximations in primal Wasserstein distance
-/

set_option autoImplicit false

open MeasureTheory Filter
open scoped ENNReal Topology

namespace MeasureTheory.ProbabilityMeasure

/-- Convergence of all cell masses implies transport convergence of finite-range pushforwards. -/
theorem tendsto_wassersteinOnePrimal_map_of_finite_range
    {A Y : Type*} [MeasurableSpace A] [MetricSpace Y] [MeasurableSpace Y]
    [BorelSpace Y] [SecondCountableTopology Y]
    {ι : Type*} {l : Filter ι} {μs : ι → ProbabilityMeasure A} {μ : ProbabilityMeasure A}
    {f : A → Y} (hf : Measurable f) (hfin : (Set.range f).Finite)
    (hmass : ∀ y : Y, Tendsto (fun i => (μs i : Measure A) (f ⁻¹' {y}))
      l (𝓝 ((μ : Measure A) (f ⁻¹' {y})))) :
    Tendsto (fun i => wassersteinOnePrimal ((μs i).map f) (μ.map f)) l (𝓝 0) := by
  classical
  let S := Set.range f
  let := hfin.fintype
  let g : A → S := fun a => ⟨f a, ⟨a, rfl⟩⟩
  have hg : Measurable g := hf.subtype_mk
  have hpoint (y : S) :
      Tendsto (fun i => ((μs i).map g : Measure S) {y}) l (𝓝 ((μ.map g : Measure S) {y})) := by
    have heq : g ⁻¹' {y} = f ⁻¹' {y.val} := by
      ext a
      simp [g, Subtype.ext_iff]
    simpa only [ProbabilityMeasure.toMeasure_map, Measure.map_apply hg (measurableSet_singleton y),
      heq] using hmass y.val
  have h := tendsto_wassersteinOnePrimal_of_tendsto_singletons hpoint
  have hcomp (ν : ProbabilityMeasure A) : (ν.map g).map (Subtype.val : S → Y) = ν.map f := by
    apply Subtype.ext
    change ((ν : Measure A).map g).map (Subtype.val : S → Y) = (ν : Measure A).map f
    rw [Measure.map_map measurable_subtype_coe hg]
    rfl
  have hbound (i : ι) :
      wassersteinOnePrimal ((μs i).map f) (μ.map f) ≤
        wassersteinOnePrimal ((μs i).map g) (μ.map g) := by
    simpa only [hcomp, ENNReal.coe_one, one_mul] using
      wassersteinOnePrimal_map_le ((μs i).map g) (μ.map g)
        (isometry_subtype_coe (s := S)).lipschitzWith
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
    (fun _ => bot_le) hbound

/-- Weak convergence gives transport convergence after a finite-range measurable
map whose fibers have null boundary for the limit measure. -/
theorem tendsto_wassersteinOnePrimal_map_of_tendsto
    {X Y : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    [HasOuterApproxClosed X] [MetricSpace Y] [MeasurableSpace Y]
    [BorelSpace Y] [SecondCountableTopology Y]
    {ι : Type*} {l : Filter ι} {μs : ι → ProbabilityMeasure X} {μ : ProbabilityMeasure X}
    (hμ : Tendsto μs l (𝓝 μ)) {f : X → Y} (hf : Measurable f)
    (hfin : (Set.range f).Finite)
    (hnull : ∀ y, (μ : Measure X) (frontier (f ⁻¹' {y})) = 0) :
    Tendsto (fun i => wassersteinOnePrimal ((μs i).map f) (μ.map f)) l (𝓝 0) := by
  exact tendsto_wassersteinOnePrimal_map_of_finite_range hf hfin
    (fun y => tendsto_measure_of_null_frontier_of_tendsto' hμ (hnull y))

end MeasureTheory.ProbabilityMeasure
