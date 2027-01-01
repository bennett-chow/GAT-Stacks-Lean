/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.KernelDirichletIdentification
import Mathlib.Topology.UniformSpace.Ascoli
import Mathlib.Topology.Metrizable.ContinuousMap
import Mathlib.Topology.UniformSpace.OfCompactT2

/-! # Based density convergence from local equicontinuity

Native Arzela--Ascoli discharges the subsequential compactness input. Thus the
remaining analytic input is local equicontinuity of the actual coordinate
densities, together with compact-domain Dirichlet stability and comparison.
Local parabolic L1-to-C1 estimates on fixed inner coordinate cylinders provide
this equicontinuity; no identified kernel limit is assumed.
-/
noncomputable section
open Set Filter MeasureTheory Topology
open scoped Topology ENNReal
namespace RicciFlow.VolumeDichotomy
private local instance : UniformSpace ℝ≥0∞ := uniformSpaceOfCompactR1
variable {X : Type*} [TopologicalSpace X] [WeaklyLocallyCompactSpace X] [SigmaCompactSpace X]

omit [SigmaCompactSpace X] in
/-- Equicontinuity of positive extended-real densities gives genuine compact
closure in the topology of uniform convergence on compact subsets. -/
theorem kernel_density_isCompact_closure_of_equicontinuous
    (r : ℕ → C(X, ℝ≥0∞)) (heq : Equicontinuous (fun j => (r j : X → ℝ≥0∞))) :
    IsCompact (closure (range r)) := by
  classical
  have hRange : Equicontinuous (fun f : range r => (f.1 : X → ℝ≥0∞)) := by
    choose sel hsel using (fun f : range r => f.2)
    simpa only [Function.comp_def, hsel] using heq.comp sel
  have hcover : ⋃₀ {K : Set X | IsCompact K} = univ := by
    apply eq_univ_of_forall
    intro x
    exact mem_sUnion_of_mem (mem_singleton x) isCompact_singleton
  have : T2Space (UniformOnFun X ℝ≥0∞ {K | IsCompact K}) :=
    UniformOnFun.t2Space_of_covering hcover
  have hemb : IsClosedEmbedding
      (ContinuousMap.toUniformOnFunIsCompact : C(X, ℝ≥0∞) →
        UniformOnFun X ℝ≥0∞ {K | IsCompact K}) :=
    ContinuousMap.isUniformEmbedding_toUniformOnFunIsCompact.isClosedEmbedding
  exact ArzelaAscoli.isCompact_closure_of_isClosedEmbedding
    (fun _ hK => hK) hemb (fun K _ => hRange.equicontinuousOn K)
    (fun _ _ _ _ => ⟨univ, isCompact_univ, fun _ _ => mem_univ _⟩)

variable [MeasurableSpace X] [BorelSpace X]

/-- Actual subprobability densities converge compactly to the minimal
stochastic kernel from equicontinuity and compact Dirichlet data. The
precompactness and candidate identification are both proved in Lean. -/
theorem tendsto_density_of_dirichlet_and_equicontinuity
    (m : Measure X) [SigmaFinite m] [m.IsOpenPosMeasure]
    (r : ℕ → C(X, ℝ≥0∞)) (rmin : C(X, ℝ≥0∞))
    [IsProbabilityMeasure (m.withDensity rmin)]
    (hmass : ∀ j, ∫⁻ x, r j x ∂m ≤ 1)
    (d : ℕ → ℕ → X → ℝ≥0∞) (dlim : ℕ → X → ℝ≥0∞)
    (hdir : ∀ n x, Tendsto (fun j => d n j x) atTop (𝓝 (dlim n x)))
    (hcomparison : ∀ n, ∀ᶠ j in atTop, ∀ x, d n j x ≤ r j x)
    (hminimal : ∀ x, rmin x = ⨆ n, dlim n x)
    (heq : Equicontinuous (fun j => (r j : X → ℝ≥0∞))) :
    Tendsto r atTop (𝓝 rmin) := by
  apply tendsto_density_of_dirichlet_and_precompactness m r rmin hmass d dlim
    hdir hcomparison hminimal
  intro ns _
  have hc := kernel_density_isCompact_closure_of_equicontinuous r heq
  obtain ⟨rlim, _, ms, hms, hlim⟩ := hc.isSeqCompact
    (fun j => subset_closure (mem_range_self (ns j)))
  exact ⟨ms, hms, rlim, hlim⟩

end RicciFlow.VolumeDichotomy
