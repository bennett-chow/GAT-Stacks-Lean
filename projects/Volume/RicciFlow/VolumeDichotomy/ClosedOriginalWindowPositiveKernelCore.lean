/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedOriginalWindowCompactMass
import RicciFlow.VolumeDichotomy.RegularComparisonCore

/-! # A positive compact kernel core on each prescribed original chart -/
noncomputable section
open Set Filter Function TopologicalSpace MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Metric DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Integral.Measure
open Bamler Bamler.MetricFlow Bamler.MetricFlowPair Bamler.MetricFlow.SmoothConvergence
open RicciFlow.Analysis.Heat.SmoothKernel
open scoped Manifold ContDiff Topology ENNReal
universe u
namespace RicciFlow.VolumeDichotomy
attribute [local instance] borelOf
/-- A compact part of this comparison has a fixed positive amount of the
physical kernel mass and lies at bounded distance from the compared center. -/
def RegularSliceComparison.HasPositiveKernelCore
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {N : Type*} [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℝ, E) ∞ N]
    {d : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin d)) M]
    [IsManifold (𝓡 d) ∞ M] [T2Space M] {g : SmoothRiemannianMetric (𝓡 d) M} {p : M}
    {G : ℕ → SmoothRiemannianMetric 𝓘(ℝ, E) N} {ν : ℕ → Measure N} {m : Set M → ℝ}
    (c : RegularSliceComparison g p G ν m) : Prop :=
  ∃ (A : Set c.domain) (η R₀ : ℝ), IsCompact A ∧ 0 < η ∧ 0 < R₀ ∧
    ∀ᶠ i in atTop, MeasurableSet (c.embed i '' A) ∧ η ≤ (ν (c.seq i)).real (c.embed i '' A) ∧
      ∀ y ∈ c.embed i '' A, riemannianEDistOf (G (c.seq i))
        y (c.embed i ⟨p,c.contains⟩) ≤ ENNReal.ofReal R₀

namespace ClosedNoncollapsedLimitPresentation
/-- Every chart neighborhood has positive actual mass on a left-accumulation slice. -/
theorem positive_chart_neighborhood {J : Set ℝ} (R : MetricFlowPair.{u} J)
    (φ : R.flow.RegularChart) (t : φ.times)
    (ht : IsLeftAccumulationTime R.times t.val) (x : φ.Carrier)
    (B : Set φ.Carrier) (hB : B ∈ 𝓝 x) :
    let τ : R.times := ⟨t.val, φ.times_subset t.property⟩
    let μ := (R.conjugate.probability τ : Measure (R.flow.Slice τ))
    0 < μ.real (φ.slice t '' B) := by
  intro τ μ
  have hp : φ.slice t x ∈ μ.support := by
    rw [show μ.support = univ from R.fullSupport τ]
    trivial
  have hm := (Measure.mem_support_iff_forall (μ := μ) _).1 hp _
    ((regularChart_isOpenMap_slice φ t ht).image_mem_nhds hB)
  exact ENNReal.toReal_pos hm.ne' (measure_ne_top _ _)

/-- A prescribed comparison whose mass is the actual slice probability has a
positive compact kernel core at each regular left-accumulation point. -/
theorem positive_kernel_core_of_chart_comparison {J : Set ℝ} (R : MetricFlowPair.{u} J)
    (φ : R.flow.RegularChart) (t : φ.times)
    (ht : IsLeftAccumulationTime R.times t.val) (x : φ.Carrier)
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {N : Type*} [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N]
    {G : ℕ → SmoothRiemannianMetric 𝓘(ℝ, E) N} {ν : ℕ → Measure N}
    (c : RegularSliceComparison (φ.metric t.val) x G ν
      (fun B => (R.conjugate.probability ⟨t.val, φ.times_subset t.2⟩ : Measure _).real
        (φ.slice t '' B))) :
    c.HasPositiveKernelCore :=
  c.exists_kernel_core (positive_chart_neighborhood R φ t ht x)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]
  {h L : ℝ} {hh : 0 ≤ h} {Q : MetricFlowPair.{u} (Iic h)}
  (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) hh L Q)

/-- Every prescribed compact-mass comparison on the original chart has the
positive-neighborhood-mass hypothesis and hence the physical kernel core.
This applies to the very comparison selected by
`original_window_compact_mass_on_prescribed_maps`. -/
theorem original_window_positive_kernel_core_on_comparison {a b : ℝ}
    (htimes : (restrictFamily P.poleRows (Ioo a b) none).times = Ioo a b)
    (σ : ℕ → ℕ)
    (K : ConvergenceChart (fun o => restrictFamily P.poleRows (Ioo a b) (o.map σ))
      ((restrictCorrespondence (P := P.poleRows) P.comparison (Ioo a b)).reindex
        (Option.map σ)) ∅) {t : ℝ} (ht : t ∈ interior K.lim.times) (x : K.lim.Carrier) :
    let R := restrictFamily P.poleRows (Ioo a b) none
    let τ : R.times := ⟨t, K.lim.times_subset (interior_subset ht)⟩
    let μ := (R.conjugate.probability τ : Measure (R.flow.Slice τ))
    ∀ c : RegularSliceComparison (K.lim.metric t) x (fun i => P.metric i t)
        (P.sliceKernel t) (fun B => μ.real (K.lim.slice ⟨t, interior_subset ht⟩ '' B)),
      (∀ B ∈ 𝓝 x, 0 < μ.real (K.lim.slice ⟨t, interior_subset ht⟩ '' B)) ∧
        c.HasPositiveKernelCore := by
  intro R τ μ c
  have hw : t ∈ Ioo a b := htimes.le τ.property
  have hacc : IsLeftAccumulationTime R.times t :=
    isLeftAccumulationTime_of_Ioo_subset hw.1
      (fun q hq => htimes.ge ⟨hq.1, hq.2.trans hw.2⟩)
  exact ⟨positive_chart_neighborhood R K.lim ⟨t,interior_subset ht⟩ hacc x,
    positive_kernel_core_of_chart_comparison R K.lim ⟨t,interior_subset ht⟩ hacc x c⟩

end ClosedNoncollapsedLimitPresentation
end RicciFlow.VolumeDichotomy
