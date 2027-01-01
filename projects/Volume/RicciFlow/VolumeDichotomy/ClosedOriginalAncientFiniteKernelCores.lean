/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedOriginalAncientCompactMassUnion
import RicciFlow.VolumeDichotomy.ClosedPrescribedSliceCompactCores

/-! # Simultaneous compact concentration on the original closed rows -/
noncomputable section
open Set Filter Function TopologicalSpace MeasureTheory DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Integral.Measure
open Bamler Bamler.MetricFlow Bamler.MetricFlowPair Bamler.MetricFlow.SmoothConvergence
open RicciFlow.Analysis.Heat.SmoothKernel
open scoped Manifold ContDiff Topology ENNReal
universe u
namespace RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
attribute [local instance] borelOf
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]
  {h L : ℝ} {hh : 0 ≤ h} {Q : MetricFlowPair.{u} (Iic h)}
  (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) hh L Q)

/-- Any level strictly below the distinguished mass of a union of prescribed
ancient charts is attained on finitely many disjoint chart cores. Choose
these once on the limit. On every further extraction the original closed
kernels eventually assign more than that level to the corresponding union. -/
theorem original_strict_past_exists_common_compact_kernel_cores (full : Q.times = Iic h)
    (hH : Q.flow.IsHConcentrated (Bamler.SmoothFlow.bamlerHn (Module.finrank ℝ E)))
    (σ : ℕ → ℕ) (hσ : StrictMono σ) {ι : Type*}
    (K : ι → ConvergenceChart (fun o => P.originalOpenPairs (o.map σ))
      (P.originalOpenComparison.reindex (Option.map σ)) ∅)
    (t : (P.originalOpenPairs none).times) (ht : ∀ j, t.val ∈ interior (K j).lim.times) :
    let R := P.originalOpenPairs none
    let μ := (R.conjugate.probability t : Measure (R.flow.Slice t))
    let f (j : ι) := (K j).lim.slice ⟨t.val, interior_subset (ht j)⟩
    ∀ a : ℝ≥0∞, a < μ (⋃ j, range (f j)) →
      ∃ (n : ℕ) (j : Fin n → ι) (C : ∀ l, Set (K (j l)).lim.Carrier),
        (∀ l, IsCompact (C l)) ∧
        Pairwise (fun l k => Disjoint (f (j l) '' C l) (f (j k) '' C k)) ∧
        a < μ (⋃ l, f (j l) '' C l) ∧
        ∀ (θ : ℕ → ℕ), StrictMono θ → ∀ e : ∀ l, ℕ → (K (j l)).lim.Carrier → N,
          (∀ l, ∀ᶠ i in atTop, ∃ hi : t.val ∈ ((K (j l)).chart (θ i)).times, ∀ z,
            e l i z = (((K (j l)).chart (θ i)).slice ⟨t.val, hi⟩
              ((K (j l)).toCarrier (θ i) z)).val) →
          ∀ᶠ i in atTop, Pairwise (fun l k => Disjoint (e l i '' C l) (e k i '' C k)) ∧
            a.toReal < (P.sliceKernel t.val (σ (θ i))).real (⋃ l, e l i '' C l) := by
  intro R μ f a ha
  have hacc : IsLeftAccumulationTime R.times t.val :=
    isLeftAccumulationTime_of_Ioo_subset (a := t.val - 1) (by linarith)
      (fun q hq => (P.originalOpenPairs_times full none).ge (hq.2.trans t.property.1))
  have hopen (j : ι) : Topology.IsOpenEmbedding (f j) :=
    (K j).lim.isOpenEmbedding_slice (interior_subset (ht j)) hacc
  obtain ⟨n, j, C, hc, hd, hm⟩ := exists_prescribed_disjoint_compact_slice_pieces μ f hopen ha
  refine ⟨n, j, C, hc, hd, hm, ?_⟩
  intro θ hθ e he
  obtain ⟨dis, mass⟩ := P.original_strict_past_mass_of_disjoint_chart_union full hH σ θ hσ hθ
    (K ∘ j) t (fun l => ht (j l)) C hc e he hd
  have hthreshold : a.toReal < μ.real (⋃ l, f (j l) '' C l) :=
    (ENNReal.toReal_lt_toReal (ne_top_of_lt hm) (measure_ne_top μ _)).mpr hm
  exact dis.and (mass.eventually (Ioi_mem_nhds hthreshold))

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
