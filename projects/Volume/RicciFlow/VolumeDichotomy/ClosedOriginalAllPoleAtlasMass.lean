/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedOriginalAtlasAfterSelection
import RicciFlow.VolumeDichotomy.ClosedOriginalFullMassSmoothLocus

/-! # Full transition mass on one prescribed ancient atlas

All original rows and embeddings are chosen before the time or pole. A pole
at the terminal time is included through its actual kernel on the earlier
slice. The actual chart intervals determine which charts contribute there.
-/

noncomputable section
open Set Filter Function MeasureTheory Bamler Bamler.MetricFlow Bamler.MetricFlowPair
open Bamler.SmoothFlow Bamler.MetricFlow.SmoothConvergence DifferentialGeometry
open scoped Topology Manifold ContDiff NNReal ENNReal
universe u
namespace RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]
  {h L : ℝ} {hh : 0 ≤ h} {Q : MetricFlowPair.{u} (Iic h)}
  (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) hh L Q)

/-- One countable chart atlas on the original comparison carries unit mass at
every strictly earlier time for the distinguished measure and all later poles. -/
theorem exists_original_stable_covering_atlas_of_full_mass
    (hdim : Module.finrank ℝ E = 4) (full : Q.times = Iic h) (hpole : Q.HasSingletonSlice h)
    (hH : Q.flow.IsHConcentrated (bamlerHn 4))
    (h17 : BamlerUnitSplitStaticStatement E N) (hthree : ClosedPastThreeSplitUnitRegularity E N) :
    let conc : Q.flow.IsHConcentrated (bamlerHn (Module.finrank ℝ E)) := hdim.symm ▸ hH
    ∃ (σ : ℕ → ℕ) (_ : StrictMono σ) (ι : Type) (_ : Countable ι)
      (K : ι → ConvergenceChart (fun o => P.originalOpenPairs (o.map σ))
        (P.originalOpenComparison.reindex (Option.map σ)) ∅),
      (∀ κ : ℕ → ℕ, StrictMono κ →
        P.originalSelectedSmoothLocus full conc (σ ∘ κ) =
          P.originalSelectedSmoothLocus full conc σ) ∧
      (∀ z ∈ P.originalSelectedSmoothLocus full conc σ,
        ∃ i, ∃ w : (K i).lim.Carrier, ∃ ht : (z.time : ℝ) ∈ interior (K i).lim.times,
          (K i).lim.toSpaceTime (w, ⟨_, interior_subset ht⟩) = z) ∧
      (∀ i j, TransitionsTendstoId (K i) (K j)) ∧ (∀ i j, HeatKernelPairTendsto (K i) (K j)) ∧
      (∀ i, TimewiseTendsto (K i)) ∧
      ∀ s : Iio h,
        let τ : Q.times := ⟨s, full.ge (mem_Iic.mpr (mem_Iio.mp s.2).le)⟩
        let U : Set (Q.flow.Slice τ) :=
          ⋃ j : {i // (s : ℝ) ∈ interior (K i).lim.times},
            range ((K j.val).lim.slice ⟨s, interior_subset j.property⟩)
        (Q.conjugate.probability τ : Measure (Q.flow.Slice τ)) U = 1 ∧
          ∀ (t : Q.times) (hst : τ < t) (x : Q.flow.Slice t), Q.flow.kernel τ t hst.le x U = 1 := by
  intro conc
  obtain ⟨σ, hσ, stable, mass⟩ :=
    P.exists_original_stable_smooth_locus_full_mass_at_every_slice hdim full hpole hH h17 hthree
  obtain ⟨κ, hκ, ι, hι, K, covers, trans, heat, timewise⟩ :=
    P.exists_original_atlas_covering_selected_locus full conc σ hσ
  refine ⟨σ ∘ κ, hσ.comp hκ, ι, hι, K, ?_, ?_, trans, heat, timewise, ?_⟩
  · intro seq hseq
    exact (stable (κ ∘ seq) (hκ.comp hseq)).trans (stable κ hκ).symm
  · intro z hz
    exact covers z ((stable κ hκ) ▸ hz)
  intro s τ U
  let smooth (y : Q.flow.Slice τ) :=
    (⟨⟨s, s.2, τ.2⟩, y⟩ : (P.originalOpenPairs none).flow.SpaceTime) ∈
      P.originalSelectedSmoothLocus full conc σ
  have incl (y : Q.flow.Slice τ) (hy : smooth y) : y ∈ U := by
    obtain ⟨i, w, ht, he⟩ := covers _ hy
    refine mem_iUnion.mpr ⟨⟨i, ht⟩, w, ?_⟩
    exact eq_of_heq (SpaceTime.mk.inj he).2
  have massOf (μ : Measure (Q.flow.Slice τ)) [IsProbabilityMeasure μ]
      (hμ : ∀ᵐ y ∂μ, smooth y) : μ U = 1 := by
    have equal : U =ᵐ[μ] univ := (hμ.mono fun y hy => propext ⟨fun _ => mem_univ y,
      fun _ => incl y hy⟩)
    exact (measure_congr equal).trans measure_univ
  obtain ⟨hμ, hk⟩ := mass s
  refine ⟨massOf _ hμ, ?_⟩
  intro t hst x
  let : IsProbabilityMeasure (Q.flow.kernel τ t hst.le x) :=
    (Q.flow.kernelProbability τ t hst.le x).property
  exact massOf _ (hk t hst x)

/-- One countable chart atlas on the original comparison carries unit mass at
every strictly earlier time for the distinguished measure and all later poles. -/
theorem exists_original_atlas_of_full_mass_for_every_later_pole
    (hdim : Module.finrank ℝ E = 4) (full : Q.times = Iic h) (hpole : Q.HasSingletonSlice h)
    (hH : Q.flow.IsHConcentrated (bamlerHn 4))
    (h17 : BamlerUnitSplitStaticStatement E N) (hthree : ClosedPastThreeSplitUnitRegularity E N) :
    ∃ (σ : ℕ → ℕ) (_ : StrictMono σ) (ι : Type) (_ : Countable ι)
      (K : ι → ConvergenceChart (fun o => P.originalOpenPairs (o.map σ))
        (P.originalOpenComparison.reindex (Option.map σ)) ∅),
      (∀ i j, TransitionsTendstoId (K i) (K j)) ∧ (∀ i j, HeatKernelPairTendsto (K i) (K j)) ∧
      (∀ i, TimewiseTendsto (K i)) ∧
      ∀ s : Iio h,
        let τ : Q.times := ⟨s, full.ge (mem_Iic.mpr (mem_Iio.mp s.2).le)⟩
        let U : Set (Q.flow.Slice τ) :=
          ⋃ j : {i // (s : ℝ) ∈ interior (K i).lim.times},
            range ((K j.val).lim.slice ⟨s, interior_subset j.property⟩)
        (Q.conjugate.probability τ : Measure (Q.flow.Slice τ)) U = 1 ∧
          ∀ (t : Q.times) (hst : τ < t) (x : Q.flow.Slice t), Q.flow.kernel τ t hst.le x U = 1 := by
  obtain ⟨σ,hσ,ι,hι,K,_,_,tr,hk,tw,mass⟩ :=
    P.exists_original_stable_covering_atlas_of_full_mass hdim full hpole hH h17 hthree
  exact ⟨σ,hσ,ι,hι,K,tr,hk,tw,mass⟩

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
