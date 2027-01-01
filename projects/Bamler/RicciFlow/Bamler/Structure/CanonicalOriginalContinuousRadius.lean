/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.DenseOriginalContinuousRadius
import RicciFlow.Bamler.MetricFlow.SourceSupportReindex
import RicciFlow.Bamler.MetricFlow.OriginalSupportCurvatureRadiusLower
/-! # Canonical single-family realization of the continuous original radius
The exact original-data selection statement is transparent. One composite source
subsequence, its canonical full/support correspondences and the SAME continuous
radius retain native zero/positivity and all original-source point limits.
-/
set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory MeasureTheory.ProbabilityMeasure
open scoped ENNReal NNReal Topology
universe u v
namespace RicciFlow.Bamler.Structure
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
  DifferentialGeometry.PDE.RicciFlow
open _root_.Bamler _root_.Bamler.MetricFlow _root_.Bamler.MetricFlow.Correspondence
open _root_.Bamler.MetricFlow.SmoothConvergence _root_.Bamler.SmoothFlow
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff
private local instance {n : ℕ} [NeZero n] : NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)))
  :=
  ⟨by rw [finrank_euclideanSpace_fin]; exact NeZero.ne n⟩
private local instance {M : ℕ → Type u} [∀ k, TopologicalSpace (M k)] (k : ℕ) :
    MeasurableSpace (M k) := borel (M k)
private local instance {M : ℕ → Type u} [∀ k, TopologicalSpace (M k)] (k : ℕ) :
    BorelSpace (M k) := ⟨rfl⟩

open Classical in
/-- The full original-data selection contract, with every hypothesis and witness explicit. -/
def CanonicalOriginalRadiusSelection : Prop :=
  ∀
    {n : ℕ} [NeZero n]
    {M : ℕ → Type u} [∀ k, TopologicalSpace (M k)]
    [∀ k, ChartedSpace (EuclideanSpace ℝ (Fin n)) (M k)]
    [∀ k, IsManifold (𝓡 n) ∞ (M k)] [∀ k, T2Space (M k)]
    [∀ k, CompactSpace (M k)] [∀ k, ConnectedSpace (M k)]
    {Iinf : Set ℝ} (FInf : MetricFlow.{u} Iinf) (νInf : FInf.ConjugateHeatFlow)
    (_hiInf : (MetricFlowPair.ofConjugateHeatFlowSupport νInf).times.OrdConnected)
    (_hleftInf : ∀ t ∈ (MetricFlowPair.ofConjugateHeatFlowSupport νInf).times, ∃ s ∈
      (MetricFlowPair.ofConjugateHeatFlowSupport νInf).times, s < t)
    (_hHInf : (MetricFlowPair.ofConjugateHeatFlowSupport νInf).flow.IsHConcentrated (bamlerHn n))
    {D : ℕ → RealTimeInterval} (S : ∀ k, SolutionOn (I := 𝓡 n) (M := M k) (D k))
    (hi : ∀ k, OrdConnected (D k).carrier)
    (_hreg : ∀ k, interior (D k).carrier ⊆ (D k).regular)
    (_hleft : ∀ k, ∀ t ∈ (D k).carrier, ∃ s ∈ (D k).carrier, s < t)
    (hf : ∀ k, RicciFlow.Geometry.Flow.IsRicciFlowOn (S k).base.metric (D k).carrier)
    {K : ∀ k, KernelFunction (M k)}
    (hK : ∀ k, IsEvolvingHeatKernelOn (S k).base.metric (D k).carrier (K k))
    {T τ₀ Y : ℝ} (hTInf : IsGreatest (MetricFlowPair.ofConjugateHeatFlowSupport νInf).times T)
    (hT : ∀ k, IsGreatest (D k).carrier T) (_hτ₀ : 0 < τ₀)
    (_hpoint : (MetricFlowPair.ofConjugateHeatFlowSupport νInf).HasSingletonSlice T)
    (_hanchor : ∀ᶠ k in atTop, T - τ₀ ∈ (D k).carrier)
    (_hincl : ∀ a b, Icc a b ⊆ (MetricFlowPair.ofConjugateHeatFlowSupport νInf).times → ∀ᶠ k in
      atTop, Icc a b ⊆ (D k).carrier)
    (_pInf : (MetricFlowPair.ofConjugateHeatFlowSupport νInf).flow.Slice ⟨T, hTInf.1⟩) (p : ∀ k, M
      k)
    (_hN : ∀ᶠ k in atTop, -Y ≤ pointedNashEntropy (S k).base.metric (K k) (T - τ₀) T (p k)) ,
    let F : ∀ k, MetricFlow.{u} (D k).carrier :=
      fun k => metricFlowOfRicciFlowOn (hi k) (hf k) (hK k)
    let μ : ∀ k, (F k).ConjugateHeatFlow :=
      fun k => (F k).conjugateHeatKernelOfGreatest (hT k) (p k)
    let sources : ∀ k, MetricFlowPair.{u} (D k).carrier :=
      fun k => MetricFlowPair.ofConjugateHeatFlowSupport (μ k)
    let domains : Option ℕ → Set ℝ := fun o => o.elim Iinf (fun k => (D k).carrier)
    let P : ∀ o, MetricFlowPair.{u} (domains o) :=
      fun o => match o with
        | none => (MetricFlowPair.ofConjugateHeatFlowSupport νInf)
        | some k => sources k
    let full : ∀ o, MetricFlow.{u} (P o).times :=
      fun o => match o with
        | none => (MetricFlowPair.ofConjugateHeatFlowSupport νInf).flow
        | some k => F k
    ∀ C : Correspondence.{u, v} full (MetricFlowPair.ofConjugateHeatFlowSupport νInf).times,
      (∀ a b : ℝ, Icc a b ⊆ (MetricFlowPair.ofConjugateHeatFlowSupport νInf).times →
        Tendsto (fun k => (C.restrictTime (inter_subset_left :
          (MetricFlowPair.ofConjugateHeatFlowSupport νInf).times ∩ Icc a b ⊆
          (MetricFlowPair.ofConjugateHeatFlowSupport νInf).times)).fDistanceWithin
          (some k) none (μ k) (MetricFlowPair.ofConjugateHeatFlowSupport νInf).conjugate ∅) atTop
            (𝓝 0)) →
      ∃ ρ : ℕ → ℕ, StrictMono ρ ∧
        let Pinf := MetricFlowPair.ofConjugateHeatFlowSupport νInf
        let Cρ := reindexOriginalSources Pinf F μ ρ C
        let domainsρ : Option ℕ → Set ℝ := fun o => o.elim Iinf (fun k => (D (ρ k)).carrier)
        let Pρ : ∀ o, MetricFlowPair.{u} (domainsρ o) := fun o => match o with
          | none => Pinf | some k => sources (ρ k)
        ∃ C1 : Correspondence.{u, v} (fun o => (Pρ o).flow) Iinf,
          HEq C1 (Cρ.restrictSourceSupport (fun k => μ (ρ k))) ∧ C1.times = Cρ.times ∧
          MetricFlowPair.ConvergesWithinOnCompacts Pρ C1 ∅ ∧
          ∃ (hI : ∀ o, (Pρ o).times.OrdConnected)
            (hIn : ∀ o, (Pρ o).times.Nontrivial) (hcompat : RegularPartsCompatible Pρ),
          ∃ R : Pinf.flow.SpaceTime → ℝ≥0∞,
            ContinuousOn R {z | (z.time : ℝ) < T} ∧
            (∀ z : Pinf.flow.SpaceTime, (z.time : ℝ) < T →
              (R z = 0 ↔ z ∉ smoothSet C1 ∅ hI hIn hcompat)) ∧
            (∀ z : Pinf.flow.SpaceTime, (z.time : ℝ) < T →
              (0 < R z ↔ z ∈ smoothSet C1 ∅ hI hIn hcompat)) ∧
            (∀ z : Pinf.flow.SpaceTime, (z.time : ℝ) < T →
              ∀ xs : ∀ k, (Pρ (some k)).flow.SpaceTime,
                C1.PointConvergesWithin (fun o => (extend z xs o).time)
                  (fun o => (extend z xs o).point) ∅ →
                Tendsto (fun k => curvatureRadius (S (ρ k)) (xs k).point.val (xs k).time)
                  atTop (𝓝 (R z))) ∧
            ∀ z : Pinf.flow.SpaceTime, (z.time : ℝ) < T →
              ∀ (t : ∀ k, (D (ρ k)).carrier) (x : ∀ k, M (ρ k)),
                Cρ.PointConvergesWithin
                  (fun o => match o with | none => z.time | some k => t k)
                  (fun o => match o with | none => z.point | some k => x k) ∅ →
                Tendsto (fun k => curvatureRadius (S (ρ k)) (x k) (t k)) atTop (𝓝 (R z))

/-- Construct the exact canonical selection and SAME radius from original convergence data. -/
theorem exists_canonical_original_continuous_radius : CanonicalOriginalRadiusSelection.{u, v} := by
  classical
  intro n instn M instTop instChart instMan instT2 instComp instConn Iinf FInf νInf
    hiInf hleftInf hHInf D S hi hreg hleft hf K hK T τ₀ Y hTInf hT hτ₀ hpoint
    hanchor hincl pInf p hN F μ sources domains P full C hdist
  let Pinf := MetricFlowPair.ofConjugateHeatFlowSupport νInf
  have selected :=
    exists_dense_original_continuous_radius_with_stable_locus
      FInf νInf hiInf hleftInf hHInf S hi hreg hleft hf hK hTInf hT hτ₀ hpoint
      hanchor hincl pInf p hN C hdist
  obtain ⟨E, _hE, _hEsub, _hEdense, κ, hκ, R0, _hdata, _hzero, _hsmooth,
    C0, heC0, _htimes, _hgeometry, hI, hIn, hcompat, σ, hσ, hid, g, hg, _hu⟩ := selected
  let Cκ := reindexOriginalSources Pinf F μ κ C
  let domainsκ : Option ℕ → Set ℝ := fun o => o.elim Iinf (fun k => (D (κ k)).carrier)
  let Pκ : ∀ o, MetricFlowPair.{u} (domainsκ o) := fun o => match o with
    | none => Pinf | some k => sources (κ k)
  let ρ := κ ∘ σ
  have hρ : StrictMono ρ := hκ.comp hσ
  let Cρ := reindexOriginalSources Pinf F μ ρ C
  let domainsρ : Option ℕ → Set ℝ := fun o => o.elim Iinf (fun k => (D (ρ k)).carrier)
  let Pρ : ∀ o, MetricFlowPair.{u} (domainsρ o) := fun o => match o with
    | none => Pinf | some k => sources (ρ k)
  have hIρ : ∀ o, (Pρ o).times.OrdConnected := by
    intro o; cases o with
    | none => exact hI none
    | some k => exact hI (some (σ k))
  have hInρ : ∀ o, (Pρ o).times.Nontrivial := by
    intro o; cases o with
    | none => exact hIn none
    | some k => exact hIn (some (σ k))
  have hcρ : RegularPartsCompatible Pρ := by
    intro o; cases o with
    | none => exact hcompat none
    | some k => exact hcompat (some (σ k))
  obtain ⟨C1, heC1, htimes1, hpair, hproject⟩ :=
    exists_restrictSourceSupport_pairConvergence Pinf (fun k => F (ρ k))
      (fun k => μ (ρ k)) Cρ
  have hcomp : reindexOriginalSources Pinf (fun k => F (κ k)) (fun k => μ (κ k)) σ Cκ =
      Cρ := reindexOriginalSources_comp Pinf F μ C κ σ
  have hfulliff (z : Pinf.flow.SpaceTime) (tm : ∀ k, (D (ρ k)).carrier)
      (xs : ∀ k, M (ρ k)) :
      Cρ.PointConvergesWithin
        (fun o => match o with | none => z.time | some k => tm k)
        (fun o => match o with | none => z.point | some k => xs k) ∅ ↔
      (Cκ.reindex (Option.map σ)).PointConvergesWithin
        (fun o => match o with | none => z.time | some k => tm k)
        (fun o => match o with | none => z.point | some k => xs k) ∅ := by
    rw [← hcomp]
    exact ⟨fun h => ⟨h.1, fun a b hab => h.2 a b hab⟩,
      fun h => ⟨h.1, fun a b hab => h.2 a b hab⟩⟩
  have hpointiff (z : Pinf.flow.SpaceTime)
      (xs : ∀ k, (Pρ (some k)).flow.SpaceTime) :
      C1.PointConvergesWithin (fun o => (extend (P := Pρ) z xs o).time)
        (fun o => (extend (P := Pρ) z xs o).point) ∅ ↔
      (C0.reindex (Option.map σ)).PointConvergesWithin
        (fun o => (extend (P := fun o => Pκ (Option.map σ o)) z xs o).time)
        (fun o => (extend (P := fun o => Pκ (Option.map σ o)) z xs o).point) ∅ := by
    let tm : ∀ o, (Pρ o).times := fun o => match o with
      | none => z.time | some k => (xs k).time
    have hp := hproject tm z.point (fun k => (xs k).point) ∅
    have hs := sourceSupport_reindex_pointConvergesWithin_iff_of_heq
      Pinf (fun k => F (κ k)) (fun k => μ (κ k)) Cκ C0 heC0 σ
      (fun o => match o with | none => z.time | some k => (xs k).time)
      z.point (fun k => (xs k).point) ∅
    exact hp.trans ((hfulliff z (fun k => (xs k).time)
      (fun k => (xs k).point.val)).trans hs.symm)
  let U := smoothSet C0 ∅ hI hIn hcompat ∩ {z | (z.time : ℝ) < T}
  let V := smoothSet (P := fun o => Pκ (Option.map σ o))
    (C0.reindex (Option.map σ)) ∅ (fun o => hI (Option.map σ o))
    (fun o => hIn (Option.map σ o)) (fun o => hcompat (Option.map σ o))
  have hnative : smoothSet C1 ∅ hIρ hInρ hcρ = V := by
    ext z
    constructor
    · rintro ⟨w⟩
      exact ⟨{
        scale := w.scale
        scale_pos := w.scale_pos
        point := w.point
        converges := (hpointiff z w.point).mp w.converges
        regular := w.regular
        unscathed := w.unscathed
        curvature := w.curvature
        volume := w.volume
        terminal := fun ht => ⟨(w.terminal ht).density, (w.terminal ht).noVanishing⟩ }⟩
    · rintro ⟨w⟩
      exact ⟨{
        scale := w.scale
        scale_pos := w.scale_pos
        point := w.point
        converges := (hpointiff z w.point).mpr w.converges
        regular := w.regular
        unscathed := w.unscathed
        curvature := w.curvature
        volume := w.volume
        terminal := fun ht => ⟨(w.terminal ht).density, (w.terminal ht).noVanishing⟩ }⟩
  have hm (z : Pinf.flow.SpaceTime) (hz : (z.time : ℝ) < T) :
      z ∈ smoothSet C1 ∅ hIρ hInρ hcρ ↔ z ∈ U := by
    rw [hnative]
    have he : V ∩ {z | (z.time : ℝ) < T} = U := hid
    exact ⟨fun hv => he.subset ⟨hv, hz⟩, fun hu => (he.symm.subset hu).1⟩
  rcases hg with ⟨⟨⟨⟨_hagree, hlimU⟩, hcont⟩, hlimAll⟩, hlimFull⟩
  let R : Pinf.flow.SpaceTime → ℝ≥0∞ := fun z => if hz : z ∈ U then g ⟨z, hz⟩ else 0
  have hcontR : ContinuousOn R {z | (z.time : ℝ) < T} := by
    convert! hcont using 1
    funext z
    dsimp only [R, U]
    split_ifs <;> first | rfl | contradiction
  have hpos (z : U) : 0 < g z :=
    original_radius_limit_pos_of_isSmoothAt (fun k => S (κ k)) (fun k => hi (κ k))
      (fun k => hleft (κ k)) (fun k => hf (κ k)) (fun k => hK (κ k))
      (fun k => hT (κ k)) (fun k => p (κ k)) Pinf C0 hI hIn hcompat
      z.val z.property.1 z.property.2 σ hσ (g z) (hlimU z)
  have hconv : MetricFlowPair.ConvergesWithinOnCompacts Pρ C1 ∅ := by
    apply hpair ∅
    intro a b hab
    refine ⟨?_, hρ.tendsto_atTop.eventually (hincl a b hab), ?_⟩
    · rw [sdiff_eq_empty.mpr hab, measure_empty]
    · have hh := ((hdist a b hab).comp hρ.tendsto_atTop).congr'
        (Eventually.of_forall fun k =>
          (fDistanceWithin_reindexOriginalSources_restrictTime
            Pinf F μ C ρ k (μ (ρ k)) Pinf.conjugate ∅ (Icc a b)).symm)
      simpa only [empty_inter] using hh
  refine ⟨ρ, hρ, C1, heC1, htimes1, hconv, hIρ, hInρ, hcρ, R, hcontR, ?_, ?_, ?_, ?_⟩
  · intro z hz
    by_cases hu : z ∈ U
    · have hrpos : 0 < R z := by
        change 0 < (if h : z ∈ U then g ⟨z, h⟩ else 0)
        rw [dite_eq_left hu]; exact hpos ⟨z, hu⟩
      exact iff_of_false hrpos.ne' (not_not.mpr ((hm z hz).mpr hu))
    · exact iff_of_true (dite_eq_right hu) (fun hn => hu ((hm z hz).mp hn))
  · intro z hz
    constructor
    · intro hp
      by_contra hn
      have hu : z ∉ U := fun hu => hn ((hm z hz).mpr hu)
      have he : R z = 0 := dite_eq_right hu
      exact hp.ne' he
    · intro hn
      have hu := (hm z hz).mp hn
      change 0 < (if h : z ∈ U then g ⟨z, h⟩ else 0)
      rw [dite_eq_left hu]; exact hpos ⟨z, hu⟩
  · intro z hz xs hx
    exact hlimAll z hz xs ((hpointiff z xs).mp hx)
  · intro z hz tm xs hx
    exact hlimFull z hz tm xs ((hfulliff z tm xs).mp hx)
end RicciFlow.Bamler.Structure
