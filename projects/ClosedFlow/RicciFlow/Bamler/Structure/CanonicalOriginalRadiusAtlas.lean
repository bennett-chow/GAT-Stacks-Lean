/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.CanonicalOriginalContinuousRadius
import RicciFlow.Bamler.MetricFlow.OriginalNativeRadiusAtlas
import RicciFlow.Bamler.MetricFlow.OriginalFullHereditaryRadius
import RicciFlow.Bamler.MetricFlow.SourceSupportReindex
import RicciFlow.Bamler.MetricFlow.OriginalSupportCurvatureRadiusLower
/-! # Original radius and atlas on one canonical final source family
Construct the final full/support correspondences, SAME continuous radius and
actual convergence atlas together from original flow and convergence data.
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

private theorem canonicalAtlas_pointIff {Iinf A J₀ J₁ : Set ℝ}
    (Pinf : MetricFlowPair.{u} Iinf) {D : ℕ → Set ℝ}
    (F : ∀ k, MetricFlow.{u} (D k)) (μ : ∀ k, (F k).ConjugateHeatFlow) :
    let domains : Option ℕ → Set ℝ := fun o => o.elim Iinf D
    let P : ∀ o, MetricFlowPair.{u} (domains o) := fun o => match o with
      | none => Pinf | some k => MetricFlowPair.ofConjugateHeatFlowSupport (μ k)
    let full : ∀ o, MetricFlow.{u} (P o).times := fun o => match o with
      | none => Pinf.flow | some k => F k
    ∀ (C : Correspondence.{u, v} full A)
      (C0 Ct : Correspondence.{u, v} (fun o => (P o).flow) A),
      HEq C0 (C.restrictSourceSupport μ) →
      (∀ (θ : ℕ → ℕ) (t : ∀ o, (P (Option.map θ o)).times)
        (x : ∀ o, (P (Option.map θ o)).flow.Slice (t o)),
        (Ct.reindex (Option.map θ)).PointConvergesWithin t x J₀ ↔
          (C0.reindex (Option.map θ)).PointConvergesWithin t x J₁) →
      ∀ κ : ℕ → ℕ,
        let Cκ := reindexOriginalSources Pinf F μ κ C
        let domainsκ : Option ℕ → Set ℝ := fun o => o.elim Iinf (fun k => D (κ k))
        let Pκ : ∀ o, MetricFlowPair.{u} (domainsκ o) := fun o => match o with
          | none => Pinf | some k => MetricFlowPair.ofConjugateHeatFlowSupport (μ (κ k))
        ∀ C1 : Correspondence.{u, v} (fun o => (Pκ o).flow) A,
          HEq C1 (Cκ.restrictSourceSupport (fun k => μ (κ k))) →
          let Ctκ : Correspondence.{u, v} (fun o => (Pκ o).flow) A := {
            Space := Ct.Space
            metric := Ct.metric
            times := fun o => Ct.times (Option.map κ o)
            subset_domain := by intro o; cases o <;> exact Ct.subset_domain _
            subset_ambient := fun o => Ct.subset_ambient (Option.map κ o)
            embedding := fun o => match o with
              | none => Ct.embedding none | some k => Ct.embedding (some (κ k))
            isometry_embedding := by intro o; cases o <;> exact Ct.isometry_embedding _ }
          ∀ (θ : ℕ → ℕ) (t : ∀ o, (Pκ (Option.map θ o)).times)
            (x : ∀ o, (Pκ (Option.map θ o)).flow.Slice (t o)),
            (Ctκ.reindex (Option.map θ)).PointConvergesWithin t x J₀ ↔
              (C1.reindex (Option.map θ)).PointConvergesWithin t x J₁ := by
  intro domains P full C C0 Ct heC0 hiff κ Cκ domainsκ Pκ C1 heC1 Ctκ θ tm xs
  have ht := (by
    as_aux_lemma =>
      exact hiff (κ ∘ θ)
        (fun o => match o with | none => tm none | some k => tm (some k))
        (fun o => match o with | none => xs none | some k => xs (some k)))
  have hs := (by
    as_aux_lemma =>
      exact sourceSupport_reindex_pointConvergesWithin_iff_of_heq
        Pinf F μ C C0 heC0 (κ ∘ θ)
        (fun o => match o with | none => tm none | some k => tm (some k))
        (xs none) (fun k => xs (some k)) J₁)
  have hs1 := (by
    as_aux_lemma =>
      exact sourceSupport_reindex_pointConvergesWithin_iff_of_heq
        Pinf (fun k => F (κ k)) (fun k => μ (κ k)) Cκ C1 heC1 θ tm
        (xs none) (fun k => xs (some k)) J₁)
  constructor
  · as_aux_lemma =>
      intro hx
      have hx' := (pointConvergesWithin_iff _ _ _ _).mp hx
      have hct : (Ct.reindex (Option.map (κ ∘ θ))).PointConvergesWithin
          (fun o => match o with | none => tm none | some k => tm (some k))
          (fun o => match o with | none => xs none | some k => xs (some k)) J₀ := by
        as_aux_lemma =>
          apply (pointConvergesWithin_iff _ _ _ _).mpr
          exact ⟨hx'.1, fun a b hab => hx'.2 a b hab⟩
      have hw := (pointConvergesWithin_iff _ _ _ _).mp (hs.mp (ht.mp hct))
      have hv : (Cκ.reindex (Option.map θ)).PointConvergesWithin tm
          (fun o => match o with | none => xs none | some k => (xs (some k)).val) J₁ := by
        as_aux_lemma =>
          apply (pointConvergesWithin_iff _ _ _ _).mpr
          exact ⟨hw.1, fun a b hab => hw.2 a b hab⟩
      have hu := (pointConvergesWithin_iff _ _ _ _).mp (hs1.mpr hv)
      apply (pointConvergesWithin_iff _ _ _ _).mpr
      exact ⟨hu.1, fun a b hab => hu.2 a b hab⟩
  · as_aux_lemma =>
      intro hx
      have hx' := (pointConvergesWithin_iff _ _ _ _).mp hx
      have hv := (by
        as_aux_lemma =>
          apply hs1.mp
          apply (pointConvergesWithin_iff _ _ _ _).mpr
          exact ⟨hx'.1, fun a b hab => hx'.2 a b hab⟩)
      have hw := (pointConvergesWithin_iff _ _ _ _).mp hv
      have hu := (by
        as_aux_lemma =>
          apply ht.mpr
          apply hs.mpr
          apply (pointConvergesWithin_iff _ _ _ _).mpr
          exact ⟨hw.1, fun a b hab => hw.2 a b hab⟩)
      have hu' := (pointConvergesWithin_iff _ _ _ _).mp hu
      apply (pointConvergesWithin_iff _ _ _ _).mpr
      exact ⟨hu'.1, fun a b hab => hu'.2 a b hab⟩

open Classical in
/-- The exact original-data atlas construction contract. -/
def CanonicalOriginalRadiusAtlas : Prop :=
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
            (∀ z : Pinf.flow.SpaceTime, (z.time : ℝ) < T →
              ∀ (t : ∀ k, (D (ρ k)).carrier) (x : ∀ k, M (ρ k)),
                Cρ.PointConvergesWithin
                  (fun o => match o with | none => z.time | some k => t k)
                  (fun o => match o with | none => z.point | some k => x k) ∅ →
                Tendsto (fun k => curvatureRadius (S (ρ k)) (x k) (t k)) atTop (𝓝 (R z))) ∧
            ∃ C' : Correspondence.{u, v} (fun o => (Pρ o).flow) Iinf,
              Setting Pρ C' {T} (bamlerHn n) ∧
              (∀ (θ : ℕ → ℕ) (t : ∀ o, (Pρ (Option.map θ o)).times)
                (x : ∀ o, (Pρ (Option.map θ o)).flow.Slice (t o)),
                (C'.reindex (Option.map θ)).PointConvergesWithin t x {T} ↔
                  (C1.reindex (Option.map θ)).PointConvergesWithin t x ∅) ∧
              ∃ (ι : Type) (_ : Countable ι) (Q : ι → ConvergenceChart Pρ C' {T}),
                let U := smoothSet C1 ∅ hI hIn hcompat ∩ {z | (z.time : ℝ) < T}
                IsOpen U ∧ (⋃ a, range (Q a).lim.toSpaceTime) = U ∧
                LocallyFinite (fun a =>
                  (Subtype.val : U → _) ⁻¹' range (Q a).lim.toSpaceTime) ∧
                (∀ a b, TransitionsTendstoId (Q a) (Q b)) ∧
                (∀ a b, HeatKernelPairTendsto (Q a) (Q b)) ∧
                (∀ a, TimewiseTendsto (Q a)) ∧ (∀ a, IsOpen (Q a).lim.times) ∧
                ∃ N : ι → ℕ,
                  ∃ hadm : ∀ a k, N a ≤ k →
                    interior (Q a).lim.times ⊆ ((Q a).chart k).openTimes,
                    let f : ∀ a, ℕ → (↥(interior (Q a).lim.times ∩ Iio T) ×
                        (Q a).lim.Carrier) → ℝ≥0∞ :=
                      fun a k z => if hk : N a ≤ k then
                        curvatureRadius (S (ρ k))
                          (((Q a).chart k).slice ⟨z.1, (hadm a k hk z.1.2.1).1⟩
                            ((Q a).toCarrier k z.2)).val z.1
                      else 0
                    let e : ∀ a, (↥(interior (Q a).lim.times ∩ Iio T) ×
                        (Q a).lim.Carrier) → Pinf.flow.SpaceTime :=
                      fun a z => (Q a).lim.toSpaceTime
                        (z.2, ⟨z.1, interior_subset z.1.2.1⟩)
                    let _ : UniformSpace ℝ≥0∞ := uniformSpaceOfCompactR1
                    ∀ a, Continuous (R ∘ e a) ∧
                      (∀ z, Tendsto (fun k => f a k z) atTop (𝓝 (R (e a z)))) ∧
                      ∀ K : Set (↥(interior (Q a).lim.times ∩ Iio T) × (Q a).lim.Carrier),
                        IsCompact K → TendstoUniformlyOn (f a) (R ∘ e a) atTop K

/-- Construct one canonical final family with its SAME radius and genuine atlas. -/
theorem exists_canonical_original_radius_atlas : CanonicalOriginalRadiusAtlas.{u, v} := by
  classical
  intro n instn M instTop instChart instMan instT2 instComp instConn Iinf FInf νInf
    hiInf hleftInf hHInf D S hi hreg hleft hf K hK T τ₀ Y hTInf hT hτ₀ hpoint
    hanchor hincl pInf p hN F μ sources domains P full C hdist
  let Pinf := MetricFlowPair.ofConjugateHeatFlowSupport νInf
  have hfullP : Pinf.IsFullyDefinedOn Iinf :=
    MetricFlowPair.isFullyDefinedOn_ofConjugateHeatFlowSupport νInf subset_rfl
  obtain ⟨σ, hσ, C0, heC0, _htC0, hconv0, hI, hIn, hc, R, hcont, hz, _hp, hlim, hfull⟩ :=
    exists_canonical_original_continuous_radius FInf νInf hiInf hleftInf hHInf
      S hi hreg hleft hf hK hTInf hT hτ₀ hpoint hanchor hincl pInf p hN C hdist
  let Cσ := reindexOriginalSources Pinf F μ σ C
  let domainsσ : Option ℕ → Set ℝ := fun o => o.elim Iinf (fun k => (D (σ k)).carrier)
  let Pσ : ∀ o, MetricFlowPair.{u} (domainsσ o) := fun o => match o with
    | none => Pinf | some k => sources (σ k)
  obtain ⟨Ct, hSt, hiff, κ, hκ, ι, hι, Q, hopenU, hcover, hLF,
      htrans, hheat, _htime, hopen, _hstable, hzfinal, hpfinal, _hsupported, hcharts⟩ :=
    exists_original_native_radius_atlas
      (fun k => S (σ k)) (fun k => hi (σ k)) (fun k => hleft (σ k))
      (fun k => hreg (σ k)) (fun k => hf (σ k)) (fun k => hK (σ k))
      (fun k => hT (σ k)) (fun k => p (σ k)) Pinf hfullP hiInf hleftInf hHInf hTInf hpoint
      C0 R hconv0 hlim hI hIn hc hz
  let ρ := σ ∘ κ
  have hρ : StrictMono ρ := hσ.comp hκ
  let Cρ := reindexOriginalSources Pinf F μ ρ C
  let domainsρ : Option ℕ → Set ℝ := fun o => o.elim Iinf (fun k => (D (ρ k)).carrier)
  let Pρ : ∀ o, MetricFlowPair.{u} (domainsρ o) := fun o => match o with
    | none => Pinf | some k => sources (ρ k)
  have hIρ : ∀ o, (Pρ o).times.OrdConnected := by
    intro o; cases o with
    | none => exact hI none
    | some k => exact hI (some (κ k))
  have hInρ : ∀ o, (Pρ o).times.Nontrivial := by
    intro o; cases o with
    | none => exact hIn none
    | some k => exact hIn (some (κ k))
  have hcρ : RegularPartsCompatible Pρ := by
    intro o; cases o with
    | none => exact hc none
    | some k => exact hc (some (κ k))
  obtain ⟨C1, heC1, htC1, hpair, hproject⟩ :=
    exists_restrictSourceSupport_pairConvergence Pinf (fun k => F (ρ k))
      (fun k => μ (ρ k)) Cρ
  have hcomp : reindexOriginalSources Pinf (fun k => F (σ k)) (fun k => μ (σ k)) κ Cσ =
      Cρ := reindexOriginalSources_comp Pinf F μ C σ κ
  let Ctρ : Correspondence.{u, v} (fun o => (Pρ o).flow) Iinf := {
    Space := Ct.Space
    metric := Ct.metric
    times := fun o => Ct.times (Option.map κ o)
    subset_domain := by intro o; cases o <;> exact Ct.subset_domain _
    subset_ambient := fun o => Ct.subset_ambient (Option.map κ o)
    embedding := fun o => match o with
      | none => Ct.embedding none | some k => Ct.embedding (some (κ k))
    isometry_embedding := by intro o; cases o <;> exact Ct.isometry_embedding _ }
  have hpointiff (θ : ℕ → ℕ) (tm : ∀ o, (Pρ (Option.map θ o)).times)
      (xs : ∀ o, (Pρ (Option.map θ o)).flow.Slice (tm o)) :
      (Ctρ.reindex (Option.map θ)).PointConvergesWithin tm xs {T} ↔
        (C1.reindex (Option.map θ)).PointConvergesWithin tm xs ∅ := by
    have he : HEq C1
        ((reindexOriginalSources Pinf (fun k => F (σ k)) (fun k => μ (σ k))
          κ Cσ).restrictSourceSupport (fun k => μ (ρ k))) := by
      rw [hcomp]
      exact heC1
    exact canonicalAtlas_pointIff Pinf (fun k => F (σ k)) (fun k => μ (σ k))
      Cσ C0 Ct heC0 hiff κ C1 he θ tm xs
  have hnative : smoothSet C1 ∅ hIρ hInρ hcρ =
      smoothSet (P := fun o => Pσ (Option.map κ o)) (Ct.reindex (Option.map κ)) {T}
        (fun o => hI (Option.map κ o)) (fun o => hIn (Option.map κ o))
        (fun o => hc (Option.map κ o)) := by
    as_aux_lemma =>
      ext z
      have hi0 := hpointiff id
      rw [Option.map_id] at hi0
      constructor
      · rintro ⟨w⟩
        have hw := (hi0 _ _).mpr w.converges
        exact ⟨{
          scale := w.scale
          scale_pos := w.scale_pos
          point := w.point
          converges := ⟨hw.1, fun a b hab => hw.2 a b hab⟩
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
          converges := (hi0 _ _).mp ⟨w.converges.1, fun a b hab => w.converges.2 a b hab⟩
          regular := w.regular
          unscathed := w.unscathed
          curvature := w.curvature
          volume := w.volume
          terminal := fun ht => ⟨(w.terminal ht).density, (w.terminal ht).noVanishing⟩ }⟩
  have hconv : MetricFlowPair.ConvergesWithinOnCompacts Pρ C1 ∅ := by
    as_aux_lemma =>
      apply hpair ∅
      intro a b hab
      refine ⟨?_, hρ.tendsto_atTop.eventually (hincl a b hab), ?_⟩
      · rw [sdiff_eq_empty.mpr hab, measure_empty]
      · have hh := ((hdist a b hab).comp hρ.tendsto_atTop).congr'
          (Eventually.of_forall fun k =>
            (fDistanceWithin_reindexOriginalSources_restrictTime
              Pinf F μ C ρ k (μ (ρ k)) Pinf.conjugate ∅ (Icc a b)).symm)
        simpa only [empty_inter] using hh
  have hfullρ (z : Pinf.flow.SpaceTime) (hzt : (z.time : ℝ) < T)
      (tm : ∀ k, (D (ρ k)).carrier) (xs : ∀ k, M (ρ k))
      (hx : Cρ.PointConvergesWithin
        (fun o => match o with | none => z.time | some k => tm k)
        (fun o => match o with | none => z.point | some k => xs k) ∅) :
      Tendsto (fun k => curvatureRadius (S (ρ k)) (xs k) (tm k)) atTop (𝓝 (R z)) := by
    as_aux_lemma =>
      apply tendsto_original_full_radius_reindex_of_universal
        (fun k => S (σ k)) (fun k => hi (σ k)) (fun k => hleft (σ k))
        (fun k => hf (σ k)) (fun k => hK (σ k)) (fun k => hT (σ k))
        (fun k => p (σ k)) Pinf hfullP hiInf hleftInf hHInf hTInf hpoint
        Cσ C0 heC0 hconv0 R hfull κ hκ z hzt tm xs
      rw [hcomp]
      exact hx
  have hStρ : Setting Pρ Ctρ {T} (bamlerHn n) := by
    as_aux_lemma =>
      have hs := hSt.comp_strictMono hκ
      refine {
        ordConnected := ?_
        fullyDefined := ?_
        almostAlwaysIntrinsic := hs.almostAlwaysIntrinsic
        hConcentrated := ?_
        leftOpen := ?_
        ambient := hs.ambient
        converges := ?_
        terminal := ?_ }
      · intro o; cases o with
        | none => exact hs.ordConnected none
        | some k => exact hs.ordConnected (some k)
      · intro o; cases o with
        | none => exact hs.fullyDefined none
        | some k => exact hs.fullyDefined (some k)
      · intro o; cases o with
        | none => exact hs.hConcentrated none
        | some k => exact hs.hConcentrated (some k)
      · intro o; cases o with
        | none => exact hs.leftOpen none
        | some k => exact hs.leftOpen (some k)
      · intro a b hab
        refine ⟨(hs.converges a b hab).1, (hs.converges a b hab).2.1, ?_⟩
        have he (k : ℕ) :
            (Ctρ.restrictTime (inter_subset_left : Iinf ∩ Icc a b ⊆ Iinf)).fDistanceWithin
              (some k) none (Pρ (some k)).conjugate Pinf.conjugate ({T} ∩ Icc a b) =
            ((Ct.reindex (Option.map κ)).restrictTime
              (inter_subset_left : Iinf ∩ Icc a b ⊆ Iinf)).fDistanceWithin
              (some k) none (Pρ (some k)).conjugate Pinf.conjugate ({T} ∩ Icc a b) := by
          apply le_antisymm
          · apply le_fDistanceWithin
            intro r B
            apply fDistanceWithin_le_of_comparison
            exact ⟨B.positive, B.exceptional, B.measurable_exceptional, B.exceptional_subset,
              B.retained, B.defined, B.coupling, B.isCoupling, B.volume_le, B.kernel_cost_le⟩
          · apply le_fDistanceWithin
            intro r B
            apply fDistanceWithin_le_of_comparison
            exact ⟨B.positive, B.exceptional, B.measurable_exceptional, B.exceptional_subset,
              B.retained, B.defined, B.coupling, B.isCoupling, B.volume_le, B.kernel_cost_le⟩
        exact (hs.converges a b hab).2.2.congr' (Eventually.of_forall fun k => (he k).symm)
      · intro tm htm
        refine ⟨(hs.terminal tm htm).1, ?_⟩
        intro o ho; cases o with
        | none => exact (hs.terminal tm htm).2 none ho
        | some k => exact (hs.terminal tm htm).2 (some k) ho
  let Qρ : ι → ConvergenceChart Pρ Ctρ {T} := fun a => {
    lim := (Q a).lim
    chart := (Q a).chart
    toCarrier := (Q a).toCarrier
    eventually_embedding := (Q a).eventually_embedding
    metric_tendsto := (Q a).metric_tendsto
    converges_iff := (Q a).converges_iff
    conjugate_tendsto := by
      intro θ hθ tm htm ν v J0 ht hd
      apply (Q a).conjugate_tendsto θ hθ tm htm
        (fun o => match o with | none => ν none | some k => ν (some k))
        (fun o => match o with | none => v none | some k => v (some k)) J0
      · intro a b hab; exact ht a b hab
      · intro o; cases o with
        | none => exact hd none
        | some k => exact hd (some k) }
  have heU : smoothSet C1 ∅ hIρ hInρ hcρ ∩ {z | (z.time : ℝ) < T} =
      smoothSet C0 ∅ hI hIn hc ∩ {z | (z.time : ℝ) < T} := by
    rw [hnative]
    exact _hstable
  refine ⟨ρ, hρ, C1, heC1, htC1, hconv, hIρ, hInρ, hcρ, R, hcont, ?_, ?_,
    ?_, hfullρ, Ctρ, hStρ, hpointiff, ι, hι, Qρ, ?_⟩
  · intro z hzt
    change R z = 0 ↔ z ∉ smoothSet C1 ∅ hIρ hInρ hcρ
    rw [hnative]; exact hzfinal z hzt
  · intro z hzt
    change 0 < R z ↔ z ∈ smoothSet C1 ∅ hIρ hInρ hcρ
    rw [hnative]; exact hpfinal z hzt
  · intro z hzt xs hx
    let tm : ∀ o, (Pρ o).times := fun o => match o with
      | none => z.time | some k => (xs k).time
    exact hfullρ z hzt (fun k => (xs k).time) (fun k => (xs k).point.val)
      ((hproject tm z.point (fun k => (xs k).point) ∅).mp hx)
  · have hop : IsOpen (smoothSet C1 ∅ hIρ hInρ hcρ ∩ {z | (z.time : ℝ) < T}) :=
      heU.symm ▸ hopenU
    have hcov : (⋃ a, range (Qρ a).lim.toSpaceTime) =
        smoothSet C1 ∅ hIρ hInρ hcρ ∩ {z | (z.time : ℝ) < T} := hcover.trans heU.symm
    have hlf : LocallyFinite (fun a =>
        (Subtype.val : ↥(smoothSet C1 ∅ hIρ hInρ hcρ ∩ {z | (z.time : ℝ) < T}) → _) ⁻¹'
          range (Qρ a).lim.toSpaceTime) := heU.symm ▸ hLF
    exact ⟨hop, hcov, hlf, htrans, hheat,
      (fun a => (Qρ a).timewise_tendsto hStρ), hopen, hcharts⟩
end RicciFlow.Bamler.Structure
