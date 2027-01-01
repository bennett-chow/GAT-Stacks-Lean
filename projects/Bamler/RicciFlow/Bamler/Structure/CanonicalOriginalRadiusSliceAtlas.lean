/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.CanonicalOriginalRadiusAtlas
import RicciFlow.Bamler.MetricFlow.OriginalUniversalRadiusSliceLipschitz
/-! # Slice estimates for the same canonical original radius atlas
The source's future-continuous limit assumption gives coefficient-one slice
bounds for the actual final radius, preserving the complete atlas packet.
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

private theorem canonicalSlice_terminal_iff
    {I : Option ℕ → Set ℝ} {F : ∀ o, MetricFlow.{u} (I o)} {A J : Set ℝ}
    (C : MetricFlow.Correspondence.{u, v} F A)
    (t : ∀ o, I o) (x : ∀ o, (F o).Slice (t o)) {T : ℝ} (ht : (t none : ℝ) ≤ T) :
    C.PointConvergesWithin t x (insert T J) ↔ C.PointConvergesWithin t x J := by
  unfold MetricFlow.Correspondence.PointConvergesWithin
    MetricFlow.Correspondence.MeasureConvergesWithin
    MetricFlow.Correspondence.ConjugateFlowConvergesWithinOnCompacts
  apply and_congr_right
  intro _
  apply forall_congr'
  intro a
  apply forall_congr'
  intro b
  apply forall_congr'
  intro hab
  have heq : (insert T J) ∩ Icc a b = J ∩ Icc a b := by
    ext z
    constructor
    · rintro ⟨hz, hzw⟩
      rcases hz with rfl | hz
      · exact False.elim ((lt_irrefl _) ((hab hzw).2.trans_le ht))
      · exact ⟨hz, hzw⟩
    · exact fun hz => ⟨Or.inr hz.1, hz.2⟩
  rw [heq]

open Classical in
/-- Full original-data atlas contract with the source future-continuity hypothesis. -/
def CanonicalOriginalRadiusAtlasWithSliceEstimates : Prop :=
  ∀
    {n : ℕ} [NeZero n]
    {M : ℕ → Type u} [∀ k, TopologicalSpace (M k)]
    [∀ k, ChartedSpace (EuclideanSpace ℝ (Fin n)) (M k)]
    [∀ k, IsManifold (𝓡 n) ∞ (M k)] [∀ k, T2Space (M k)]
    [∀ k, CompactSpace (M k)] [∀ k, ConnectedSpace (M k)]
    {Iinf : Set ℝ} (FInf : MetricFlow.{u} Iinf) (νInf : FInf.ConjugateHeatFlow)
    (_hfuture : (MetricFlowPair.ofConjugateHeatFlowSupport νInf).flow.IsFutureContinuous)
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
            (∀ t : Pinf.times, (t : ℝ) < T →
              let r : Pinf.flow.Slice t → ℝ≥0∞ :=
                fun x => R (⟨t, x⟩ : Pinf.flow.SpaceTime)
              (∀ x y : Pinf.flow.Slice t,
                r x ≤ r y + edist x y ∧ r y ≤ r x + edist y x) ∧
              (∀ x y : Pinf.flow.Slice t, r x = ⊤ ↔ r y = ⊤) ∧
              (∀ x₀ : Pinf.flow.Slice t, r x₀ ≠ ⊤ →
                (∀ x : Pinf.flow.Slice t, r x ≠ ⊤) ∧
                LipschitzWith 1 (fun x : Pinf.flow.Slice t => (r x).toReal) ∧
                ∀ x y : Pinf.flow.Slice t,
                  |(r x).toReal - (r y).toReal| ≤ dist x y)) ∧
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

/-- Construct the canonical radius atlas with coefficient-one actual slice estimates. -/
theorem exists_canonical_original_radius_atlas_with_slice_estimates :
    CanonicalOriginalRadiusAtlasWithSliceEstimates.{u, v} := by
  classical
  intro n instn M instTop instChart instMan instT2 instComp instConn Iinf FInf νInf
    hfuture hiInf hleftInf hHInf D S hi hreg hleft hf K hK T τ₀ Y hTInf hT hτ₀ hpoint
    hanchor hincl pInf p hN F μ sources domains P full C hdist
  let Pinf := MetricFlowPair.ofConjugateHeatFlowSupport νInf
  obtain ⟨ρ, hρ, C1, heC1, htC1, hconv, hI, hIn, hc, R, hcont, hz, hp,
      hlim, hfull, hatlas⟩ :=
    exists_canonical_original_radius_atlas FInf νInf hiInf hleftInf hHInf
      S hi hreg hleft hf hK hTInf hT hτ₀ hpoint hanchor hincl pInf p hN C hdist
  let domainsρ : Option ℕ → Set ℝ := fun o => o.elim Iinf (fun k => (D (ρ k)).carrier)
  let Pρ : ∀ o, MetricFlowPair.{u} (domainsρ o) := fun o => match o with
    | none => Pinf | some k => sources (ρ k)
  obtain ⟨Ct, hSt, hiff, ι, hι, Q, hop, hcov, hlf, htrans, hheat, htime, hopen, hcharts⟩ :=
    hatlas
  have hdata (z : Pinf.flow.SpaceTime) (hzt : (z.time : ℝ) < T)
      (xs : ∀ k, (Pρ (some k)).flow.SpaceTime)
      (hx : Ct.PointConvergesWithin (fun o => (extend (P := Pρ) z xs o).time)
        (fun o => (extend (P := Pρ) z xs o).point) ∅) :
      Tendsto (fun k => curvatureRadius (S (ρ k)) (xs k).point.val (xs k).time)
        atTop (𝓝 (R z)) := by
    have hh := hiff id
    rw [Option.map_id] at hh
    have hxT : Ct.PointConvergesWithin
        (fun o => (extend (P := Pρ) z xs o).time)
        (fun o => (extend (P := Pρ) z xs o).point) {T} := by
      simpa only [insert_empty_eq] using (canonicalSlice_terminal_iff Ct _ _ hzt.le).mpr hx
    have hw := (hh _ _).mp ⟨hxT.1, fun a b hab => hxT.2 a b hab⟩
    exact hlim z hzt xs ⟨hw.1, fun a b hab => hw.2 a b hab⟩
  have hcover (z : Pinf.flow.SpaceTime) (hzU : z ∈ smoothSet C1 ∅ hI hIn hc)
      (hzt : (z.time : ℝ) < T) :
      ∃ a : ι, ∃ q : (Q a).lim.Carrier, ∃ t : (Q a).lim.times,
        (t : ℝ) ∈ interior (Q a).lim.times ∧ (Q a).lim.toSpaceTime (q, t) = z := by
    have hh : z ∈ ⋃ a, range (Q a).lim.toSpaceTime := hcov.symm ▸ ⟨hzU, hzt⟩
    obtain ⟨a, q, hq⟩ := mem_iUnion.mp hh
    refine ⟨a, q.1, q.2, ?_, hq⟩
    rw [(hopen a).interior_eq]
    exact q.2.2
  have hslice := original_radius_slice_lipschitz_of_universal_convergence
    (fun k => S (ρ k)) (fun k => hi (ρ k)) (fun k => hleft (ρ k))
    (fun k => hreg (ρ k)) (fun k => hf (ρ k)) (fun k => hK (ρ k))
    (fun k => hT (ρ k)) (fun k => p (ρ k)) Pinf hTInf hpoint hfuture Ct hSt Q R hdata
    (smoothSet C1 ∅ hI hIn hc) hcont (fun z hzt hnot => (hz z hzt).mpr hnot) hcover
  exact ⟨ρ, hρ, C1, heC1, htC1, hconv, hI, hIn, hc, R, hcont, hz, hp, hlim, hfull,
    hslice, Ct, hSt, hiff, ι, hι, Q, hop, hcov, hlf, htrans, hheat, htime, hopen, hcharts⟩
end RicciFlow.Bamler.Structure
