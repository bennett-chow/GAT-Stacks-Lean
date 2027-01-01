/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.CanonicalOriginalRadiusRegularAtlas
import RicciFlow.Bamler.Structure.OriginalUniversalRadiusSuperlevelCompactness
/-! # Full parabolic geometry and superlevels on the canonical original radius atlas
Retain the actual regular atlas and derive every time buffer for strict radius
superlevel compactness from the original source hypotheses.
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

private theorem canonicalRadius_time_buffers
    {I : Set ℝ} {D : ℕ → Set ℝ} {T τ : ℝ}
    (hi : ∀ k, (D k).OrdConnected) (hT : ∀ k, IsGreatest (D k) T)
    (hleft : ∀ t ∈ I, ∃ s ∈ I, s < t) (hτ : 0 < τ)
    (hanchor : ∀ᶠ k in atTop, T - τ ∈ D k)
    (hincl : ∀ a b, Icc a b ⊆ I → ∀ᶠ k in atTop, Icc a b ⊆ D k)
    (m : ℝ≥0) (hb : T - m ∈ I) :
    ∃ a : ℝ, ∃ m₁ δ : ℝ≥0,
      0 < δ ∧ m < m₁ ∧ (∀ᶠ k in atTop, Icc a T ⊆ D k) ∧
      a ≤ T - m₁ - 2 * δ ∧ (δ : ℝ) ≤ τ ∧ a ≤ T - τ ∧ T - m₁ ∈ I := by
  obtain ⟨q, hq, hqm⟩ := hleft _ hb
  obtain ⟨r, hr, hrq⟩ := hleft _ hq
  let m₁ : ℝ≥0 := ⟨T - q, sub_nonneg.mpr
    (hqm.le.trans (sub_le_self _ m.coe_nonneg))⟩
  let δ : ℝ≥0 := ⟨min (τ / 2) ((q - r) / 4), by positivity⟩
  have hδ : 0 < δ := by
    change 0 < min (τ / 2) ((q - r) / 4)
    exact lt_min (by positivity) (by linarith only [hrq])
  have hm : m < m₁ := by
    change (m : ℝ) < T - q
    linarith only [hqm]
  have hdq : (δ : ℝ) ≤ (q - r) / 4 := min_le_right _ _
  have hdt : (δ : ℝ) ≤ τ / 2 := min_le_left _ _
  have hrD : ∀ᶠ k in atTop, r ∈ D k := by
    have hrr : Icc r r ⊆ I := by simpa only [Icc_self, singleton_subset_iff] using hr
    exact (hincl r r hrr).mono fun _ hk => hk ⟨le_rfl, le_rfl⟩
  refine ⟨min r (T - τ), m₁, δ, hδ, hm, ?_, ?_, ?_, min_le_right _ _, ?_⟩
  · filter_upwards [hrD, hanchor] with k hkr hka
    have hmin : min r (T - τ) ∈ D k := by
      rcases le_total r (T - τ) with hh | hh
      · simpa only [min_eq_left hh] using hkr
      · simpa only [min_eq_right hh] using hka
    exact (hi k).out hmin (hT k).1
  · change min r (T - τ) ≤ T - (T - q) - 2 * (δ : ℝ)
    linarith only [min_le_left r (T - τ), hdq, hrq]
  · linarith only [hdt, hτ]
  · change T - (T - q) ∈ I
    simpa only [sub_sub_cancel] using hq

open Classical in
/-- Same canonical radius atlas with full parabolic geometry and compact superlevels. -/
def CanonicalOriginalRadiusGeometricAtlas : Prop :=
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
    (pInf : (MetricFlowPair.ofConjugateHeatFlowSupport νInf).flow.Slice ⟨T, hTInf.1⟩) (p : ∀ k, M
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
            (∀ {W : Set ℝ}, W.OrdConnected → W ⊆ Iio T →
              ∀ γ : ℝ → Pinf.flow.regularPart,
                (Pinf.flow.regularPartSpacetime (hI none) (hIn none)
                  (hcompat none)).IsWorldlineOn γ W →
              let r : W → ℝ≥0∞ := fun s => R (γ s).val
              let Cn : ℝ≥0 := ⟨2 * ((n : ℝ) ^ 2 + 1), by positivity⟩
              (∀ s t : W, r s ^ (2 : ℕ) ≤ r t ^ (2 : ℕ) + (Cn : ℝ≥0∞) * edist s t) ∧
              (∀ s t : W, r s = ⊤ ↔ r t = ⊤) ∧
              ∀ s : W, r s ≠ ⊤ →
                (∀ t : W, r t ≠ ⊤) ∧
                LipschitzWith Cn (fun t : W => (r t).toReal ^ (2 : ℕ)) ∧
                (∀ a b : W,
                  |(r b).toReal ^ (2 : ℕ) - (r a).toReal ^ (2 : ℕ)| ≤
                    (Cn : ℝ) * |(b : ℝ) - (a : ℝ)|) ∧
                ∀ a : W,
                  let minus : ℝ → ℝ := fun t => (r a).toReal ^ (2 : ℕ) - (Cn : ℝ) * (t - a)
                  let plus : ℝ → ℝ := fun t => (r a).toReal ^ (2 : ℕ) + (Cn : ℝ) * (t - a)
                  ContDiff ℝ ∞ minus ∧ ContDiff ℝ ∞ plus ∧
                  minus a = (r a).toReal ^ (2 : ℕ) ∧ plus a = (r a).toReal ^ (2 : ℕ) ∧
                  HasDerivAt minus (-(Cn : ℝ)) a ∧ HasDerivAt plus (Cn : ℝ) a ∧
                  (∀ t : W, t ≤ a → plus t ≤ (r t).toReal ^ (2 : ℕ) ∧
                    (r t).toReal ^ (2 : ℕ) ≤ minus t) ∧
                  (∀ t : W, a ≤ t → minus t ≤ (r t).toReal ^ (2 : ℕ) ∧
                    (r t).toReal ^ (2 : ℕ) ≤ plus t)) ∧
            (∀ xInf : Pinf.flow.SpaceTime,
              xInf ∈ smoothSet C1 ∅ hI hIn hcompat → (xInf.time : ℝ) < T →
              ∃ h : xInf ∈ Pinf.flow.regularPart,
                ∃ Tstar ∈ Ioc 0 (T - xInf.time),
                  ENNReal.ofReal Tstar ≤ (R xInf) ^ (2 : ℕ) ∧
                  let 𝓢 := Pinf.flow.regularPartSpacetime (hI none) (hIn none) (hcompat none)
                  Subtype.val '' 𝓢.extendedOpenParabolicNbhd ⟨xInf, h⟩ (R xInf) Tstar ⊆
                    smoothSet C1 ∅ hI hIn hcompat ∧
                  𝓢.IsExtendedOpenUnscathed ⟨xInf, h⟩ (R xInf) Tstar ∧
                  𝓢.RmBoundedOn (𝓢.extendedOpenParabolicNbhd ⟨xInf, h⟩ (R xInf) Tstar)
                    (((R xInf) ^ (2 : ℕ))⁻¹).toReal ∧
                  (ENNReal.ofReal Tstar < (R xInf) ^ (2 : ℕ) →
                    (xInf.time : ℝ) + Tstar < T →
                    (∀ z ∈ 𝓢.extendedOpenParabolicNbhd ⟨xInf, h⟩ (R xInf) Tstar,
                      (xInf.time : ℝ) + Tstar ∉ 𝓢.survivalTimes z) ∧
                    ∀ xt : Pinf.flow.SpaceTime, (xInf.time : ℝ) + Tstar < xt.time →
                      ∀ R' : ℝ, ENNReal.ofReal R' < R xInf →
                        𝓢.SupTendstoZero (𝓢.sliceBall ⟨xInf, h⟩ R')
                          ((xInf.time : ℝ) + Tstar)
                          (fun z => Pinf.flow.regularPartHeatKernel xt z.val))) ∧
            (∀ A m θ : ℝ≥0, 0 < θ → ∀ hb : T - m ∈ Pinf.times,
              ∀ t : ℝ, T - m ≤ t → t < T →
                let 𝓢 := Pinf.flow.regularPartSpacetime (hI none) (hIn none) (hcompat none)
                let x₀ : Pinf.flow.SpaceTime := ⟨⟨T, hTInf.1⟩, pInf⟩
                let V : Set Pinf.flow.regularPart := {q |
                  ENNReal.ofReal (θ : ℝ) < R q.val ∧
                  q.val ∈ Pinf.flow.parabolicNeighborhood x₀ A m 0 hb ∧ q ∈ 𝓢.slice t}
                (∃ Z : Set Pinf.flow.regularPart, Z ⊆ V ∧ Z.Finite ∧
                  V ⊆ ⋃ q ∈ Z, 𝓢.sliceBall q ((θ : ℝ) / 2)) ∧
                IsCompact (closure (((↑) : 𝓢.slice t → Pinf.flow.regularPart) ⁻¹' V))) ∧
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
                (∀ x ∈ U,
                  ∃ a : ι, ∃ q : (Q a).lim.Carrier,
                    ∃ t₀ : ↥(interior (Q a).lim.times ∩ Iio T),
                      (Q a).lim.toSpaceTime (q, ⟨t₀, interior_subset t₀.2.1⟩) = x ∧
                      (t₀ : ℝ) = (x.time : ℝ) ∧ x ∈ Pinf.flow.regularPart ∧
                      (R x = ⊤ → ∃ V : Set Pinf.flow.SpaceTime,
                        IsOpen V ∧ x ∈ V ∧
                          V ⊆ Pinf.flow.regularPart ∩ {z | (z.time : ℝ) < T} ∧
                          ∀ z ∈ V, R z = ⊤) ∧
                      (R x ≠ ⊤ →
                        let χ := extChartAt (𝓡 (Q a).lim.dim) q
                        let Ψ : (↥(interior (Q a).lim.times ∩ Iio T) ×
                            EuclideanSpace ℝ (Fin (Q a).lim.dim)) → Pinf.flow.SpaceTime :=
                          fun z => (Q a).lim.toSpaceTime
                            (χ.symm z.2, ⟨z.1, interior_subset z.1.2.1⟩)
                        ∃ L : ℝ≥0, ∃ V : Set (↥(interior (Q a).lim.times ∩ Iio T) ×
                            EuclideanSpace ℝ (Fin (Q a).lim.dim)),
                          IsOpen V ∧ (t₀, χ q) ∈ V ∧ V ⊆ univ ×ˢ χ.target ∧
                            IsOpen (Ψ '' V) ∧ x ∈ Ψ '' V ∧
                            Ψ '' V ⊆ Pinf.flow.regularPart ∩ {z | (z.time : ℝ) < T} ∧
                            (∀ z ∈ V, χ.symm z.2 ∈ χ.source ∧
                              ((Ψ z).time : ℝ) = (z.1 : ℝ) ∧
                              0 < R (Ψ z) ∧ R (Ψ z) ≠ ⊤) ∧
                            LipschitzOnWith L (fun z => (R (Ψ z)).toReal) V)) ∧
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

/-- Assemble the original geometric radius packet with internally derived time buffers. -/
theorem exists_canonical_original_radius_geometric_atlas :
    CanonicalOriginalRadiusGeometricAtlas.{u, v} := by
  classical
  intro n instn M instTop instChart instMan instT2 instComp instConn Iinf FInf νInf
    hfuture hiInf hleftInf hHInf D S hi hreg hleft hf K hK T τ₀ Y hTInf hT hτ₀ hpoint
    hanchor hincl pInf p hN F μ sources domains P full C hdist
  let Pinf := MetricFlowPair.ofConjugateHeatFlowSupport νInf
  obtain ⟨ρ, hρ, C1, heC1, htC1, hconv, hI, hIn, hc, R, hcont, hz, hp,
      hlim, hfull, hslice, hworld, hatlas⟩ :=
    exists_canonical_original_radius_regular_atlas
      FInf νInf hfuture hiInf hleftInf hHInf
      S hi hreg hleft hf hK hTInf hT hτ₀ hpoint hanchor hincl pInf p hN C hdist
  have hfullP : Pinf.IsFullyDefinedOn Iinf :=
    MetricFlowPair.isFullyDefinedOn_ofConjugateHeatFlowSupport νInf subset_rfl
  let Cρ := reindexOriginalSources Pinf F μ ρ C
  have hinclρ (a b : ℝ) (hab : Icc a b ⊆ Iinf) :
      ∀ᶠ k in atTop, Icc a b ⊆ (D (ρ k)).carrier :=
    hρ.tendsto_atTop.eventually (hincl a b hab)
  have hdistρ (a b : ℝ) (hab : Icc a b ⊆ Iinf) :
      Tendsto (fun k =>
        (Cρ.restrictTime (inter_subset_left : Iinf ∩ Icc a b ⊆ Iinf)).fDistanceWithin
          (some k) none (μ (ρ k)) Pinf.conjugate ∅) atTop (𝓝 0) := by
    exact ((hdist a b hab).comp hρ.tendsto_atTop).congr'
      (Eventually.of_forall fun k =>
        (fDistanceWithin_reindexOriginalSources_restrictTime
          Pinf F μ C ρ k (μ (ρ k)) Pinf.conjugate ∅ (Icc a b)).symm)
  have hgeom := (original_universal_radius_regular_parabolic_geometry
    (fun k => S (ρ k)) (fun k => hi (ρ k)) (fun k => hreg (ρ k))
    (fun k => hleft (ρ k)) (fun k => hf (ρ k)) (fun k => hK (ρ k)) hτ₀
    (fun k => hT (ρ k)) (fun k => p (ρ k))
    (hρ.tendsto_atTop.eventually hanchor) (hρ.tendsto_atTop.eventually hN)
    Pinf hfullP hiInf hleftInf hHInf hTInf hpoint Cρ C1 heC1 hI hIn hc
    hinclρ hdistρ R hlim).2
  obtain ⟨Cs, hSs, _hifs, _hsm, _hpts, _hpts0, hcompact⟩ :=
    exists_original_radius_superlevel_compactness_setting
      (fun k => S (ρ k)) (fun k => hi (ρ k)) (fun k => hreg (ρ k))
      (fun k => hleft (ρ k)) (fun k => hf (ρ k)) (fun k => hK (ρ k))
      (fun k => hT (ρ k)) (fun k => p (ρ k))
      Pinf hfullP hiInf hleftInf hHInf hTInf hpoint pInf
      Cρ C1 heC1 hI hIn hc hinclρ hdistρ R (fun z hzt hn => (hz z hzt).mpr hn) hlim
  refine ⟨ρ, hρ, C1, heC1, htC1, hconv, hI, hIn, hc, R, hcont, hz, hp,
    hlim, hfull, hslice, hworld, ?_, ?_, hatlas⟩
  · intro x hx hxt
    exact hgeom x hx hxt ((hp x hxt).mpr hx)
  · intro A m θ hθ hb t ht htt
    obtain ⟨a, m₁, δ, hδ, hm, hslab, hwait, hδτ, hpast, hb₁⟩ :=
      canonicalRadius_time_buffers (fun k => hi (ρ k)) (fun k => hT (ρ k))
        hleftInf hτ₀ (hρ.tendsto_atTop.eventually hanchor) hinclρ m hb
    have hA : A + θ / 4 < A + θ / 4 + 1 := lt_add_one _
    exact hcompact A (A + θ / 4 + 1) m m₁ δ θ hδ hθ hA hm hslab hwait hδτ hpast
      (hρ.tendsto_atTop.eventually hN) hb₁ t ht htt
end RicciFlow.Bamler.Structure
