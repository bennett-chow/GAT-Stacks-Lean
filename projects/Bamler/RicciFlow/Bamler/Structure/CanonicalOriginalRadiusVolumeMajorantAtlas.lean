/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.CanonicalOriginalRadiusSourceCoverAtlas
import RicciFlow.Bamler.Structure.FinitePStarCoverSliceMeasureOriginalLimit
import RicciFlow.Bamler.Structure.OriginalSmoothLimitDimension
import RicciFlow.Bamler.MetricFlow.SmoothSetOpenness
import Mathlib.MeasureTheory.Integral.Bochner.Set
/-! # Integrable sublevel-volume majorants on the same canonical radius atlas -/
set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory MeasureTheory.ProbabilityMeasure
open DifferentialGeometry.Integral.Measure RicciFlow.Bamler.Volume
open scoped ENNReal NNReal Topology BigOperators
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


/-- The same full canonical radius atlas with physical dimension and integrable volume bounds. -/
def CanonicalOriginalRadiusVolumeMajorantAtlas (n Δ : ℕ) [NeZero n] : Prop :=
  ∃ r₀ C₀ : C((ℝ × Ioi (0 : ℝ)) × (ℝ≥0 × ℝ≥0) × Ioi (0 : ℝ), ℝ),
    (∀ q, r₀ q ∈ Ioo (0 : ℝ) 1 ∧ 1 < C₀ q) ∧
  ∀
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
            (∀ (A Tm : ℝ≥0) (η : Ioi (0 : ℝ)),
              T - (Tm : ℝ) - (η : ℝ) ^ 2 ∈ Pinf.times →
              ∀ (r : ℝ≥0), (r : ℝ) ∈ Ioc (0 : ℝ)
                (r₀ ((Y, ⟨τ₀, _hτ₀⟩), (A, Tm), η)) →
              ∀ hbase : T - (Tm : ℝ) ∈ Pinf.times,
              let V : Set Pinf.flow.SpaceTime :=
                {z | (z.time : ℝ) < T ∧ R z ≤ (r : ℝ≥0∞)} ∩
                  Pinf.flow.parabolicNeighborhood ⟨⟨T, hTInf.1⟩, pInf⟩ A Tm 0 hbase
              ∃ c : Finset Pinf.flow.SpaceTime, (c : Set _) ⊆ V ∧
                (c.card : ℝ) ≤ C₀ ((Y, ⟨τ₀, _hτ₀⟩), (A, Tm), η) *
                  (r : ℝ) ^ (-(n : ℝ) - 2 + (Δ : ℝ) - (η : ℝ)) ∧
                ∀ z ∈ V, ∃ q ∈ c,
                  ∃ hq : (q.time : ℝ) - (r ^ 2 : ℝ≥0) ∈ Pinf.times,
                    z ∈ Pinf.flow.parabolicNeighborhood q r (r ^ 2) (r ^ 2) hq) ∧
            (∀ z ∈ smoothSet C1 ∅ hI hIn hcompat, (z.time : ℝ) < T →
              Pinf.flow.HasLocalDimension z n) ∧
            (∀ (A Tm : ℝ≥0) (η : Ioi (0 : ℝ)),
              T - (Tm : ℝ) - (η : ℝ) ^ 2 ∈ Pinf.times →
              ∀ (r : ℝ≥0), (r : ℝ) ∈ Ioc (0 : ℝ)
                (r₀ ((Y, ⟨τ₀, _hτ₀⟩), (A, Tm), η)) →
              ∀ hbase : T - (Tm : ℝ) ∈ Pinf.times,
              let E : Set Pinf.flow.regularPart := {z |
                (z.val.time : ℝ) < T ∧ 0 < R z.val ∧ R z.val ≤ (r : ℝ≥0∞) ∧
                z.val ∈ Pinf.flow.parabolicNeighborhood ⟨⟨T, hTInf.1⟩, pInf⟩ A Tm 0 hbase}
              ∃ b : ℝ → ℝ, Integrable b ∧ (∀ t, 0 ≤ b t) ∧
                (∀ t, b t ≤ C₀ ((Y, ⟨τ₀, _hτ₀⟩), (A, Tm), η) *
                  (r : ℝ) ^ ((Δ : ℝ) - 2 - (η : ℝ))) ∧
                (∫ t, b t) ≤ C₀ ((Y, ⟨τ₀, _hτ₀⟩), (A, Tm), η) *
                  (r : ℝ) ^ ((Δ : ℝ) - (η : ℝ)) ∧
                ∀ t : ℝ,
                  let : SigmaCompactSpace (SliceManifold Pinf.flow t n) :=
                    SliceManifold.sigmaCompactSpace (hI none) (hIn none)
                  let μ := riemannianVolumeMeasure (𝓡 n) (SliceManifold Pinf.flow t n)
                    (SliceManifold.metric Pinf.flow t n)
                  μ ((SliceManifold.val : SliceManifold Pinf.flow t n →
                    Pinf.flow.regularPart) ⁻¹' E) ≤ ENNReal.ofReal (b t)) ∧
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

private theorem finite_interval_indicator_sum_spec
    {ι : Type*} [Fintype ι] (s : ι → ℝ) (r V : ℝ) (hV : 0 ≤ V) :
    let b : ℝ → ℝ := fun t => ∑ i : ι,
      (Icc (s i - r ^ 2) (s i + r ^ 2)).indicator (fun _ : ℝ => V) t
    Integrable b ∧ (∀ t, 0 ≤ b t) ∧ (∀ t, b t ≤ (Fintype.card ι : ℝ) * V) ∧
      (∫ t, b t) = (Fintype.card ι : ℝ) * (2 * r ^ 2) * V ∧
      ∀ t, ENNReal.ofReal (b t) = ∑ i : ι,
        (Icc (s i - r ^ 2) (s i + r ^ 2)).indicator (fun _ : ℝ => ENNReal.ofReal V) t := by
  classical
  intro b
  let f : ι → ℝ → ℝ := fun i =>
    (Icc (s i - r ^ 2) (s i + r ^ 2)).indicator (fun _ : ℝ => V)
  have hf (i : ι) : Integrable (f i) :=
    (integrableOn_const (by simp) :
      IntegrableOn (fun _ : ℝ => V) (Icc (s i - r ^ 2) (s i + r ^ 2))).integrable_indicator
      measurableSet_Icc
  have hf0 (i : ι) (t : ℝ) : 0 ≤ f i t := by
    by_cases ht : t ∈ Icc (s i - r ^ 2) (s i + r ^ 2) <;> simp [f, ht, hV]
  have hfV (i : ι) (t : ℝ) : f i t ≤ V := by
    by_cases ht : t ∈ Icc (s i - r ^ 2) (s i + r ^ 2) <;> simp [f, ht, hV]
  have hint (i : ι) : (∫ t, f i t) = (2 * r ^ 2) * V := by
    dsimp only [f]
    rw [integral_indicator_const _ measurableSet_Icc,
      Real.volume_real_Icc_of_le (by nlinarith only [sq_nonneg r])]
    simp only [smul_eq_mul]
    ring
  refine ⟨integrable_finsetSum Finset.univ (fun i _ => hf i),
    fun t => Finset.sum_nonneg (fun i _ => hf0 i t), ?_, ?_, ?_⟩
  · intro t
    have h := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hfV i t)
    simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using h
  · change (∫ t, ∑ i : ι, f i t) = _
    rw [integral_finsetSum Finset.univ (fun i _ => hf i)]
    simp only [hint, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    ring
  · intro t
    change ENNReal.ofReal (∑ i : ι, f i t) = _
    rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => hf0 i t)]
    apply Finset.sum_congr rfl
    intro i _
    by_cases ht : t ∈ Icc (s i - r ^ 2) (s i + r ^ 2) <;> simp [f, ht]


/-- Derive actual integrable sublevel-volume majorants while preserving the entire radius atlas. -/
theorem CanonicalSplittingRegularity.exists_canonical_original_radius_volume_majorant_atlas
    {n Δ : ℕ} [NeZero n] (h : CanonicalSplittingRegularity.{u} n Δ)
    (hΔ : Δ ∈ Icc 1 4) : CanonicalOriginalRadiusVolumeMajorantAtlas.{u, v} n Δ := by
  classical
  obtain ⟨r₀, C₀, hpos, hcover⟩ := h.exists_canonical_original_radius_source_cover_atlas hΔ
  let Vn := transportSliceVolumeConstant n 2 2 2 1
  have hVn : 1 < Vn := one_lt_transportSliceVolumeConstant n 2 2 2 (by norm_num)
  have hVn0 : 0 < Vn := lt_trans zero_lt_one hVn
  let r₁ : C((ℝ × Ioi (0 : ℝ)) × (ℝ≥0 × ℝ≥0) × Ioi (0 : ℝ), ℝ) :=
    ⟨fun q => min (r₀ q) ((q.2.2 : ℝ) / 2), by fun_prop⟩
  let C₁ : C((ℝ × Ioi (0 : ℝ)) × (ℝ≥0 × ℝ≥0) × Ioi (0 : ℝ), ℝ) :=
    ⟨fun q => C₀ q * (2 * Vn), by fun_prop⟩
  have hC (q) : C₀ q ≤ C₁ q := by
    change C₀ q ≤ C₀ q * (2 * Vn)
    simpa only [mul_one] using mul_le_mul_of_nonneg_left
      (show (1 : ℝ) ≤ 2 * Vn by linarith only [hVn])
      (le_trans zero_le_one (hpos q).2.le)
  refine ⟨r₁, C₁, ?_, ?_⟩
  · intro q
    refine ⟨⟨lt_min (hpos q).1.1 (div_pos q.2.2.property (by norm_num)),
      (min_le_left _ _).trans_lt (hpos q).1.2⟩, ?_⟩
    exact (hpos q).2.trans_le (hC q)
  intro M _ _ _ _ _ _ Iinf FInf νInf hfuture hiInf hleftInf hHInf D S hi hreg hleft hf
    K hK T τ₀ Y hTInf hT hτ₀ hpoint hanchor hincl pInf p hN F μ sources domains P full C hdist
  let Pinf := MetricFlowPair.ofConjugateHeatFlowSupport νInf
  obtain ⟨ρ, hρ, C1, heC1, htC1, hconv, hI, hIn, hc, R, hcont, hz, hp,
      hlim, hfull, hslice, hworld, hgeom, hcompact, hcov, C', hS, hpt, hatlas⟩ :=
    hcover FInf νInf hfuture hiInf hleftInf hHInf
      S hi hreg hleft hf hK hTInf hT hτ₀ hpoint hanchor hincl pInf p hN C hdist
  have hb := hpt id
  rw [Option.map_id] at hb
  have hsmooth : smoothSet C' {T} hI hIn hc = smoothSet C1 ∅ hI hIn hc :=
    smoothSet_congr_pointConvergence C' C1 hI hIn hc hb
  have hdim : ∀ z ∈ smoothSet C1 ∅ hI hIn hc, (z.time : ℝ) < T →
      Pinf.flow.HasLocalDimension z n := by
    intro z hzs hzt
    apply (original_smoothSet_hasLocalDimension_and_slice_coverage
      (fun k => S (ρ k)) (fun k => hi (ρ k)) (fun k => hf (ρ k))
      (fun k => hK (ρ k)) (fun k => hT (ρ k)) (fun k => p (ρ k))
      Pinf hTInf.1 C' hS).1 z ?_ hzt
    change z ∈ smoothSet C' {T} hI hIn hc
    rwa [hsmooth]
  refine ⟨ρ, hρ, C1, heC1, htC1, hconv, hI, hIn, hc, R, hcont, hz, hp,
    hlim, hfull, hslice, hworld, hgeom, hcompact, ?_, hdim, ?_, C', hS, hpt, hatlas⟩
  · intro A Tm η hpast r hr hbase
    have hro : (r : ℝ) ≤ r₀ ((Y, ⟨τ₀, hτ₀⟩), (A, Tm), η) :=
      hr.2.trans (min_le_left _ _)
    obtain ⟨c, hcsub, hcard, hcvr⟩ := hcov A Tm η hpast r ⟨hr.1, hro⟩ hbase
    exact ⟨c, hcsub, hcard.trans (mul_le_mul_of_nonneg_right
      (hC _) (Real.rpow_nonneg r.coe_nonneg _)), hcvr⟩
  · intro A Tm η hpast r hr hbase E
    let params : (ℝ × Ioi (0 : ℝ)) × (ℝ≥0 × ℝ≥0) × Ioi (0 : ℝ) :=
      ((Y, ⟨τ₀, hτ₀⟩), (A, Tm), η)
    have hro : (r : ℝ) ≤ r₀ params := hr.2.trans (min_le_left _ _)
    have hre : (r : ℝ) ≤ (η : ℝ) / 2 := hr.2.trans (min_le_right _ _)
    have hr0 := hr.1
    obtain ⟨c, hcsub, hcard, hcvr⟩ := hcov A Tm η hpast r ⟨hr0, hro⟩ hbase
    have hdeep (q : c) : (q.val.time : ℝ) - 3 * (r : ℝ) ^ 2 ∈ Pinf.times := by
      have hq := hcsub q.property
      have hlow : T - (Tm : ℝ) ≤ (q.val.time : ℝ) := hq.2.choose
      have hr2 : 3 * (r : ℝ) ^ 2 ≤ (η : ℝ) ^ 2 := by
        have hs : 0 ≤ ((η : ℝ) / 2 - (r : ℝ)) * ((η : ℝ) / 2 + (r : ℝ)) :=
          mul_nonneg (sub_nonneg.mpr hre)
          (add_nonneg (div_nonneg η.property.le (by norm_num)) r.coe_nonneg)
        nlinarith only [hs, sq_nonneg (η : ℝ)]
      exact (hI none).out hpast q.val.time.2
        ⟨by linarith only [hlow, hr2], sub_le_self _ (by positivity)⟩
    let hbc (q : c) : (q.val.time : ℝ) - (r ^ 2 : ℝ≥0) ∈ Pinf.times :=
      (hI none).out (hdeep q) q.val.time.2 ⟨by
        push_cast
        nlinarith only [sq_nonneg (r : ℝ)], sub_le_self _ (NNReal.coe_nonneg _)⟩
    have hEs : ∀ z ∈ E, z.val ∈ smoothSet C' {T} hI hIn hc ∧ (z.val.time : ℝ) < T := by
      intro z hzE
      refine ⟨?_, hzE.1⟩
      rw [hsmooth]
      exact (hp z.val hzE.1).mp hzE.2.1
    have hEc : ∀ z ∈ E, ∃ q : c,
        z.val ∈ Pinf.flow.parabolicNeighborhood q.val r (r ^ 2) (r ^ 2) (hbc q) := by
      intro z hzE
      obtain ⟨q, hqc, hqb, hqz⟩ := hcvr z.val ⟨⟨hzE.1, hzE.2.2.1⟩, hzE.2.2.2⟩
      exact ⟨⟨q, hqc⟩, hqz⟩
    let V := Vn * (r : ℝ) ^ n
    have hV : 0 ≤ V := mul_nonneg hVn0.le (pow_nonneg r.coe_nonneg _)
    let b : ℝ → ℝ := fun t => ∑ q : c,
      (Icc ((q.val.time : ℝ) - (r : ℝ) ^ 2) ((q.val.time : ℝ) + (r : ℝ) ^ 2)).indicator
        (fun _ : ℝ => V) t
    obtain ⟨hbI, hb0, hbC, hbInt, hbReal⟩ :=
      finite_interval_indicator_sum_spec (fun q : c => (q.val.time : ℝ)) (r : ℝ) V hV
    let e : ℝ := -(n : ℝ) - 2 + (Δ : ℝ) - (η : ℝ)
    have he : (r : ℝ) ^ e * (r : ℝ) ^ n =
        (r : ℝ) ^ ((Δ : ℝ) - 2 - (η : ℝ)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_add hr0]
      congr 1
      dsimp only [e]
      ring
    have he2 : (r : ℝ) ^ e * ((r : ℝ) ^ 2 * (r : ℝ) ^ n) =
        (r : ℝ) ^ ((Δ : ℝ) - (η : ℝ)) := by
      rw [← Real.rpow_natCast (r : ℝ) 2, ← Real.rpow_natCast (r : ℝ) n,
        ← Real.rpow_add hr0, ← Real.rpow_add hr0]
      congr 1
      dsimp only [e]
      ring
    have hcardV : (c.card : ℝ) * V ≤
        C₀ params * Vn * (r : ℝ) ^ ((Δ : ℝ) - 2 - (η : ℝ)) := by
      calc
        (c.card : ℝ) * V ≤ (C₀ params * (r : ℝ) ^ e) * V :=
          mul_le_mul_of_nonneg_right hcard hV
        _ = C₀ params * Vn * ((r : ℝ) ^ e * (r : ℝ) ^ n) := by dsimp only [V]; ring
        _ = _ := by rw [he]
    refine ⟨b, hbI, hb0, ?_, ?_, ?_⟩
    · intro t
      have hbC' : b t ≤ (c.card : ℝ) * V := by simpa only [Fintype.card_coe] using hbC t
      apply (hbC'.trans hcardV).trans
      change C₀ params * Vn * _ ≤ (C₀ params * (2 * Vn)) * _
      have hC0 : 0 < C₀ params := lt_trans zero_lt_one (hpos params).2
      nlinarith only [mul_nonneg (mul_nonneg hC0.le hVn0.le)
        (Real.rpow_nonneg r.coe_nonneg ((Δ : ℝ) - 2 - (η : ℝ)))]
    · have hint : (∫ t, b t) = (c.card : ℝ) * (2 * (r : ℝ) ^ 2) * V := by
        simpa only [Fintype.card_coe] using hbInt
      rw [hint]
      calc
        (c.card : ℝ) * (2 * (r : ℝ) ^ 2) * V ≤
            (C₀ params * (r : ℝ) ^ e) * (2 * (r : ℝ) ^ 2) * V :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hcard (by positivity)) hV
        _ = (C₀ params * (2 * Vn)) *
            ((r : ℝ) ^ e * ((r : ℝ) ^ 2 * (r : ℝ) ^ n)) := by dsimp only [V]; ring
        _ = _ := by rw [he2]; rfl
    · intro t hSigma μt
      have hv := volume_le_time_indicator_sum_of_finite_cover_of_original_sequence
        (fun k => S (ρ k)) (fun k => hi (ρ k)) (fun k => hreg (ρ k))
        (fun k => hf (ρ k)) (fun k => hK (ρ k)) (fun k => hT (ρ k))
        (fun k => p (ρ k)) Pinf hTInf.1 c hr0 hdeep C' hS E hEs hEc t n
      exact hv.1.trans_eq (hbReal t).symm

end RicciFlow.Bamler.Structure
