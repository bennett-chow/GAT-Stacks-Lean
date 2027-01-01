/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.CanonicalOriginalRadiusVolumeMajorantAtlas
import RicciFlow.Bamler.MetricFlow.CountableChartVolumeProfile
/-! # Genuine integrable volume profiles on the same canonical radius atlas -/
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


attribute [local instance] RicciFlow.Analysis.Heat.SmoothKernel.borelOf
attribute [local instance] RicciFlow.Analysis.Heat.SmoothKernel.borelSpace_borelOf

def CanonicalOriginalRadiusVolumeProfileAtlas (n Δ : ℕ) [NeZero n] : Prop :=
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
              let V : ℝ → ℝ≥0∞ := fun t =>
                let : SigmaCompactSpace (SliceManifold Pinf.flow t n) :=
                  SliceManifold.sigmaCompactSpace (hI none) (hIn none)
                riemannianVolumeMeasure (𝓡 n) (SliceManifold Pinf.flow t n)
                  (SliceManifold.metric Pinf.flow t n)
                  ((SliceManifold.val : SliceManifold Pinf.flow t n →
                    Pinf.flow.regularPart) ⁻¹' E)
              ∃ b : ℝ → ℝ, Integrable b ∧ (∀ t, 0 ≤ b t) ∧
                (∀ t, b t ≤ C₀ ((Y, ⟨τ₀, _hτ₀⟩), (A, Tm), η) *
                  (r : ℝ) ^ ((Δ : ℝ) - 2 - (η : ℝ))) ∧
                (∫ t, b t) ≤ C₀ ((Y, ⟨τ₀, _hτ₀⟩), (A, Tm), η) *
                  (r : ℝ) ^ ((Δ : ℝ) - (η : ℝ)) ∧
                (∀ t, V t ≤ ENNReal.ofReal (b t)) ∧
                Measurable V ∧ (∀ t, V t ≠ ⊤) ∧ Integrable (fun t => (V t).toReal) ∧
                (∀ t, (V t).toReal ≤ C₀ ((Y, ⟨τ₀, _hτ₀⟩), (A, Tm), η) *
                  (r : ℝ) ^ ((Δ : ℝ) - 2 - (η : ℝ))) ∧
                (∫ t, (V t).toReal) ≤ C₀ ((Y, ⟨τ₀, _hτ₀⟩), (A, Tm), η) *
                  (r : ℝ) ^ ((Δ : ℝ) - (η : ℝ)) ∧
                ENNReal.ofReal (∫ t, (V t).toReal) = (∫⁻ t, V t) ∧
                (∫⁻ t, V t) ≤ ENNReal.ofReal
                  (C₀ ((Y, ⟨τ₀, _hτ₀⟩), (A, Tm), η) *
                    (r : ℝ) ^ ((Δ : ℝ) - (η : ℝ)))) ∧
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

theorem CanonicalSplittingRegularity.exists_canonical_original_radius_volume_profile_atlas
    {n Δ : ℕ} [NeZero n] (h : CanonicalSplittingRegularity.{u} n Δ)
    (hΔ : Δ ∈ Icc 1 4) : CanonicalOriginalRadiusVolumeProfileAtlas.{u, v} n Δ := by
  classical
  obtain ⟨r₀, C₀, hpos, hcover⟩ := h.exists_canonical_original_radius_volume_majorant_atlas hΔ
  refine ⟨r₀, C₀, hpos, ?_⟩
  intro M _ _ _ _ _ _ Iinf FInf νInf hfuture hiInf hleftInf hHInf D S hi hreg hleft hf
    K hK T τ₀ Y hTInf hT hτ₀ hpoint hanchor hincl pInf p hN F μ sources domains P full C hdist
  let Pinf := MetricFlowPair.ofConjugateHeatFlowSupport νInf
  obtain ⟨ρ, hρ, C1, heC1, htC1, hconv, hI, hIn, hc, R, hcont, hz, hp,
      hlim, hfull, hslice, hworld, hgeom, hcompact, hcov, hdim, hvol, hatlas⟩ :=
    hcover FInf νInf hfuture hiInf hleftInf hHInf
      S hi hreg hleft hf hK hTInf hT hτ₀ hpoint hanchor hincl pInf p hN C hdist
  refine ⟨ρ, hρ, C1, heC1, htC1, hconv, hI, hIn, hc, R, hcont, hz, hp,
    hlim, hfull, hslice, hworld, hgeom, hcompact, hcov, hdim, ?_, hatlas⟩
  intro A Tm η hpast r hr hbase E V
  obtain ⟨b, hbi, hb0, hbup, hbint, hbV⟩ := hvol A Tm η hpast r hr hbase
  obtain ⟨C', _, _, ι, hι, Q, _, hcoverQ, _, _, _, _, hopen, _⟩ := hatlas
  let : Countable ι := hι
  have hm : Measurable V := by
    refine measurable_canonical_slice_volume_of_countable_regularCharts Pinf.flow
      (hI none) (hIn none) (fun i => (Q i).lim) hopen
      (E := {z | (z.time : ℝ) < T ∧ 0 < R z ∧ R z ≤ (r : ℝ≥0∞) ∧
        z ∈ Pinf.flow.parabolicNeighborhood ⟨⟨T, hTInf.1⟩, pInf⟩ A Tm 0 hbase}) ?_ ?_ n
    · intro z hz
      rw [hcoverQ]
      exact ⟨(hp z hz.1).mp hz.2.1, hz.1⟩
    · intro i
      let φ := (Q i).lim
      change MeasurableSet {z : φ.Carrier × φ.times |
        ((φ.toSpaceTime z).time : ℝ) < T ∧ 0 < R (φ.toSpaceTime z) ∧
          R (φ.toSpaceTime z) ≤ (r : ℝ≥0∞) ∧
            φ.toSpaceTime z ∈
              Pinf.flow.parabolicNeighborhood ⟨⟨T, hTInf.1⟩, pInf⟩ A Tm 0 hbase}
      let W : Set (φ.Carrier × φ.times) := {z | ((φ.toSpaceTime z).time : ℝ) < T}
      let f : φ.Carrier × φ.times → ℝ≥0∞ := fun z => R (φ.toSpaceTime z)
      have hW : IsOpen W := isOpen_Iio.preimage
        (Pinf.flow.continuous_time.comp φ.isOpenEmbedding_toSpaceTime.continuous)
      have hf : ContinuousOn f W :=
        hcont.comp φ.isOpenEmbedding_toSpaceTime.continuous.continuousOn (fun _ hz => hz)
      let g := W.piecewise f (fun _ => 0)
      have hg : Measurable g := hf.measurable_piecewise continuousOn_const hW.measurableSet
      have hpos : MeasurableSet {z | 0 < g z} := hg measurableSet_Ioi
      have hle : MeasurableSet {z | g z ≤ (r : ℝ≥0∞)} := hg measurableSet_Iic
      have hs := (hpos.inter hle).inter
        (φ.measurableSet_preimage_parabolicNeighborhood ⟨⟨T, hTInf.1⟩, pInf⟩ A Tm 0 hbase)
      convert hs using 1
      ext z
      simp only [mem_preimage, mem_inter_iff, mem_ofPred_eq]
      by_cases hz : z ∈ W
      · have hzt : (z.2 : ℝ) < T := hz
        simp [g, hz, hzt, f, and_assoc, Pinf]
      · have hzt : ¬ (z.2 : ℝ) < T := hz
        simp [g, hz, hzt]
  have hfinite (t : ℝ) : V t ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hbV t)
  have hle (t : ℝ) : (V t).toReal ≤ b t :=
    ENNReal.toReal_le_of_le_ofReal (hb0 t) (hbV t)
  have hInt : Integrable (fun t => (V t).toReal) :=
    hbi.mono' hm.ennreal_toReal.aestronglyMeasurable (Eventually.of_forall (fun t => by
      simpa only [Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg] using hle t))
  have hbound := (integral_mono hInt hbi hle).trans hbint
  have hid : ENNReal.ofReal (∫ t, (V t).toReal) = ∫⁻ t, V t := by
    rw [ofReal_integral_eq_lintegral_ofReal hInt
      (Eventually.of_forall (fun _ => ENNReal.toReal_nonneg))]
    exact lintegral_congr (fun t => ENNReal.ofReal_toReal (hfinite t))
  refine ⟨b, hbi, hb0, hbup, hbint, hbV, hm, hfinite, hInt,
    (fun t => (hle t).trans (hbup t)), hbound, hid, ?_⟩
  rw [← hid]
  exact ENNReal.ofReal_le_ofReal hbound

end RicciFlow.Bamler.Structure
