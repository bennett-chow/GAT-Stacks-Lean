/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedOriginalAllNegativeTimeSurvivalFromNativeCutoffs
import RicciFlow.VolumeDichotomy.ClosedOriginalNativePolesCommonLawConsumer
import RicciFlow.VolumeDichotomy.ClosedOriginalAllPoleImageOfCoveredFullMeasureSet
import RicciFlow.VolumeDichotomy.ClosedReverseCharacteristicSurvivalByProbability
import RicciFlow.VolumeDichotomy.Closing.OriginalCanonicalSurvivorNativeLaws

/-! # The common all-negative-time domain for every ordinary pole -/
noncomputable section
open Set Filter DifferentialGeometry RicciFlow.Geometry
open TopologicalSpace
open Bamler Bamler.MetricFlow Bamler.MetricFlowPair Bamler.MetricFlow.SmoothConvergence
open Bamler.SmoothFlow MeasureTheory MeasureTheory.ProbabilityMeasure
open Topology RicciFlow.Analysis.Heat.SmoothKernel
open scoped Manifold ContDiff Topology ENNReal NNReal
universe u
namespace RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
attribute [local instance] borelOf
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]
  {L : ℝ} {Q : MetricFlowPair.{u} (Iic 0)}
  (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) (le_refl 0) L Q)


abbrev OriginalAllNegativeNativeSolitonConsumerContract
    (hdim : Module.finrank ℝ E = 4) (full : Q.times = Iic 0)
    (conc : Q.flow.IsHConcentrated (bamlerHn 4)) (σ : ℕ → ℕ) {ι : Type}
    (K : ι → ConvergenceChart (fun o => P.originalOpenPairs (o.map σ))
      (P.originalOpenComparison.reindex (Option.map σ)) ∅) (W : ℝ) : Prop :=
    let cc : Q.flow.IsHConcentrated (bamlerHn (Module.finrank ℝ E)) := hdim.symm ▸ conc
    let S := P.originalOpenPairs none
    let n := 4
    let A := range fun j => (K j).lim
    let X := CoveredRegularSpacetime S.flow A n
    let J := coveredSpacetimeModel n
    let data := P.original_strict_past_setting full cc
    let hC := data.hConcentrated none
    letI : IsManifold J ∞ X := CoveredRegularSpacetime.isManifold_of_isHConcentrated hC
    let F := coveredDistinguishedPotential S (data.ordConnected_times none) A n W
    ∃ (ρ : S.flow.SpaceTime → ℝ≥0∞) (G : SmoothRiemannianMetric J X),
      let Z := CoveredSpacetime.characteristic G F
      (∀ j (y : (K j).lim.Carrier) t, ρ ((K j).lim.toSpaceTime (y, t)) =
        P.originalAncientChartRadius σ (K j) t y) ∧ CoveredSpacetime.HasTimeProductMetric G ∧
      ContMDiff J J.tangent ∞ (fun x => (⟨x, Z x⟩ : TangentBundle J X)) ∧
      (∀ x, mvfderiv J CoveredSpacetime.clock x (Z x) = 1) ∧
      let time (t : Iio (0 : ℝ)) : S.times := ⟨t, t.2, full.ge (mem_Iic.mpr t.2.le)⟩
      let V (t : Iio (0 : ℝ)) := P.originalAtlasSliceDomain σ K t n
      let native (t : Iio (0 : ℝ)) (x : V t) := SliceManifold.toSlice (F := S.flow) (time t).2 x.val
      ∀ (e : (t : Iio (0 : ℝ)) → V t → X) (m : Iio (0 : ℝ) → Measure X),
        (∀ t, IsClosedEmbedding (e t)) →
        (∀ t x, CoveredRegularSpacetime.nativePoint (e t x) = (x.val : S.flow.regularPart)) →
        (∀ t, IsProbabilityMeasure (m t)) →
        (∀ t, ((S.conjugate.probability (time t) : Measure _).comap (native t)).map (e t) = m t) →
        ((∀ s t : Iio (0 : ℝ),
          (m t).map (fun x => maximalIntegralCurve Z x ((s : ℝ) - t)) = m s) ∧
        ∀ t : Iio (0 : ℝ),
          let good := {x : X | ∀ s : Iio (0 : ℝ), (s : ℝ) - t ∈ maximalIntegralCurveInterval Z x}
          let domain := native t '' ((e t) ⁻¹' good)
          (∀ᵐ x ∂m t, x ∈ good) ∧ Dense domain ∧
            (∀ᵐ x ∂(S.conjugate.probability (time t) : Measure _), x ∈ domain) ∧
            ∀ (u : S.times) (lt : time t < u) (p : S.flow.Slice u),
              ∀ᵐ x ∂S.flow.kernel (time t) u lt.le p, x ∈ domain) ∧
        (let past (s : S.times) : Iio (0 : ℝ) :=
           ⟨s, (P.originalOpenPairs_times full none).le s.property⟩
         let T := Q.times ∩ Iio (0 : ℝ)
         let o (s : T) : S.times := ⟨s, s.2.2, s.2.1⟩
         let V (s : S.times) := P.originalAtlasSliceDomain σ K s n
         let i (s : T) := SliceManifold.toSlice (F := S.flow) (n := n) (o s).2
         let er (s : S.times) : V s → X := e (past s)
∃ (U : (s a : T) → Opens (V (o s)))
        (y : (s a : T) → U s a → V (o a)) (law : (s a : T) → Measure (U s a)),
        (∀ s a, Measurable (fun z : U s a => z.val.val)) ∧
        (∀ s a, Measurable (fun z : U s a => (y s a z).val)) ∧
        (∀ s a, (law s a).map (i s ∘ fun z : U s a => z.val.val) =
          (S.conjugate.probability (o s) : Measure _)) ∧
        (∀ s a, (law s a).map (i a ∘ fun z : U s a => (y s a z).val) =
          (S.conjugate.probability (o a) : Measure _)) ∧
        (∀ s a (z : U s a),
          (a : ℝ) - s ∈ maximalIntegralCurveInterval Z (er (o s) z.val) ∧
          er (o a) (y s a z) = maximalIntegralCurve Z (er (o s) z.val) ((a : ℝ) - s)) ∧
        (∀ s a, ∀ᵐ z ∂law s a, ∀ b : T,
          (b : ℝ) - s ∈ maximalIntegralCurveInterval Z (er (o s) z.val)) ∧
        (let F := tangentNegativeFlow Q
         let base : T := ⟨-1, full.ge (mem_Iic.mpr (by norm_num)), by norm_num⟩
         ∀ (D : (s t : T) → F.Slice s ≃ F.Slice t)
           (_ : ∀ s t x y, dist (D s t x) (D s t y) =
             ((solitonScale t : ℝ) / solitonScale s) * dist x y)
           (_ : ∀ r s t x, D s t (D r s x) = D r t x)
           (_ : ∀ (s a : T) (v : V (o s)) (w : V (o a)),
             (a : ℝ) - s ∈ maximalIntegralCurveInterval Z (er (o s) v) →
             er (o a) w = maximalIntegralCurve Z (er (o s) v) ((a : ℝ) - s) →
             D s a (i s v.val) = i a w.val),
           ∃ (hT : IsSolitonTimes T)
             (A : SolitonModel hT F (tangentNegativeConjugate Q) (NormalizedSlice hT F base)),
             ∀ t x, A.phi t x = NormalizedSlice.mk hT F base (D t base x))
        )

theorem original_native_soliton_consumer_of_all_negative_cutoffs
    (hdim : Module.finrank ℝ E = 4) (full : Q.times = Iic 0) (pole : Q.HasSingletonSlice 0)
    (conc : Q.flow.IsHConcentrated (bamlerHn 4))
    (h17 : BamlerUnitSplitStaticStatement E N) (hthree : ClosedPastThreeSplitUnitRegularity E N)
    {ε : ℕ → ℝ} (hε : Tendsto ε atTop (𝓝 0))
    (good : ∀ᶠ i in atTop, P.rowAlmostSelfsimilar i 0 (P.pole i) (ε i) 1)
    (W : ℝ) (anchor : Tendsto P.unitNashAnchor atTop (𝓝 W))
    (polePoint : Q.flow.Slice ⟨0, full.ge (mem_Iic.mpr le_rfl)⟩)
    (σ : ℕ → ℕ) (mono : StrictMono σ)
      (stable : ∀ κ : ℕ → ℕ, StrictMono κ →
        P.originalSelectedSmoothLocus full (hdim.symm ▸ conc) (σ ∘ κ) =
          P.originalSelectedSmoothLocus full (hdim.symm ▸ conc) σ)
      {ι : Type} (K : ι → ConvergenceChart (fun o => P.originalOpenPairs (o.map σ))
        (P.originalOpenComparison.reindex (Option.map σ)) ∅)
      (cover : ∀ z ∈ P.originalSelectedSmoothLocus full (hdim.symm ▸ conc) σ,
        ∃ j, ∃ y : (K j).lim.Carrier,
        ∃ ht : (z.time : ℝ) ∈ interior (K j).lim.times,
          (K j).lim.toSpaceTime (y, ⟨_, interior_subset ht⟩) = z)
      (τ : ℕ → ℕ) (monoτ : StrictMono τ)
      (image : (⋃ j, range (K j).lim.toSpaceTime) =
        P.originalSelectedSmoothLocus full (hdim.symm ▸ conc) τ)
    :
    P.OriginalAllNegativeNativeSolitonConsumerContract hdim full conc σ K W := by
  unfold OriginalAllNegativeNativeSolitonConsumerContract
  intro cc S n A X J data hC F
  let : IsManifold J ∞ X := CoveredRegularSpacetime.isManifold_of_isHConcentrated hC
  let : BorelSpace X := borelSpace_borelOf _
  obtain ⟨ρ, G, idρ, product, smooth, unit, previous⟩ :=
    P.original_all_negative_characteristics_of_native_cutoffs_four hdim full pole conc h17
      hthree hε good W anchor polePoint σ mono stable K cover
  let Z := CoveredSpacetime.characteristic G F
  refine ⟨ρ, G, idρ, product, smooth, unit, ?_⟩
  intro time V native e m closed point prob law
  have answer := previous e m closed point prob law
  refine ⟨answer, ?_⟩
  intro past T o Vr i er
  let mr (s : S.times) : Measure X := m (past s)
  have moveR (s a : S.times) :
      (mr s).map (fun x => maximalIntegralCurve Z x ((a : ℝ) - s)) = mr a :=
    answer.1 (past a) (past s)
  have liveR (s : S.times) : ∀ᵐ x ∂mr s, ∀ a : S.times,
      (a : ℝ) - s ∈ maximalIntegralCurveInterval Z x := by
    exact ((answer.2 (past s)).1).mono fun x hx a => hx (past a)
  have construction :
      ∃ (U : (s a : T) → Opens (Vr (o s)))
        (y : (s a : T) → U s a → Vr (o a)) (law : (s a : T) → Measure (U s a)),
        (∀ s a, Measurable (fun z : U s a => z.val.val)) ∧
        (∀ s a, Measurable (fun z : U s a => (y s a z).val)) ∧
        (∀ s a, (law s a).map (i s ∘ fun z : U s a => z.val.val) =
          (S.conjugate.probability (o s) : Measure _)) ∧
        (∀ s a, (law s a).map (i a ∘ fun z : U s a => (y s a z).val) =
          (S.conjugate.probability (o a) : Measure _)) ∧
        (∀ s a (z : U s a),
          (a : ℝ) - s ∈ maximalIntegralCurveInterval Z (er (o s) z.val) ∧
          er (o a) (y s a z) = maximalIntegralCurve Z (er (o s) z.val) ((a : ℝ) - s)) ∧
        (∀ s a, ∀ᵐ z ∂law s a, ∀ b : T,
          (b : ℝ) - s ∈ maximalIntegralCurveInterval Z (er (o s) z.val)) ∧
        (let F := tangentNegativeFlow Q
         let base : T := ⟨-1, full.ge (mem_Iic.mpr (by norm_num)), by norm_num⟩
         ∀ (D : (s t : T) → F.Slice s ≃ F.Slice t)
           (_ : ∀ s t x y, dist (D s t x) (D s t y) =
             ((solitonScale t : ℝ) / solitonScale s) * dist x y)
           (_ : ∀ r s t x, D s t (D r s x) = D r t x)
           (_ : ∀ s a, ∀ᵐ z ∂law s a, D s a (i s (z.val.val)) = i a ((y s a z).val))
           (V : (t : T) → Set (F.Slice t)) (_ : ∀ t, Dense (V t)),
           (∀ (t b : T) (x : F.Slice t), x ∈ V t →
             ∃ (v : P.originalAtlasSliceDomain σ K (o t) 4)
               (w : P.originalAtlasSliceDomain σ K (o b) 4),
               i t v.val = x ∧ i b w.val = D t b x ∧
               (b : ℝ) - t ∈ maximalIntegralCurveInterval Z (er (o t) v) ∧
               er (o b) w = maximalIntegralCurve Z (er (o t) v) ((b : ℝ) - t)) →
           ∃ (hT : IsSolitonTimes T)
             (A : SolitonModel hT F (tangentNegativeConjugate Q) (NormalizedSlice hT F base)),
             ∀ t x, A.phi t x = NormalizedSlice.mk hT F base (D t base x)) := by
    exact P.original_native_poles_common_law_applies_age_one_consumer
      hdim full cc hε good τ monoτ σ mono K image W er mr
        (fun s => closed (past s)) (fun s => point (past s))
        (fun s => prob (past s)) (fun s => law (past s))
        G product smooth unit moveR liveR
  refine Exists.elim construction (fun U hU => ?_)
  refine Exists.elim hU (fun y hy => ?_)
  refine Exists.elim hy (fun law fields => ?_)
  have me := fields.1
  have mj := fields.2.1
  have source := fields.2.2.1
  have target := fields.2.2.2.1
  have path := fields.2.2.2.2.1
  have all := fields.2.2.2.2.2.1
  have consume := fields.2.2.2.2.2.2
  refine ⟨U, y, law, me, mj, source, target, path, all, ?_⟩
  intro flow base D scale comp agrees
  let allGood (s : Iio (0 : ℝ)) : Set X :=
    {x | ∀ a : Iio (0 : ℝ), (a : ℝ) - s ∈ maximalIntegralCurveInterval Z x}
  let later (t : T) : Set (flow.Slice t) := native (past (o t)) ''
    ((e (past (o t))) ⁻¹' allGood (past (o t)))
  have dense (t : T) : Dense (later t) := (answer.2 (past (o t))).2.1
  have pointR (s : S.times) (v : Vr s) : CoveredRegularSpacetime.nativePoint (er s v) =
      (v.val : S.flow.regularPart) := point (past s) v
  have clockR (s : S.times) (v : Vr s) : CoveredSpacetime.clock (er s v) = (s : ℝ) :=
    (congrArg (fun q : S.flow.regularPart => (q.val.time : ℝ)) (pointR s v)).trans
      (SliceManifold.time_val v.val)
  have fiber (s : S.times) : range (er s) = {z | CoveredSpacetime.clock z = s} := by
    obtain ⟨f, _, fn, fr⟩ := P.original_atlas_slice_is_closed_clock_fiber σ K hC s n
    have same : er s = f := funext fun v => Subtype.ext ((pointR s v).trans (fn v).symm)
    rw [same, fr]
  apply consume D scale comp (fun s a => Filter.Eventually.of_forall fun z =>
    agrees s a z.val (y s a z) (path s a z).1 (path s a z).2) later dense
  intro t b x hx
  obtain ⟨v, hv, sourceEq⟩ := hx
  have alive : (b : ℝ) - t ∈ maximalIntegralCurveInterval Z (er (o t) v) :=
    hv (past (o b))
  have endpointClock : CoveredSpacetime.clock
      (maximalIntegralCurve Z (er (o t) v) ((b : ℝ) - t)) = (b : ℝ) := by
    rw [maximal_characteristic_physical_clock Z smooth CoveredSpacetime.clock
      (CoveredRegularSpacetime.contMDiff_clock hC) unit (er (o t) v) alive, clockR]
    ring
  have targetMember : maximalIntegralCurve Z (er (o t) v) ((b : ℝ) - t) ∈ range (er (o b)) := by
    rw [fiber]
    exact endpointClock
  obtain ⟨w, endpoint⟩ := targetMember
  refine ⟨v, w, sourceEq, ?_, alive, endpoint⟩
  rw [← sourceEq]
  exact (agrees t b v w alive endpoint).symm

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
