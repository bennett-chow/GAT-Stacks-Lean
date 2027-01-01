/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedOriginalCommonNativeTrajectoryFamily
import RicciFlow.VolumeDichotomy.ClosedCommonNativeDistinguishedDensityFromCanonicalField
import RicciFlow.VolumeDichotomy.ClosedOriginalSolitonModelFromRegularDensities

/-! # Both native distinguished laws on one actual surviving characteristic domain -/
noncomputable section
open Set Filter Function TopologicalSpace MeasureTheory DifferentialGeometry RicciFlow.Geometry
open Bamler Bamler.MetricFlow Bamler.MetricFlowPair Bamler.MetricFlow.SmoothConvergence
open Topology RicciFlow.Analysis.Heat.SmoothKernel
open scoped Manifold ContDiff Topology NNReal
universe u
namespace RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
attribute [local instance] borelOf
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]
  {L : ℝ} {Q : MetricFlowPair.{u} (Iic 0)}
  (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) (le_refl 0) L Q)

/-- A common scaling of the two negative clocks scales both physical lags. -/
theorem age_squared_weight_of_two_point_scale {s t a b v w : ℝ}
    (negative : s < 0) (ratio : a * t = s * b) (raw : v = (a / s) ^ 2 * w) :
    (t - s) ^ 2 * v = (b - a) ^ 2 * w := by
  have nonzero : s ≠ 0 := ne_of_lt negative
  have lag : b - a = (a / s) * (t - s) := by
    field_simp [nonzero]
    nlinarith [ratio]
  rw [raw, lag]
  ring

/-- The constructed native marginals are accepted literally by the verified
age-one consumer. The canonical field discharges the distinguished density;
the complete-slice maps and ordinary kernel comparison remain inputs. -/
abbrev OriginalRawKernelCommonLawConsumerContract
    (dim : Module.finrank ℝ E = 4) (full : Q.times = Iic 0)
    (originalConc : Q.flow.IsHConcentrated (Bamler.SmoothFlow.bamlerHn (Module.finrank ℝ E)))
    (σ : ℕ → ℕ) {ι : Type*}
    (K : ι → ConvergenceChart (fun o => P.originalOpenPairs (o.map σ))
      (P.originalOpenComparison.reindex (Option.map σ)) ∅)
    (W : ℝ) : Prop :=
    let T := Q.times ∩ Iio (0 : ℝ)
    let S := P.originalOpenPairs none
    let o (s : T) : S.times := ⟨s, s.2.2, s.2.1⟩
    let n := 4
    let V (s : S.times) := P.originalAtlasSliceDomain σ K s n
    let A := range fun j => (K j).lim
    let X := CoveredRegularSpacetime S.flow A n
    let J := coveredSpacetimeModel n
    let conc : S.flow.IsHConcentrated (Bamler.SmoothFlow.bamlerHn 4) := by
      simpa only [dim] using (P.original_strict_past_setting full originalConc).hConcentrated none
    letI : IsManifold J ∞ X := CoveredRegularSpacetime.isManifold_of_isHConcentrated conc
    let native (s : S.times) (x : V s) := SliceManifold.toSlice (F := S.flow) s.2 x.val
    let i (s : T) := SliceManifold.toSlice (F := S.flow) (n := n) (o s).2
    ∀ (emb : (s : S.times) → V s → X) (μ : S.times → Measure X),
      (∀ s, IsClosedEmbedding (emb s)) →
      (∀ s x, CoveredRegularSpacetime.nativePoint (emb s x) = (x.val : S.flow.regularPart)) →
      (∀ s, IsProbabilityMeasure (μ s)) →
      (∀ s, ((S.conjugate.probability s : Measure _).comap (native s)).map (emb s) = μ s) →
      ∀ (G : SmoothRiemannianMetric J X), CoveredSpacetime.HasTimeProductMetric G →
      let ord : S.times.OrdConnected :=
        (P.originalOpenPairs_times full none).symm ▸ ordConnected_Iio
      let potential := coveredDistinguishedPotential S ord A n W
      let Z := CoveredSpacetime.characteristic G potential
      ContMDiff J J.tangent ∞ (fun x => (⟨x, Z x⟩ : TangentBundle J X)) →
      (∀ x, mvfderiv J CoveredSpacetime.clock x (Z x) = 1) →
      (∀ s a : S.times, (μ s).map (fun x => maximalIntegralCurve Z x ((a : ℝ) - s)) = μ a) →
      (∀ s : S.times, ∀ᵐ x ∂μ s, ∀ a : S.times,
        (a : ℝ) - s ∈ maximalIntegralCurveInterval Z x) →
      ∃ (U : (s a : T) → Opens (V (o s)))
        (y : (s a : T) → U s a → V (o a)) (law : (s a : T) → Measure (U s a)),
        (∀ s a, Measurable (fun z : U s a => z.val.val)) ∧
        (∀ s a, Measurable (fun z : U s a => (y s a z).val)) ∧
        (∀ s a, (law s a).map (i s ∘ fun z : U s a => z.val.val) =
          (S.conjugate.probability (o s) : Measure _)) ∧
        (∀ s a, (law s a).map (i a ∘ fun z : U s a => (y s a z).val) =
          (S.conjugate.probability (o a) : Measure _)) ∧
        (∀ s a (z : U s a),
          (a : ℝ) - s ∈ maximalIntegralCurveInterval Z (emb (o s) z.val) ∧
          emb (o a) (y s a z) = maximalIntegralCurve Z (emb (o s) z.val) ((a : ℝ) - s)) ∧
        (∀ s a, ∀ᵐ z ∂law s a, ∀ b : T,
          (b : ℝ) - s ∈ maximalIntegralCurveInterval Z (emb (o s) z.val)) ∧
        (let F := tangentNegativeFlow Q
         let base : T := ⟨-1, full.ge (mem_Iic.mpr (by norm_num)), by norm_num⟩
         ∀ (D : (s t : T) → F.Slice s ≃ F.Slice t)
           (_ : ∀ s t x y, dist (D s t x) (D s t y) =
             ((solitonScale t : ℝ) / solitonScale s) * dist x y)
           (_ : ∀ r s t x, D s t (D r s x) = D r t x)
           (_ : ∀ s a, ∀ᵐ z ∂law s a, D s a (i s (z.val.val)) = i a ((y s a z).val))
           (V : (t : T) → Set (F.Slice t)) (_ : ∀ t, Dense (V t)),
           (∀ (s t a b : T) (_st : s < t) (_ab : a < b), (a : ℝ) * t = s * b → ∀ x ∈ V t,
             let p : S.flow.SpaceTime := ⟨o t, x⟩
             let q : S.flow.SpaceTime := ⟨o b, D t b x⟩
             ∀ᵐ z ∂law s a,
               S.flow.regularPartHeatKernel p (z.val.val : S.flow.regularPart) =
                 ((a : ℝ) / s) ^ 2 * S.flow.regularPartHeatKernel q ((y s a z).val :
                   S.flow.regularPart)) →
           ∃ (hT : IsSolitonTimes T)
             (A : SolitonModel hT F (tangentNegativeConjugate Q) (NormalizedSlice hT F base)),
             ∀ t x, A.phi t x = NormalizedSlice.mk hT F base (D t base x))

theorem original_raw_kernel_common_law_applies_age_one_consumer
    (dim : Module.finrank ℝ E = 4) (full : Q.times = Iic 0)
    (originalConc : Q.flow.IsHConcentrated (Bamler.SmoothFlow.bamlerHn (Module.finrank ℝ E)))
    {ε : ℕ → ℝ} (vanish : Tendsto ε atTop (𝓝 0))
    (good : ∀ᶠ k in atTop, P.rowAlmostSelfsimilar k 0 (P.pole k) (ε k) 1)
    (σ : ℕ → ℕ) (mono : StrictMono σ) {ι : Type*}
    (K : ι → ConvergenceChart (fun o => P.originalOpenPairs (o.map σ))
      (P.originalOpenComparison.reindex (Option.map σ)) ∅)
    (W : ℝ) :
    P.OriginalRawKernelCommonLawConsumerContract dim full originalConc σ K W := by
  unfold OriginalRawKernelCommonLawConsumerContract
  intro T S o n V A X J conc native i emb μ closed point prob push G product ord potential Z
    smooth unit move live
  let : IsManifold J ∞ X := CoveredRegularSpacetime.isManifold_of_isHConcentrated conc
  have construction :
      ∃ (U : (s a : T) → Opens (V (o s)))
        (y : (s a : T) → U s a → V (o a)) (law : (s a : T) → Measure (U s a)),
        (∀ s a, Measurable (fun z : U s a => z.val.val)) ∧
        (∀ s a, Measurable (fun z : U s a => (y s a z).val)) ∧
        (∀ s a, (law s a).map (i s ∘ fun z : U s a => z.val.val) =
          (S.conjugate.probability (o s) : Measure _)) ∧
        (∀ s a, (law s a).map (i a ∘ fun z : U s a => (y s a z).val) =
          (S.conjugate.probability (o a) : Measure _)) ∧
        (∀ s a (z : U s a),
          (a : ℝ) - s ∈ maximalIntegralCurveInterval Z (emb (o s) z.val) ∧
          emb (o a) (y s a z) = maximalIntegralCurve Z (emb (o s) z.val) ((a : ℝ) - s)) ∧
        (∀ s a, ∀ᵐ z ∂law s a, ∀ b : T,
          (b : ℝ) - s ∈ maximalIntegralCurveInterval Z (emb (o s) z.val)) := by
    exact P.original_common_native_trajectory_family full σ K conc 4 emb μ closed point prob push
      Z smooth unit move live
  refine Exists.elim construction (fun U hU => ?_)
  refine Exists.elim hU (fun y hy => ?_)
  refine Exists.elim hy (fun law fields => ?_)
  have me := fields.1
  have mj := fields.2.1
  have source := fields.2.2.1
  have target := fields.2.2.2.1
  have path := fields.2.2.2.2.1
  have all := fields.2.2.2.2.2
  refine ⟨U, y, law, me, mj, source, target, path, all, ?_⟩
  intro F base D scale comp hit later dense compare
  exact P.original_soliton_model_from_regular_trajectory_densities full D scale comp
    (fun s a => U s a) law (fun _ _ z => z.val.val) (fun s a z => (y s a z).val)
    me mj source target hit later dense (by
      intro s t a b st ab ratio x hx
      have density := P.original_common_native_distinguished_age_squared_of_canonical_field
        dim full originalConc vanish good σ mono K W emb point G product smooth U y path
        s t a b ratio
      filter_upwards [compare s t a b st ab ratio x hx] with z hz
      exact ⟨age_squared_weight_of_two_point_scale s.property.2 ratio hz, density z⟩)

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
