/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.RicciLimits.Recovered.Geometry.Measure.NestedBallProbability
import RicciFlow.CheegerNaber2015.RicciLimits.Recovered.Geometry.Measure.BallProbabilityMap

/-! Nested source restrictions through an actual common isometric embedding. -/

noncomputable section
open Bundle Manifold Set MeasureTheory
open scoped Manifold ContDiff ENNReal ProbabilityTheory NNReal
namespace DifferentialGeometry
open Geometry.Riemannian Geometry.Riemannian.VolumeComparison Geometry.Riemannian.BonnetMyers
open _root_.Metric Integral.Measure
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]

/-- Actual unit-normalized source restrictions agree after the original isometric embedding. -/
theorem map_unit_normalized_riemannianBallProbability_restrict
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [T2Space M] [T2Space (TangentBundle I M)] [SigmaCompactSpace M] [ConnectedSpace M]
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g)
    (o : M) {s R : ℝ} (hs : 0 < s) (hsR : s ≤ R)
    {Z : Type*} [PseudoMetricSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    (e : riemannianClosedBallOf g o R → Z)
    (he : ∀ x y, edist (e x) (e y) = riemannianEDistOf g (x : M) (y : M)) :
    let : MeasurableSpace M := borel M
    let : BorelSpace M := ⟨rfl⟩
    let μ := riemannianVolumeMeasure I M g
    let hsub : riemannianClosedBallOf g o s ⊆ riemannianClosedBallOf g o R :=
      fun _ hx => hx.trans (ENNReal.ofReal_le_ofReal hsR)
    let oi : riemannianClosedBallOf g o R := ⟨o, by
      change riemannianEDistOf g o o ≤ ENNReal.ofReal R
      rw [riemannianEDistOf_self]; exact bot_le⟩
    (((μ (riemannianBallOf g o s) / μ (riemannianBallOf g o 1)).toNNReal •
      (riemannianBallProbability g hg o s hs).toFiniteMeasure).map (e ∘ Set.inclusion hsub)) =
      (((μ (riemannianBallOf g o R) / μ (riemannianBallOf g o 1)).toNNReal •
        (riemannianBallProbability g hg o R (hs.trans_le hsR)).toFiniteMeasure).map e).restrict
          (ball (e oi) s) := by
  let : MeasurableSpace M := borel M
  let : BorelSpace M := ⟨rfl⟩
  let : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I M
  let : T3Space M := inferInstance
  let : RiemannianBundle (fun x : M => TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x) :=
    ⟨⟨g.inner, g.contMDiff.continuous, by intro x v w; rfl⟩⟩
  let : MetricSpace M := HopfRinow.riemMetricSpace (I := I) (M := M)
  have hed (x y : M) : edist x y = riemannianEDistOf g x y :=
    IsRiemannianManifold.out (I := I) x y
  have heiso : Isometry e := fun x y => (he x y).trans (hed x y).symm
  dsimp only
  let μ := riemannianVolumeMeasure I M g
  have hfin (t : ℝ) (ht : 0 < t) : μ (riemannianBallOf g o t) /
      μ (riemannianBallOf g o 1) ≠ ⊤ :=
    ENNReal.div_ne_top (riemannianBall_volume_ne_zero_ne_top g hg o ht).2
      (riemannianBall_volume_ne_zero_ne_top g hg o zero_lt_one).1
  let oi : riemannianClosedBallOf g o R := ⟨o, by
    change riemannianEDistOf g o o ≤ ENNReal.ofReal R
    rw [riemannianEDistOf_self]; exact bot_le⟩
  have hpre : e ⁻¹' ball (e oi) s =
      (Subtype.val : riemannianClosedBallOf g o R → M) ⁻¹' riemannianBallOf g o s := by
    ext y
    change dist (e y) (e oi) < s ↔ riemannianEDistOf g o y < ENNReal.ofReal s
    rw [← edist_lt_ofReal, he, riemannianEDistOf_comm]
  dsimp only [μ] at hfin
  apply FiniteMeasure.toMeasure_injective
  simp only [FiniteMeasure.toMeasure_map, FiniteMeasure.toMeasure_smul,
    ProbabilityMeasure.toMeasure_comp_toFiniteMeasure_eq_toMeasure,
    FiniteMeasure.restrict, FiniteMeasure.toMeasure_mk, ← Measure.coe_nnreal_smul,
    ENNReal.coe_toNNReal (hfin s hs), ENNReal.coe_toNNReal (hfin R (hs.trans_le hsR))]
  have hh := congrArg (fun σ : Measure (riemannianClosedBallOf g o R) => σ.map e)
    (map_inclusion_unit_normalized_riemannianBallProbability g hg o hs hsR)
  have hi : Measurable (Set.inclusion (show riemannianClosedBallOf g o s ⊆
      riemannianClosedBallOf g o R from
        fun _ hx => hx.trans (ENNReal.ofReal_le_ofReal hsR))) :=
    (continuous_inclusion _).measurable
  rw [Measure.map_map heiso.continuous.measurable hi] at hh
  rw [Measure.restrict_map heiso.continuous.measurable measurableSet_ball, hpre]
  exact hh
end DifferentialGeometry
