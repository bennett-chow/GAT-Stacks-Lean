/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.Geometry.Measure.BallProbability
import CheegerColdingNaber.MeasureTheory.ConditionalMap

/-! Original Borel ball maps extend measurably
and retain exact actual source volume normalization. -/
noncomputable section
open Set MeasureTheory Bundle Manifold
open scoped ProbabilityTheory ENNReal Manifold ContDiff
namespace DifferentialGeometry
open Geometry.Riemannian Geometry.Riemannian.VolumeComparison Integral.Measure
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [T2Space (TangentBundle I M)] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Extend the original Borel ball map measurably, preserving it everywhere on
its domain and identifying every conditioned source box with actual manifold volume. -/
theorem exists_measurable_extension_riemannianBallProbability
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g)
    (o : M) {R : ℝ} (hR : 0 < R) {Z : Type*} [MeasurableSpace Z] [Nonempty Z]
    (F : riemannianClosedBallOf g o R → Z) (hF : Measurable F) :
    ∃ G : M → Z, Measurable G ∧
      (∀ x : riemannianClosedBallOf g o R, G (x : M) = F x) ∧
      ∀ A : Set Z, MeasurableSet A →
        (riemannianBallProbability g hg o R hR :
          Measure (riemannianClosedBallOf g o R)) (F ⁻¹' A) =
          (riemannianVolumeMeasure I M g (riemannianBallOf g o R))⁻¹ *
            riemannianVolumeMeasure I M g (riemannianBallOf g o R ∩ G ⁻¹' A) ∧
        ((riemannianBallProbability g hg o R hR :
          Measure (riemannianClosedBallOf g o R))[|F ⁻¹' A]).map Subtype.val =
          (riemannianVolumeMeasure I M g)[|riemannianBallOf g o R ∩ G ⁻¹' A] := by
  have hK : MeasurableSet (riemannianClosedBallOf g o R) :=
    (isClosed_le (continuous_riemannianEDist g o) continuous_const).measurableSet
  have hball : MeasurableSet (riemannianBallOf g o R) :=
    (isOpen_lt (continuous_riemannianEDist g o) continuous_const).measurableSet
  obtain ⟨G, hG, hGF⟩ := (MeasurableEmbedding.subtype_coe hK).exists_measurable_extend hF
    (fun _ => inferInstance)
  refine ⟨G, hG, fun x => congrFun hGF x, ?_⟩
  intro A hA
  have hpre : F ⁻¹' A = (Subtype.val : riemannianClosedBallOf g o R → M) ⁻¹' (G ⁻¹' A) := by
    ext x
    change F x ∈ A ↔ G (x : M) ∈ A
    rw [show G (x : M) = F x from congrFun hGF x]
  constructor
  · have H := congrArg (fun m : Measure M => m (G ⁻¹' A))
      (map_subtype_riemannianBallProbability g hg o R hR)
    rw [Measure.map_apply measurable_subtype_coe (hG hA),
      ProbabilityTheory.cond, Measure.smul_apply, Measure.restrict_apply (hG hA)] at H
    rw [hpre]
    simpa only [smul_eq_mul, inter_comm] using H
  rw [hpre, ProbabilityTheory.map_cond_preimage _ measurable_subtype_coe (hG hA),
    map_subtype_riemannianBallProbability,
    ProbabilityTheory.cond_cond_eq_cond_inter' hball (hG hA)
      (riemannianBall_volume_ne_zero_ne_top g hg o hR).2]

/-- The exact exhaustion weight and original map equal unit-ball-normalized
actual source volume pushed through any measurable extension agreeing on the ball. -/
theorem unit_normalized_ball_map_eq_volume_restrict_map
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g)
    (o : M) {R : ℝ} (hR : 0 < R) {Z : Type*} [MeasurableSpace Z]
    (F : riemannianClosedBallOf g o R → Z) (G : M → Z) (hG : Measurable G)
    (hGF : ∀ x : riemannianClosedBallOf g o R, G (x : M) = F x) :
    let μ := riemannianVolumeMeasure I M g
    (((μ (riemannianBallOf g o R) / μ (riemannianBallOf g o 1)).toNNReal •
      ((riemannianBallProbability g hg o R hR).map F).toFiniteMeasure :
        FiniteMeasure Z) : Measure Z) =
      (μ (riemannianBallOf g o 1))⁻¹ • (μ.restrict (riemannianBallOf g o R)).map G := by
  dsimp only
  have hvolR := riemannianBall_volume_ne_zero_ne_top g hg o hR
  have hvol1 := riemannianBall_volume_ne_zero_ne_top g hg o (by norm_num : 0 < (1 : ℝ))
  simp only [FiniteMeasure.toMeasure_smul,
    ProbabilityMeasure.toMeasure_comp_toFiniteMeasure_eq_toMeasure,
    ProbabilityMeasure.toMeasure_map, ENNReal.smul_def]
  rw [ENNReal.coe_toNNReal (ENNReal.div_ne_top hvolR.2 hvol1.1)]
  have heq : G ∘ (Subtype.val : riemannianClosedBallOf g o R → M) = F := funext hGF
  rw [← heq, ← Measure.map_map hG measurable_subtype_coe,
    map_subtype_riemannianBallProbability, ProbabilityTheory.cond,
    Measure.map_smul _ hG.aemeasurable, smul_smul]
  congr 1
  rw [div_eq_mul_inv]
  calc
    _ = (riemannianVolumeMeasure I M g (riemannianBallOf g o 1))⁻¹ *
        (riemannianVolumeMeasure I M g (riemannianBallOf g o R) *
          (riemannianVolumeMeasure I M g (riemannianBallOf g o R))⁻¹) := by ac_rfl
    _ = _ := by rw [ENNReal.mul_inv_cancel hvolR.1 hvolR.2, mul_one]
end DifferentialGeometry
