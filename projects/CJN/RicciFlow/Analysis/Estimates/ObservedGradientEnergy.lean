/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.Analysis.Estimates.LipschitzPartitionGradient

/-! Actual gradient energy on finite observations. Absolute continuity of the
pushed observation measure transfers Rademacher differentiability and volume
almost-everywhere estimates to the observation. Lipschitz control supplies
integrability before the resulting integral inequality is used. -/

noncomputable section
open Set Filter Bundle Manifold MeasureTheory
open scoped NNReal ENNReal Manifold ContDiff Topology
namespace RicciFlow.Analysis.Estimates
open DifferentialGeometry Geometry.Operator Geometry.Riemannian Integral.Measure
open Analysis.Sobolev.IntrinsicLp Analysis.Sobolev.Chart
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Any finite observation measure absolutely continuous with respect to the
actual volume has finite gradient energy for a globally Lipschitz function. -/
theorem integrable_normGradSq_on_observation
    (g : SmoothRiemannianMetric I M)
    (hmetric : ∀ x y : M, edist x y = riemannianEDistOf g x y)
    {D : Set M} (σ : Measure D) [IsFiniteMeasure σ]
    (hσ : σ.map (Subtype.val : D → M) ≪ riemannianVolumeMeasure I M g)
    {u : M → ℝ} {K : ℝ≥0} (hu : LipschitzWith K u) :
    Integrable (fun x : D => normGradSqFun g u x) σ := by
  have hui : ∀ x y, edist (u x) (u y) ≤ (K : ℝ≥0∞) * riemannianEDistOf g x y := by
    intro x y
    simpa only [← hmetric] using hu x y
  have hm := normGradSqFun_aestronglyMeasurable_noncompact g (hσ.ae_le (ae_mdiff_of_lip g hui))
  have hmσ : AEStronglyMeasurable (fun x : D => normGradSqFun g u x) σ :=
    hm.comp_aemeasurable measurable_subtype_coe.aemeasurable
  apply (integrable_const ((K : ℝ) ^ 2)).mono_nonneg hmσ
    (Eventually.of_forall fun x => normGradSqFun_nonneg g u x)
  apply Eventually.of_forall
  intro x
  have hb := grad_norm_le_lip_all g hui (x := (x : M))
  have hs := Real.sq_sqrt (normGradSqFun_nonneg g u x)
  have h0 := Real.sqrt_nonneg (normGradSqFun g u x)
  change Real.sqrt (normGradSqFun g u x) ≤ (K : ℝ) at hb
  nlinarith only [hb, hs, h0, K.coe_nonneg]

/-- A genuine volume-almost-everywhere gradient bound passes to the finite
observation measure and then to its integral. -/
theorem integral_normGradSq_le_observation_majorant
    (g : SmoothRiemannianMetric I M)
    (hmetric : ∀ x y : M, edist x y = riemannianEDistOf g x y)
    {D : Set M} (σ : Measure D) [IsFiniteMeasure σ]
    (hσ : σ.map (Subtype.val : D → M) ≪ riemannianVolumeMeasure I M g)
    {u : M → ℝ} {K : ℝ≥0} (hu : LipschitzWith K u)
    (A : D → ℝ) (hA : Integrable (fun x => A x ^ 2) σ)
    (hgrad : ∀ᵐ x ∂riemannianVolumeMeasure I M g,
      ∀ hx : x ∈ D, normGradSqFun g u x ≤ A ⟨x, hx⟩ ^ 2) :
    (∫ x : D, normGradSqFun g u x ∂σ) ≤ ∫ x : D, A x ^ 2 ∂σ := by
  apply integral_mono_ae (integrable_normGradSq_on_observation g hmetric σ hσ hu) hA
  have hobs := ae_of_ae_map measurable_subtype_coe.aemeasurable (hσ.ae_le hgrad)
  filter_upwards [hobs] with x hx
  exact hx x.property

end RicciFlow.Analysis.Estimates
