/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.Scalar.Recovered.Geometry.RicciLimit.ComponentSplittingLimit
import RicciFlow.CheegerNaber2015.Scalar.Recovered.MeasureTheory.ReferenceMeanNormalization
import RicciFlow.CheegerNaber2015.Scalar.Recovered.Geometry.Operator.LocalHarmonicCombination
import DifferentialGeometry.Geometry.Metric.Coordinates.InnerExpansion

/-! Actual gradient-length means normalize scalar harmonic maps to splitting maps. -/
noncomputable section
open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff Topology ProbabilityTheory ENNReal
namespace DifferentialGeometry
open Geometry.Operator Geometry.Connection Geometry.Riemannian
  Integral.Measure Geometry.Riemannian.VolumeComparison
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]

/-- Normalize a scalar harmonic map by its actual mean gradient length on one
fixed reference ball. Local square oscillation and local gradient bounds give
all splitting conditions at every fixed radius. The reference means need not
converge, and their positivity is derived before taking the inverse scale. -/
theorem eventually_componentSplitting_after_inverse_gradient_mean
    (M : ℕ → Type*) [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace H (M i)]
    [∀ i, IsManifold I ∞ (M i)] [∀ i, T2Space (M i)]
    [∀ i, T2Space (TangentBundle I (M i))] [∀ i, SigmaCompactSpace (M i)]
    [∀ i, ConnectedSpace (M i)]
    (g : ∀ i, SmoothRiemannianMetric I (M i))
    (hg : ∀ i, RiemannianMetricComplete (g i)) (o : ∀ i, M i)
    (hn : 2 ≤ Module.finrank ℝ E)
    (κ : ℕ → ℝ) (hκ : ∀ i, 0 ≤ κ i) (hκzero : Tendsto κ atTop (𝓝 0))
    (f : ∀ i, M i → ℝ) {b δ : ℝ} (hb : 0 < b) (hδ : δ < 1)
    (hgeom : ∀ R : ℝ, 0 < R → ∀ᶠ i in atTop,
      ricciBoundedBelowOn (g i) (riemannianBallOf (g i) (o i) R) (-κ i) ∧
      ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (f i) (riemannianBallOf (g i) (o i) R) ∧
      ∀ x, x ∈ riemannianBallOf (g i) (o i) R →
        laplacian (LeviCivita (g i)) (g i) (f i) x = 0)
    (hbound : ∀ R : ℝ, 0 < R → ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ i in atTop,
      ∀ x, x ∈ riemannianBallOf (g i) (o i) R →
        Real.sqrt (normGradSqFun (g i) (f i) x) ≤ C) :
    let : ∀ i, MeasurableSpace (M i) := fun i => borel (M i)
    let F := fun i x => Real.sqrt (normGradSqFun (g i) (f i) x)
    let ν := fun i => (riemannianVolumeMeasure I (M i) (g i))[|
      riemannianBallOf (g i) (o i) b]
    let m := fun i => ∫ x, F i x ∂ν i
    (∀ᶠ i in atTop, Integrable (F i) (ν i) ∧ (∫ x, |F i x - 1| ∂ν i) ≤ δ) →
    (∀ R : ℝ, 0 < R → Tendsto (fun i => ∫⁻ x, ‖F i x - m i‖ₑ ^ 2
      ∂(riemannianVolumeMeasure I (M i) (g i))[|riemannianBallOf (g i) (o i) R])
        atTop (𝓝 0)) →
    (∀ᶠ i in atTop, 0 < m i ∧ 0 < (m i)⁻¹ ∧
      (m i)⁻¹ ≤ (1 - δ)⁻¹ ∧ |(m i)⁻¹ - 1| ≤ δ / (1 - δ)) ∧
    ∀ R : ℝ, 0 < R → ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop,
      IsComponentSplittingOnBall (g i)
        (fun (_ : Fin 1) x => (m i)⁻¹ * f i x) (o i) R ε := by
  let : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  let : ∀ i, MeasurableSpace (M i) := fun i => borel (M i)
  let : ∀ i, BorelSpace (M i) := fun _ => ⟨rfl⟩
  dsimp only
  intro href hosc
  let F := fun i x => Real.sqrt (normGradSqFun (g i) (f i) x)
  let vol := fun i => riemannianVolumeMeasure I (M i) (g i)
  let ball := fun i R => riemannianBallOf (g i) (o i) R
  let ν := fun i => (vol i)[|ball i b]
  let m := fun i => ∫ x, F i x ∂ν i
  let h := fun i x => (m i)⁻¹ * f i x
  let S := (1 - δ)⁻¹
  have hS : 0 ≤ S := inv_nonneg.mpr (by linarith)
  let : ∀ i, IsProbabilityMeasure (ν i) := fun i =>
    isProbabilityMeasure_cond_riemannianBall (g i) (hg i) (o i) hb
  have hU (i : ℕ) (R : ℝ) : IsOpen (ball i R) :=
    isOpen_lt (continuous_riemannianEDist (g i) (o i)) continuous_const
  have hp : ∀ᶠ i in atTop, 0 < m i ∧ 0 < (m i)⁻¹ ∧
      (m i)⁻¹ ≤ S ∧ |(m i)⁻¹ - 1| ≤ δ / (1 - δ) := by
    filter_upwards [href] with i hi
    exact positive_inverse_integral_bounds_of_unit_error hi.1 hδ hi.2
  have hnorm (R : ℝ) (i : ℕ)
      (hi : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (f i) (ball i R)) (hm : 0 < (m i)⁻¹)
      (x : M i) (hx : x ∈ ball i R) :
      Real.sqrt (normGradSqFun (g i) (h i) x) = (m i)⁻¹ * F i x := by
    have hd := (hi.contMDiffAt ((hU i R).mem_nhds hx)).mdifferentiableAt (by simp)
    have hh := Geometry.Connection.gradFun_const_smul (g i) (m i)⁻¹ hd
    change gradFun (g i) (h i) x = (m i)⁻¹ • gradFun (g i) (f i) x at hh
    rw [normGradSqFun_def, hh, sqrt_inner_smul, abs_of_pos hm]
    rfl
  have hunit (R : ℝ) (hR : 0 < R) :
      Tendsto (fun i => ∫⁻ x, ENNReal.ofReal |(m i)⁻¹ * F i x - 1|
        ∂(vol i)[|ball i R]) atTop (𝓝 0) := by
    let μ := fun i => (vol i)[|ball i R]
    let : ∀ i, IsProbabilityMeasure (μ i) := fun i =>
      isProbabilityMeasure_cond_riemannianBall (g i) (hg i) (o i) hR
    apply (tendsto_unit_error_after_inverse_reference_mean μ ν F hδ href ?_ (hosc R hR)).2
    filter_upwards [hgeom R hR] with i hi
    have hc : ContinuousOn (F i) (ball i R) := by
      exact (contMDiffOn_inner_gradFun (g i) (hU i R) hi.2.1 hi.2.1).continuousOn.sqrt
    have hv := riemannianBall_volume_ne_zero_ne_top (g i) (hg i) (o i) hR
    exact (aemeasurable_smul_measure_iff (ENNReal.inv_ne_zero.mpr hv.2)).mpr
      (hc.aestronglyMeasurable (hU i R).measurableSet).aemeasurable
  refine ⟨hp, ?_⟩
  apply eventually_componentSplitting_of_local_gram_limits M g hg o hn κ hκ hκzero
    (fun i (_ : Fin 1) => h i)
  · intro R hR
    filter_upwards [hgeom R hR] with i hi
    have hh := contMDiffOn_harmonic_combination (g i) (fun _ : Fin 1 => f i)
      (hU i R) (fun _ => hi.2.1) (fun _ => hi.2.2) (fun _ => (m i)⁻¹)
    simp only [Fin.sum_univ_one] at hh
    exact ⟨hi.1, fun _ => hh.1, fun _ => hh.2⟩
  · intro R hR
    obtain ⟨C, hC, hCb⟩ := hbound R hR
    refine ⟨S * C, mul_nonneg hS hC, ?_⟩
    filter_upwards [hgeom R hR, hp, hCb] with i hi hpi hCi
    intro _ x hx
    change Real.sqrt (normGradSqFun (g i) (h i) x) ≤ S * C
    rw [hnorm R i hi.2.1 hpi.2.1 x hx]
    exact mul_le_mul hpi.2.2.1 (hCi x hx) (Real.sqrt_nonneg _) hS
  · intro R hR j l
    have heq : j = l := Subsingleton.elim _ _
    simp only [heq, ite_true]
    change Tendsto (fun i => ∫⁻ x, ENNReal.ofReal
      |normGradSqFun (g i) (h i) x - 1| ∂(vol i)[|ball i R]) atTop (𝓝 0)
    obtain ⟨C, hC, hCb⟩ := hbound R hR
    have hD : 0 ≤ S * C + 1 := by positivity
    have ht := ENNReal.Tendsto.const_mul (hunit R hR)
      (Or.inr (ENNReal.ofReal_ne_top : ENNReal.ofReal (S * C + 1) ≠ ⊤))
    rw [mul_zero] at ht
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
      (Eventually.of_forall fun _ => bot_le)
    filter_upwards [hgeom R hR, hp, hCb] with i hi hpi hCi
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply lintegral_mono_ae
    apply ProbabilityTheory.ae_cond_of_forall_mem (hU i R).measurableSet
    intro x hx
    let t := (m i)⁻¹ * F i x
    have ht0 : 0 ≤ t := mul_nonneg hpi.2.1.le (Real.sqrt_nonneg _)
    have htC : t ≤ S * C := mul_le_mul hpi.2.2.1 (hCi x hx) (Real.sqrt_nonneg _) hS
    have he : normGradSqFun (g i) (h i) x = t ^ 2 := by
      dsimp only [t]
      rw [← hnorm R i hi.2.1 hpi.2.1 x hx, Real.sq_sqrt
        (normGradSqFun_nonneg (g i) (h i) x)]
    rw [he, ← ENNReal.ofReal_mul hD]
    apply ENNReal.ofReal_le_ofReal
    change |t ^ 2 - 1| ≤ (S * C + 1) * |t - 1|
    calc
      _ = |t - 1| * (t + 1) := by
        rw [show t ^ 2 - 1 = (t - 1) * (t + 1) by ring, abs_mul,
          abs_of_nonneg (by linarith : 0 ≤ t + 1)]
      _ ≤ |t - 1| * (S * C + 1) :=
        mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
      _ = _ := mul_comm _ _
end DifferentialGeometry
