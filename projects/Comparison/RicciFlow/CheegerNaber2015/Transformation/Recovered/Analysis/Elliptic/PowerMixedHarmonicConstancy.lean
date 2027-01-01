/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.Transformation.Recovered.Analysis.Elliptic.SublinearMixedHarmonicConstancy
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Original CN-type power gradient growth gives mixed constancy with one reference mean. -/
noncomputable section
open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff Topology ENNReal ProbabilityTheory
namespace DifferentialGeometry
open Geometry.Operator Geometry.Connection Geometry.Riemannian
  Geometry.Riemannian.VolumeComparison Integral.Measure
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]

/-- The original power gradient envelope with exponent below one half supplies
the sublinear mixed-growth hypothesis. Positive first energy supplies the actual
exterior points; all balls use the same actual unit-ball mean. -/
theorem tendsto_mixed_gram_error_about_unit_mean_zero_of_power_gradient_growth
    (M : ℕ → Type*) [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace H (M i)]
    [∀ i, IsManifold I ∞ (M i)] [∀ i, BoundarylessManifold I (M i)]
    [∀ i, T2Space (M i)] [∀ i, T2Space (TangentBundle I (M i))]
    [∀ i, SigmaCompactSpace (M i)] [∀ i, ConnectedSpace (M i)]
    (g : ∀ i, SmoothRiemannianMetric I (M i))
    (hg : ∀ i, RiemannianMetricComplete (g i)) (o : ∀ i, M i)
    (hn : 2 ≤ Module.finrank ℝ E)
    (q : ℕ → ℝ) (hq : ∀ i, 0 ≤ q i) (hqzero : Tendsto q atTop (𝓝 0))
    (K α : ℝ) (hK : 0 ≤ K) (hα : 2 * α < 1)
    (f h : ∀ i, M i → ℝ) (c : ℝ) (hc : 0 < c)
    (hgeom : ∀ R : ℝ, 0 < R → ∀ᶠ i in atTop,
      ricciBoundedBelowOn (g i) (riemannianBallOf (g i) (o i) (36 * R))
        (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-(q i ^ 2))) ∧
      ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (f i) (riemannianBallOf (g i) (o i) (8 * R)) ∧
      ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (h i) (riemannianBallOf (g i) (o i) (8 * R)) ∧
      (∀ x ∈ riemannianBallOf (g i) (o i) (8 * R),
        laplacian (LeviCivita (g i)) (g i) (f i) x = 0) ∧
      (∀ x ∈ riemannianBallOf (g i) (o i) (8 * R),
        laplacian (LeviCivita (g i)) (g i) (h i) x = 0) ∧
      (∀ x ∈ riemannianBallOf (g i) (o i) (8 * R),
        Real.sqrt (normGradSqFun (g i) (f i) x) ≤ K * (max 2 (8 * R)) ^ α) ∧
      (∀ x ∈ riemannianBallOf (g i) (o i) (8 * R),
        Real.sqrt (normGradSqFun (g i) (h i) x) ≤ K * (max 2 (8 * R)) ^ α)) :
    let : ∀ i, MeasurableSpace (M i) := fun i => borel (M i)
    let : ∀ i, BorelSpace (M i) := fun _ => ⟨rfl⟩
    let w := fun i x => (g i).inner x (gradFun (g i) (f i) x) (gradFun (g i) (h i) x)
    (∀ R : ℝ, 0 < R → Tendsto (fun i => ∫⁻ x, ENNReal.ofReal
      |normGradSqFun (g i) (f i) x - c|
        ∂(riemannianVolumeMeasure I (M i) (g i))[|riemannianBallOf (g i) (o i) R])
      atTop (𝓝 0)) →
    ∀ r : ℝ, 0 < r →
      Tendsto (fun i => ∫⁻ x, ENNReal.ofReal (normGradSqFun (g i) (w i) x)
        ∂(riemannianVolumeMeasure I (M i) (g i))[|riemannianBallOf (g i) (o i) r])
        atTop (𝓝 0) ∧
      Tendsto (fun i => ∫⁻ x, ‖w i x - ∫ y, w i y
          ∂(riemannianVolumeMeasure I (M i) (g i))[|riemannianBallOf (g i) (o i) 1]‖ₑ ^ 2
        ∂(riemannianVolumeMeasure I (M i) (g i))[|riemannianBallOf (g i) (o i) r])
        atTop (𝓝 0) := by
  let : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  let : ∀ i, MeasurableSpace (M i) := fun i => borel (M i)
  let : ∀ i, BorelSpace (M i) := fun _ => ⟨rfl⟩
  dsimp only
  intro hosc
  let G (R : ℝ) := K * (max 2 (8 * R)) ^ α
  have hG (R : ℝ) (_ : 0 < R) : 0 ≤ G R :=
    mul_nonneg hK (Real.rpow_nonneg (le_trans (by norm_num) (le_max_left _ _)) _)
  have hsub : Tendsto (fun R => (G R) ^ 2 / R) atTop (𝓝 0) := by
    have ht := (tendsto_rpow_neg_atTop (by linarith : 0 < 1 - α * 2)).const_mul
      (K ^ 2 * (8 : ℝ) ^ (α * 2))
    rw [mul_zero] at ht
    apply ht.congr'
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with R hR
    have hRpos : 0 < R := by linarith
    have hm : max (2 : ℝ) (8 * R) = 8 * R := max_eq_right (by linarith)
    change K ^ 2 * (8 : ℝ) ^ (α * 2) * R ^ (-(1 - α * 2)) =
      (K * (max 2 (8 * R)) ^ α) ^ 2 / R
    rw [hm, mul_pow, ← Real.rpow_mul_natCast (by positivity : 0 ≤ 8 * R),
      Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 8) hRpos.le]
    rw [show -(1 - α * 2) = α * 2 - 1 by ring1, Real.rpow_sub_one hRpos.ne']
    norm_num only [Nat.cast_ofNat]
    ring1
  apply tendsto_mixed_gram_error_about_unit_mean_zero_of_positive_energy
    M g hg o hn q hq hqzero G hG hsub f h c hc ?_ hosc
  intro R hR
  filter_upwards [hgeom R hR] with i hi
  rcases hi with ⟨hRic, hf, hh, hfh, hhh, hfb, hhb⟩
  refine ⟨hRic, hf, hh, hfh, hhh, ?_, ?_⟩
  · intro x hx
    exact (Real.sqrt_le_iff).mp (hfb x hx) |>.2
  · intro x hx
    exact (Real.sqrt_le_iff).mp (hhb x hx) |>.2
end DifferentialGeometry
