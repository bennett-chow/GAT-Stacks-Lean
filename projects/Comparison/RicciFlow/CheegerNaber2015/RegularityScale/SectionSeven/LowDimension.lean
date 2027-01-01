/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.RegularityScale.SectionSeven.LocalMeasure
import DifferentialGeometry.Geometry.Curvature.DimensionOne.Flat
import DifferentialGeometry.Geometry.Curvature.DimensionTwo.RicciScalar
import DifferentialGeometry.Geometry.Curvature.RiemannRicciNorm

/-! # The two-sided Ricci curvature estimate in dimensions one through three -/

noncomputable section
open Bundle Manifold Set Filter Metric MeasureTheory
open scoped Manifold ContDiff Topology ENNReal
namespace DifferentialGeometry
open Geometry.Operator Geometry.Connection Geometry.Curvature Geometry.Riemannian Tensor0SBundle
  Integral.Measure HarmonicRadius

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Coordinates n) M]
    [IsManifold (𝓡 n) ∞ M] [T2Space M]

/-- Both contractions use the same orthonormal two-frame. -/
theorem riemannCurvatureNorm_le_four_ricci_of_dim_two (hn : n = 2)
    (g : SmoothRiemannianMetric (𝓡 n) M) (x : M) :
    riemannCurvatureNorm g x ≤ 4 * Real.sqrt (normSq0S g x 2 (metricRicciAt g x)) := by
  have hd : Module.finrank ℝ (Coordinates n) = 2 := finrank_euclideanSpace_fin.trans hn
  have hdT : Module.finrank ℝ (TangentSpace (𝓡 n) x) = 2 := hd
  obtain ⟨b, hb⟩ := exists_orthonormal_basis g x
  let i : Fin (Module.finrank ℝ (TangentSpace (𝓡 n) x)) := ⟨0, by omega⟩
  let K := metricScalarAt g x / 2
  let N := Real.sqrt (normSq0S g x 2 (metricRicciAt g x))
  have hK : |K| ≤ N := by
    have hr := abs_apply_le_norm0S g x 2 (metricRicciAt g x) (vec2 (I := 𝓡 n) (x := x) (b i) (b i))
    rw [metricRicciAt_apply_eq_ricciTensor,
      ricciTensor_eq_half_metricScalarAt_mul_inner_of_finrank_eq_two g hd x, hb] at hr
    simpa only [Fin.prod_univ_two, vec2, ite_self, hb, ite_true, Real.sqrt_one, mul_one] using hr
  have hcomp (a : Fin 4 → Fin (Module.finrank ℝ (TangentSpace (𝓡 n) x))) :
      |component0S b (metricRm04 g x) a| ≤ N := by
    let w := fun k => b (a k)
    have hw : w = vec4 (I := 𝓡 n) (x := x) (b (a 0)) (b (a 1)) (b (a 2)) (b (a 3)) := by
      funext k; fin_cases k <;> rfl
    change |metricRm04 g x w| ≤ N
    rw [hw]
    change |metricRm04StandardAt g x (b (a 0)) (b (a 1)) (b (a 2)) (b (a 3))| ≤ N
    rw [metricRm04StdAt_eq_scalar_div_two_of_finrank_eq_two g hd, abs_mul]
    apply (mul_le_mul_of_nonneg_left _ (abs_nonneg K)).trans ((mul_one |K|).le.trans hK)
    simp only [hb]
    split_ifs <;> norm_num
  have hh := sqrt_normSq0S_le_card_of_component_bound g x 4 b
    (metricInverseInBasis_of_orthonormal g b hb) (metricRm04 g x) N (Real.sqrt_nonneg _) hcomp
  change Real.sqrt (normSq0S g x 4 (metricRm04 g x)) ≤ _
  simpa only [Fintype.card_fun, Fintype.card_fin, hdT, show (2 : ℕ) ^ 4 = 16 from rfl,
    Nat.cast_ofNat, show Real.sqrt 16 = 4 by norm_num] using hh

/-- The universal constant uses a pinned three-dimensional algebraic estimate.
Two-sided Ricci bounds control all original sectional directions for n≤3. -/
theorem riemannCurvatureNorm_le_of_dim_le_three (hn : n ≤ 3)
    (g : SmoothRiemannianMetric (𝓡 n) M) (x : M)
    (hRic : Real.sqrt (normSq0S g x 2 (metricRicciAt g x)) ≤ (n : ℝ) - 1) :
    riemannCurvatureNorm g x ≤ 126 := by
  have hd : Module.finrank ℝ (Coordinates n) = n := finrank_euclideanSpace_fin
  by_cases h : n ≤ 1
  · have hz := metricRm04At_eq_zero_of_finrank_le_one g (hd.trans_le h) x
    change Real.sqrt (normSq0S g x 4 (metricRm04At g x)) ≤ _
    rw [hz, (normSq0S_eq_zero_iff ..).mpr rfl, Real.sqrt_zero]
    norm_num
  by_cases h2 : n = 2
  · apply (riemannCurvatureNorm_le_four_ricci_of_dim_two h2 g x).trans
    have hh : (n : ℝ) = 2 := by exact_mod_cast h2
    linarith
  have h3 : n = 3 := by omega
  have hT : Module.finrank ℝ (TangentSpace (𝓡 n) x) = 3 := hd.trans h3
  apply (sqrt_normSq_metricRm04_le_ricci_three g x hT).trans
  change 63 * Real.sqrt (normSq0S g x 2 (metricRicciAt g x)) ≤ 126
  have hh : (n : ℝ) = 3 := by exact_mod_cast h3
  linarith

variable [T2Space (TangentBundle (𝓡 n) M)] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- In dimensions one, two, and three the curvature conclusion (1.9) holds directly. -/
theorem average_curvature_of_dim_le_three (hn : 1 ≤ n) (hd : n ≤ 3)
    (g : SmoothRiemannianMetric (𝓡 n) M) (hg : RiemannianMetricComplete g)
    (hRic : ∀ x, Real.sqrt (normSq0S g x 2 (metricRicciAt g x)) ≤ (n : ℝ) - 1)
    (o : M) {q : ℝ} (hq : 0 ≤ q) :
    IntegrableOn (fun x => riemannCurvatureNorm g x ^ q) (riemannianBallOf g o 1)
        (riemannianVolumeMeasure (𝓡 n) M g) ∧
      (∫ x in riemannianBallOf g o 1, riemannCurvatureNorm g x ^ q
        ∂riemannianVolumeMeasure (𝓡 n) M g) /
          (riemannianVolumeMeasure (𝓡 n) M g).real (riemannianBallOf g o 1) ≤ (126 : ℝ) ^ q := by
  let μ := riemannianVolumeMeasure (𝓡 n) M g
  let B := riemannianBallOf g o 1
  let K := riemannianClosedBallOf g o 1
  have hdim : Module.finrank ℝ (Coordinates n) = n := finrank_euclideanSpace_fin
  let : NeZero (Module.finrank ℝ (Coordinates n)) := ⟨by omega⟩
  let : IsFiniteMeasureOnCompacts μ := riemannianVolumeMeasure_isFiniteMeasureOnCompacts g
  have hK : IsCompact K := hg.closedEBall_isCompact _ _
  have hBK : B ⊆ K := fun y hy => (show riemannianEDistOf g o y < ENNReal.ofReal 1 from hy).le
  let : IsFiniteMeasure (μ.restrict B) := isFiniteMeasure_restrict.mpr
    ((measure_mono hBK).trans_lt hK.measure_lt_top).ne
  have hc := (continuous_riemannCurvatureNorm g).rpow_const (fun _ => Or.inr hq)
  have hi : IntegrableOn (fun x => riemannCurvatureNorm g x ^ q) B μ :=
    (hc.continuousOn.integrableOn_compact hK).mono_set hBK
  refine ⟨hi, ?_⟩
  have hh := integral_mono hi (integrable_const ((126 : ℝ) ^ q)) (fun x =>
    Real.rpow_le_rpow (riemannCurvatureNorm_nonneg g x)
      (riemannCurvatureNorm_le_of_dim_le_three hd g x (hRic x)) hq)
  rw [integral_const] at hh
  change _ ≤ (μ.restrict B).real univ • (126 : ℝ) ^ q at hh
  rw [show (μ.restrict B).real univ = μ.real B by simp [Measure.real]] at hh
  change (∫ x in B, riemannCurvatureNorm g x ^ q ∂μ) / μ.real B ≤ _
  by_cases hb : μ.real B = 0
  · rw [hb, div_zero]; positivity
  apply (div_le_iff₀ (lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hb))).mpr
  exact hh.trans_eq (mul_comm _ _)

end DifferentialGeometry
