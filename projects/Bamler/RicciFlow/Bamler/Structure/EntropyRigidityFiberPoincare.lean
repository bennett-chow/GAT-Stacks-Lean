/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.EntropyRigidityWeightIntegralGradient
import RicciFlow.Analysis.Integration.Measure.CoordinateFiberIntegralDerivative
import RicciFlow.Analysis.Integration.PoincareBall
import RicciFlow.LinearAlgebra.Matrix.DeterminantSqrtNearIdentity

/-! # Small derivative and Poincare bounds for the actual entropy fiber sum

The actual cutoff and full coordinate fibers satisfy the integrated derivative
and L1 Poincare estimates after `eq_nab_w_bound` and at `eq_tdw_poincare` in
Bamler III, arXiv:2009.03243v2. The mean is the actual Euclidean ball average.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Manifold MeasureTheory DifferentialGeometry
  DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
  DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Integral.Measure
  DifferentialGeometry.PDE.RicciFlow.Entropy
open scoped Manifold ContDiff BigOperators ENNReal

namespace RicciFlow.Bamler.Structure

private local instance {X : Type*} [TopologicalSpace X] : MeasurableSpace X := borel X
private local instance {X : Type*} [TopologicalSpace X] : BorelSpace X := ⟨rfl⟩

universe u v w

/-- One universal gradient constant and one positive cutoff threshold per dimension
control the actual full-fiber derivative and oscillation about its nonnegative
actual average. Only primary smooth data and the three original budgets are inputs. -/
theorem exists_pos_entropyRigidityFiber_gradient_poincare_bounds :
    ∃ C : ℝ, 0 < C ∧ ∃ a : ℕ → ℝ, (∀ n, 0 < a n) ∧
      ∀ (E : Type u) (H : Type v) (M : Type w)
      [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
      [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
      [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
      [T2Space M] [CompactSpace M] [I.Boundaryless]
      (g : SmoothRiemannianMetric I M) (f : M → ℝ), ContMDiff I 𝓘(ℝ) ∞ f →
      ∀ (y : Fin (Module.finrank ℝ E) → M → ℝ), (∀ i, ContMDiff I 𝓘(ℝ) ∞ (y i)) →
      ∀ (Z α W A δ : ℝ), 0 < Z → α ∈ Ioc (0 : ℝ) (a (Module.finrank ℝ E)) → W ≤ 0 →
      let μ := riemannianVolumeMeasure I M g
      let ν := perelmanWeightedMeasure μ (Module.finrank ℝ E) 1 f
      (∫ x, normGradSqFun g f x ∂ν) ≤ A →
      (∫ x, |f x - (∑ i, y i x ^ 2) / 4 - W| ∂ν) ≤ δ →
      (∫ x, ∑ i, Real.sqrt (normSq0S g x 2 (hessTensorAt g (y i) x)) ∂ν) ≤ δ →
      let Y := fun q => WithLp.toLp 2 (fun i => y i q)
      let u := fun z => ∑ᶠ q : Y ⁻¹' {z}, entropyRigidityWeight g f y Z α q
      let B := Metric.ball (0 : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) (2 * Real.sqrt Z)
      let m := ⨍ z in B, u z ∂volume
      let K := 2 * (C * (Real.exp (Z + 2) / perelmanDensityPrefactor (Module.finrank ℝ E) 1) *
        (Real.sqrt A * Real.sqrt δ + 4 * δ / α))
      0 ≤ m ∧ (∫ z in B, ‖fderiv ℝ u z‖ ∂volume) ≤ K ∧
        (∫ z in B, |u z - m| ∂volume) ≤
          DeGiorgi.CPoincVal (Module.finrank ℝ E) * (2 * Real.sqrt Z) * K := by
  classical
  obtain ⟨C, hC, hbase⟩ := exists_pos_entropyRigidityWeight_integral_gradient_bound.{u,v,w}
  have heps : 0 < Real.sqrt 2 - 1 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg (2 : ℝ)]
  choose ρ hρpos hρhalf hdet using fun n => Matrix.exists_pos_det_sqrt_tolerance n heps
  let a := fun n => ρ n ^ 2 / (2 * ((n : ℝ) + 1) ^ 2)
  refine ⟨C, hC, a, (fun n => div_pos (sq_pos_of_pos (hρpos n)) (by positivity)), ?_⟩
  intro E H M _ _ _ _ I _ _ _ _ _ _ g f hf y hy Z α W A δ hZ hα hW μ ν hA hδ hH
  let n := Module.finrank ℝ E
  let wt := entropyRigidityWeight g f y Z α
  let Y := fun q => WithLp.toLp 2 (fun i => y i q)
  let B := Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (2 * Real.sqrt Z)
  let U := fun z => ∑ᶠ q : Y ⁻¹' {z}, wt q
  let F := fun q => Real.sqrt (normGradSqFun g wt q)
  let G : M → Matrix (Fin n) (Fin n) ℝ :=
    fun q i j => g.inner q (gradientFun g (y i) q) (gradientFun g (y j) q)
  let J := fun q => Real.sqrt (G q).det
  let S := {q | (∑ i, y i q ^ 2) / 4 ≤ Z}
  let : IsFiniteMeasure μ := riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace g
  have intμ {v : M → ℝ} (hv : Continuous v) : Integrable v μ :=
    hv.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hw : ContMDiff I 𝓘(ℝ) ∞ wt := (entropyRigidityWeight_spec g hf y hy Z hα.1).1
  have hwc : HasCompactSupport wt := HasCompactSupport.of_compactSpace _
  have hreg := entropyRigidityWeight_regular g hf y hy Z ⟨hρpos n, hρhalf n⟩ hα
  have hgram (q : M) (hq : q ∈ tsupport wt) :
      (∑ i, ∑ j, |G q i j - (if i = j then 1 else 0)|) ≤ (1 / 2 : ℝ) :=
    ((hreg q hq).1).trans (hρhalf n)
  let L := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n => ℝ)
  have hY : Continuous Y := L.symm.continuous.comp (continuous_pi fun i => (hy i).continuous)
  have hloc : IsLocalDiffeomorphOn I 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ Y (tsupport wt) :=
    fun q => (hreg q q.property).2
  have hU : ContDiff ℝ (⊤ : ℕ∞) U :=
    contMDiff_iff_contDiff.mp (hw.finsum_fiber_of_isLocalDiffeomorphOn hwc hY hloc)
  have hF : Continuous F := (normGradSqFun_continuous g hw).sqrt
  have hG : Continuous G := continuous_pi fun i => continuous_pi fun j =>
    (contMDiff_g_inner_of_smooth_sections g
      ⟨gradientFun g (y i), gradientFun_smooth g (hy i)⟩
      ⟨gradientFun g (y j), gradientFun_smooth g (hy j)⟩).continuous
  have hFJ (q : M) : F q * J q ≤ F q * Real.sqrt 2 := by
    by_cases hq : q ∈ tsupport wt
    · have hh := (hdet n (G q) ((hreg q hq).1)).2
      exact mul_le_mul_of_nonneg_left (by linarith [le_abs_self (J q - 1)])
        (Real.sqrt_nonneg _)
    · have hv : gradFun g wt q = 0 := by
        by_contra hn
        exact hq (support_gradFun_subset g wt hn)
      have hz : F q = 0 := by simp only [F, normGradSqFun, hv, map_zero, Real.sqrt_zero]
      simp only [hz, zero_mul, le_refl]
  have hpre : Y ⁻¹' B ⊆ S := by
    intro q hq
    have hn : ‖Y q‖ < 2 * Real.sqrt Z := by
      change Y q ∈ Metric.ball 0 (2 * Real.sqrt Z) at hq
      simpa only [Metric.mem_ball, dist_zero_right] using hq
    have hsq := pow_le_pow_left₀ (norm_nonneg (Y q)) hn.le 2
    have he : ‖Y q‖ ^ 2 = ∑ i, y i q ^ 2 := EuclideanSpace.real_norm_sq_eq (Y q)
    change (∑ i, y i q ^ 2) / 4 ≤ Z
    nlinarith [Real.sq_sqrt hZ.le]
  have hhalf : α ∈ Ioc (0 : ℝ) ((1 / 2 : ℝ) ^ 2 / (2 * ((n : ℝ) + 1) ^ 2)) := by
    refine ⟨hα.1, hα.2.trans ?_⟩
    exact div_le_div_of_nonneg_right (sq_le_sq₀ (hρpos n).le (by norm_num) |>.mpr
      (hρhalf n)) (by positivity)
  have hraw := integral_norm_fderiv_finsum_coordinate_fiber_le g y hy hw hwc hgram
    (B := B) measurableSet_ball
  have hJ : (∫ q in Y ⁻¹' B, F q * J q ∂μ) ≤
      (∫ q in Y ⁻¹' B, F q ∂μ) * Real.sqrt 2 := by
    rw [← integral_mul_const]
    exact integral_mono (intμ (hF.mul hG.matrix_det.sqrt)).integrableOn
      (intμ (hF.mul continuous_const)).integrableOn hFJ
  have hsub : (∫ q in Y ⁻¹' B, F q ∂μ) ≤ ∫ q in S, F q ∂μ :=
    setIntegral_mono_set (intμ hF).integrableOn (ae_of_all _ fun _ => Real.sqrt_nonneg _)
      (ae_of_all _ fun q hq => hpre hq)
  have hderiv : (∫ z in B, ‖fderiv ℝ U z‖ ∂volume) ≤
      2 * (C * (Real.exp (Z + 2) / perelmanDensityPrefactor n 1) *
        (Real.sqrt A * Real.sqrt δ + 4 * δ / α)) := by
    calc
      _ ≤ Real.sqrt 2 * ∫ q in Y ⁻¹' B, F q * J q ∂μ := hraw
      _ ≤ Real.sqrt 2 * ((∫ q in Y ⁻¹' B, F q ∂μ) * Real.sqrt 2) :=
        mul_le_mul_of_nonneg_left hJ (Real.sqrt_nonneg _)
      _ = 2 * ∫ q in Y ⁻¹' B, F q ∂μ := by
        calc
          _ = (Real.sqrt 2) ^ 2 * ∫ q in Y ⁻¹' B, F q ∂μ := by ring
          _ = _ := by rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      _ ≤ 2 * ∫ q in S, F q ∂μ := mul_le_mul_of_nonneg_left hsub (by norm_num)
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (hbase E H M I g f hf y hy Z α W A δ hhalf hW hA hδ hH) (by norm_num)
  refine ⟨average_nonneg (fun z => finsum_nonneg fun q =>
    (entropyRigidityWeight_spec g hf y hy Z hα.1).2.1 q |>.1), hderiv, ?_⟩
  exact (DeGiorgi.integral_abs_sub_average_ball_le hU
    (mul_pos (by norm_num) (Real.sqrt_pos.mpr hZ))).trans
      (mul_le_mul_of_nonneg_left hderiv (mul_nonneg
        (by unfold DeGiorgi.CPoincVal; positivity) (by positivity)))

end RicciFlow.Bamler.Structure
