/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.EntropyRigidityWeightSublevelMass
import RicciFlow.Analysis.Integration.Measure.CoordinateFiberAreaContinuous
import RicciFlow.LinearAlgebra.Matrix.DeterminantSqrtNearIdentity
import DifferentialGeometry.Geometry.Flow.RicciFlow.Entropy.W.Potential.Defs

/-! # Probability mass and transition mass transported to the actual coordinate fibers

The coordinate Jacobian is retained in the area identity and controlled on the
closed support of the original cutoff. This is the mass-transport step of
`Cl_m_12` in Bamler III, arXiv:2009.03243v2.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Manifold MeasureTheory DifferentialGeometry
  DifferentialGeometry.Geometry.Operator DifferentialGeometry.Integral.Measure
  DifferentialGeometry.PDE.RicciFlow.Entropy
open scoped Manifold ContDiff BigOperators ENNReal

namespace RicciFlow.Bamler.Structure

private local instance {X : Type*} [TopologicalSpace X] : MeasurableSpace X := borel X
private local instance {X : Type*} [TopologicalSpace X] : BorelSpace X := ⟨rfl⟩

universe u v w

/-- A dimension-dependent positive cutoff threshold controls the actual full-fiber
mass from below and its transition mass from above. Only primary smooth data,
canonical probability, the potential lower bound and original moment/error budgets
are required; coordinate regularity, Jacobian bounds and integrability are derived. -/
theorem exists_pos_entropyRigidityFiber_mass_bounds :
    ∃ a : ℕ → ℝ, (∀ n, 0 < a n) ∧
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
      IsProbabilityMeasure ν → (∀ q, -A ≤ f q) →
      (∀ i, (∫ q, y i q ^ 2 ∂ν) ≤ A) →
      (∫ q, |f q - (∑ i, y i q ^ 2) / 4 - W| ∂ν) ≤ δ →
      (∫ q, ∑ i, ∑ j,
        |g.inner q (gradientFun g (y i) q) (gradientFun g (y j) q) -
          (if i = j then 1 else 0)| ∂ν) ≤ δ →
      let wt := entropyRigidityWeight g f y Z α
      let Y := fun q => WithLp.toLp 2 (fun i => y i q)
      let B := Metric.ball (0 : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) (2 * Real.sqrt Z)
      (1 - (Module.finrank ℝ E : ℝ) * A / (4 * Z) - δ - δ / Real.sqrt α ≤
        (2 * perelmanDensityPrefactor (Module.finrank ℝ E) 1 * Real.exp A) *
          ∫ z in B, (∑ᶠ q : Y ⁻¹' {z}, wt q) ∂volume) ∧
      (∫ z in B, (∑ᶠ q : Y ⁻¹' {z}, wt q * (1 - wt q)) ∂volume) ≤
        (2 * Real.exp (Z + 2) / perelmanDensityPrefactor (Module.finrank ℝ E) 1) *
          (δ + δ / Real.sqrt α) := by
  classical
  choose ρ hρpos hρhalf hdet using fun n =>
    Matrix.exists_pos_det_sqrt_tolerance n (by norm_num : (0 : ℝ) < 1 / 2)
  let a := fun n => ρ n ^ 2 / (2 * ((n : ℝ) + 1) ^ 2)
  refine ⟨a, (fun n => div_pos (sq_pos_of_pos (hρpos n)) (by positivity)), ?_⟩
  intro E H M _ _ _ _ I _ _ _ _ _ _ g f hf y hy Z α W A δ hZ hα hW μ ν hprob hflo hmom hdef hgram
  let := hprob
  let n := Module.finrank ℝ E
  let wt := entropyRigidityWeight g f y Z α
  let v := fun q => wt q * (1 - wt q)
  let Y := fun q => WithLp.toLp 2 (fun i => y i q)
  let B := Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (2 * Real.sqrt Z)
  let S := {q | (∑ i, y i q ^ 2) / 4 < Z}
  let G : M → Matrix (Fin n) (Fin n) ℝ :=
    fun q i j => g.inner q (gradientFun g (y i) q) (gradientFun g (y j) q)
  let J := fun q => Real.sqrt (G q).det
  let d := perelmanDensity n 1 f
  let P := perelmanDensityPrefactor n 1
  let K := Real.exp (Z + 2) / P
  have hP : 0 < P := prefactor_pos n zero_lt_one
  have hK : 0 ≤ K := (div_pos (Real.exp_pos _) hP).le
  let : IsFiniteMeasure μ := riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace g
  have intμ {F : M → ℝ} (hF : Continuous F) : Integrable F μ :=
    hF.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hspec := entropyRigidityWeight_spec g hf y hy Z hα.1
  have hw : Continuous wt := hspec.1.continuous
  have hwc : HasCompactSupport wt := HasCompactSupport.of_compactSpace _
  have hv : Continuous v := hw.mul (continuous_const.sub hw)
  have hvc : HasCompactSupport v := HasCompactSupport.of_compactSpace _
  have hw0 (q : M) : 0 ≤ wt q := (hspec.2.1 q).1
  have hv0 (q : M) : 0 ≤ v q := mul_nonneg (hw0 q) (sub_nonneg.mpr (hspec.2.1 q).2)
  have hreg := entropyRigidityWeight_regular g hf y hy Z ⟨hρpos n, hρhalf n⟩ hα
  have hloc : IsLocalDiffeomorphOn I 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ Y (tsupport wt) :=
    fun q => (hreg q q.property).2
  have hlocv : IsLocalDiffeomorphOn I 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ Y (tsupport v) :=
    fun q => (hreg q (tsupport_mul_subset_left q.property)).2
  have hG : Continuous G := continuous_pi fun i => continuous_pi fun j =>
    (contMDiff_g_inner_of_smooth_sections g
      ⟨gradientFun g (y i), gradientFun_smooth g (hy i)⟩
      ⟨gradientFun g (y j), gradientFun_smooth g (hy j)⟩).continuous
  have hJ : Continuous J := hG.matrix_det.sqrt
  have hd : Continuous d := continuous_const.mul hf.continuous.neg.rexp
  have hd0 (q : M) : 0 ≤ d q := mul_nonneg hP.le (Real.exp_pos _).le
  have hS : MeasurableSet S :=
    (isOpen_lt ((continuous_finsetSum _ fun i _ => (hy i).continuous.pow 2).div_const 4)
      continuous_const).measurableSet
  have hpre : Y ⁻¹' B = S := by
    ext q
    change Y q ∈ Metric.ball 0 (2 * Real.sqrt Z) ↔ (∑ i, y i q ^ 2) / 4 < Z
    rw [Metric.mem_ball, dist_zero_right]
    have he : ‖Y q‖ ^ 2 = ∑ i, y i q ^ 2 := EuclideanSpace.real_norm_sq_eq (Y q)
    have hs := Real.sq_sqrt hZ.le
    have hp := Real.sqrt_pos.mpr hZ
    constructor <;> intro hh <;> nlinarith [norm_nonneg (Y q)]
  have harea := integral_finsum_coordinate_fiber_eq_of_continuous g y hy wt hw hwc
    hloc (B := B) measurableSet_ball
  have hareav := integral_finsum_coordinate_fiber_eq_of_continuous g y hy v hv hvc
    hlocv (B := B) measurableSet_ball
  change (∫ z in B, (∑ᶠ q : Y ⁻¹' {z}, wt q)) = ∫ q in Y ⁻¹' B, wt q * J q ∂μ at harea
  change (∫ z in B, (∑ᶠ q : Y ⁻¹' {z}, v q)) = ∫ q in Y ⁻¹' B, v q * J q ∂μ at hareav
  rw [hpre] at harea hareav
  have hνeq (F : M → ℝ) : (∫ q in S, F q ∂ν) = ∫ q in S, d q * F q ∂μ := by
    change (∫ q in S, F q ∂μ.withDensity (fun q => ENNReal.ofReal (d q))) = _
    rw [restrict_withDensity hS,
      integral_withDensity_eq_integral_toReal_smul hd.measurable.ennreal_ofReal (by simp)]
    simp only [ENNReal.toReal_ofReal (hd0 _), smul_eq_mul]
  have hm := entropyRigidityWeight_sublevel_mass_bounds ν g hf y hy hZ hα.1 hW
    hmom hdef hgram
  have hJbounds (q : M) (hq : q ∈ tsupport wt) : (1 / 2 : ℝ) ≤ J q ∧ J q ≤ 2 := by
    have hb := (abs_le.mp (hdet n (G q) (hreg q hq).1).2)
    exact ⟨by linarith [hb.1], by linarith [hb.2]⟩
  have hlow (q : M) : d q * wt q ≤ (2 * P * Real.exp A) * (wt q * J q) := by
    by_cases hq : q ∈ tsupport wt
    · have hdle : d q ≤ P * Real.exp A :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith [hflo q])) hP.le
      calc
        d q * wt q ≤ (P * Real.exp A) * wt q := mul_le_mul_of_nonneg_right hdle (hw0 q)
        _ ≤ (P * Real.exp A) * (2 * (wt q * J q)) :=
          mul_le_mul_of_nonneg_left (by nlinarith [(hJbounds q hq).1, hw0 q])
            (mul_nonneg hP.le (Real.exp_pos _).le)
        _ = _ := by ring
    · have hz : wt q = 0 := image_eq_zero_of_notMem_tsupport hq
      simp only [hz, mul_zero, zero_mul, le_refl]
  have hupp (q : M) : v q * J q ≤ (2 * K) * (d q * v q) := by
    by_cases hq : q ∈ tsupport wt
    · have hpd : 1 ≤ K * d q := by
        have he := Real.exp_le_exp.mpr ((hspec.2.2.2 hq).1)
        have hpe : Real.exp (f q) ≤ Real.exp (Z + 2) := he
        have hmul := mul_le_mul_of_nonneg_right hpe (Real.exp_pos (-f q)).le
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at hmul
        have heq : K * d q = Real.exp (Z + 2) * Real.exp (-f q) := by
          change (Real.exp (Z + 2) / P) * (P * Real.exp (-f q)) = _
          field_simp [hP.ne']
        rwa [heq]
      calc
        v q * J q ≤ v q * 2 := mul_le_mul_of_nonneg_left (hJbounds q hq).2 (hv0 q)
        _ ≤ (v q * 2) * (K * d q) :=
          le_mul_of_one_le_right (mul_nonneg (hv0 q) (by norm_num)) hpd
        _ = _ := by ring
    · have hz : wt q = 0 := image_eq_zero_of_notMem_tsupport hq
      have hvz : v q = 0 := by simp only [v, hz, zero_mul]
      simp only [hvz, zero_mul, mul_zero, le_refl]
  constructor
  · calc
      _ ≤ ∫ q in S, wt q ∂ν := hm.1
      _ = ∫ q in S, d q * wt q ∂μ := hνeq wt
      _ ≤ ∫ q in S, (2 * P * Real.exp A) * (wt q * J q) ∂μ :=
        integral_mono (intμ (hd.mul hw)).integrableOn
          (intμ (continuous_const.mul (hw.mul hJ))).integrableOn hlow
      _ = (2 * P * Real.exp A) * ∫ z in B, (∑ᶠ q : Y ⁻¹' {z}, wt q) := by
        rw [integral_const_mul, ← harea]
  · calc
      _ = ∫ q in S, v q * J q ∂μ := hareav
      _ ≤ ∫ q in S, (2 * K) * (d q * v q) ∂μ :=
        integral_mono (intμ (hv.mul hJ)).integrableOn
          (intμ (continuous_const.mul (hd.mul hv))).integrableOn hupp
      _ = (2 * K) * ∫ q in S, v q ∂ν := by rw [integral_const_mul, ← hνeq v]
      _ ≤ (2 * K) * (δ + δ / Real.sqrt α) :=
        mul_le_mul_of_nonneg_left hm.2 (mul_nonneg (by norm_num) hK)
      _ = _ := by dsimp only [K, P]; ring

end RicciFlow.Bamler.Structure
