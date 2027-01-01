/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.EntropyRigidityFiberMean
import RicciFlow.Analysis.Integration.Measure.CoordinateFiberGaussian
import RicciFlow.Geometry.Flow.RicciFlow.Entropy.GaussianDefectComparison

/-! # Scale-one entropy rigidity from the original analytic inputs

The scale-one case of `Lem_lower_bound_WW` in arXiv:2009.03243v2. All auxiliary
cutoffs and radii are chosen inside the proof before the geometric data. The
continuous clipped-weight area comparison retains the actual Jacobian.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Manifold MeasureTheory DifferentialGeometry
  DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
  DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Integral.Measure
  DifferentialGeometry.PDE.RicciFlow.Entropy
open scoped Manifold ContDiff BigOperators ENNReal Topology

namespace RicciFlow.Bamler.Structure

private local instance {X : Type*} [TopologicalSpace X] : MeasurableSpace X := borel X
private local instance {X : Type*} [TopologicalSpace X] : BorelSpace X := ⟨rfl⟩

universe u v w

/-- A positive error threshold depending only on dimension, the original input
bound and the requested accuracy forces `W ≥ -ε`. The input error is the actual
combined Hessian, Gram and potential-defect integral. Every dimension, either
sign of `W`, and the closed maximal error budget are included. -/
theorem exists_pos_entropyRigidity_scale_one (n : ℕ) (A : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ (E : Type u) (H : Type v) (M : Type w)
      [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
      [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
      [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
      [T2Space M] [CompactSpace M] [I.Boundaryless], Module.finrank ℝ E = n →
      ∀ (g : SmoothRiemannianMetric I M) (f : M → ℝ), ContMDiff I 𝓘(ℝ) ∞ f →
      ∀ (y : Fin (Module.finrank ℝ E) → M → ℝ), (∀ i, ContMDiff I 𝓘(ℝ) ∞ (y i)) →
      ∀ W : ℝ,
      let μ := riemannianVolumeMeasure I M g
      let ν := perelmanWeightedMeasure μ (Module.finrank ℝ E) 1 f
      IsProbabilityMeasure ν → (∀ q, -A ≤ f q) →
      (∀ i, (∫ q, y i q ^ 2 ∂ν) ≤ A) →
      (∫ q, normGradSqFun g f q ∂ν) ≤ A →
      (∫ q, (∑ i, Real.sqrt (normSq0S g q 2 (hessTensorAt g (y i) q))) +
        (∑ i, ∑ j, |g.inner q (gradientFun g (y i) q) (gradientFun g (y j) q) -
          (if i = j then 1 else 0)|) + |f q - (∑ i, y i q ^ 2) / 4 - W| ∂ν) ≤ δ →
      -ε ≤ W := by
  classical
  obtain ⟨C, hC, aP, haP, hPoincare⟩ :=
    exists_pos_entropyRigidityFiber_gradient_poincare_bounds.{u,v,w}
  obtain ⟨aM, haM, hMean⟩ := exists_pos_entropyRigidityFiber_average_gt_half.{u,v,w}
  let b := 1 - Real.exp (-ε)
  have hb : 0 < b := sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos hε))
  let η := b / 8
  have hη : 0 < η := div_pos hb (by norm_num)
  obtain ⟨Z₀, hZ₀, hGaussian⟩ := exists_pos_perelmanDensity_euclidean_ball_mass_ge n hη
  let Z := max Z₀ ((n : ℝ) * A)
  have hZ : 0 < Z := hZ₀.trans_le (le_max_left _ _)
  have hZA : (n : ℝ) * A ≤ Z := le_max_right _ _
  have hGauss := hGaussian Z (le_max_left _ _)
  obtain ⟨ρ, hρ, hρhalf, hdet⟩ := Matrix.exists_pos_det_sqrt_tolerance n hη
  let aJ := ρ ^ 2 / (2 * ((n : ℝ) + 1) ^ 2)
  have haJ : 0 < aJ := div_pos (sq_pos_of_pos hρ) (by positivity)
  let α := min (aM n) (min (aP n) aJ)
  have hα : 0 < α := lt_min (haM n) (lt_min (haP n) haJ)
  have hαM : α ∈ Ioc (0 : ℝ) (aM n) := ⟨hα, min_le_left _ _⟩
  have hαP : α ∈ Ioc (0 : ℝ) (aP n) :=
    ⟨hα, (min_le_right _ _).trans (min_le_left _ _)⟩
  have hαJ : α ∈ Ioc (0 : ℝ) aJ :=
    ⟨hα, (min_le_right _ _).trans (min_le_right _ _)⟩
  obtain ⟨δM, hδM, hMeanData⟩ := hMean n A Z α hZ hZA hαM
  let P := perelmanDensityPrefactor n 1
  let O := fun d : ℝ => DeGiorgi.CPoincVal n * (2 * Real.sqrt Z) *
    (2 * (C * (Real.exp (Z + 2) / P) * (Real.sqrt A * Real.sqrt d + 4 * d / α)))
  let F := fun d : ℝ => (1 + η) * Real.exp (Z + 2) * d + 4 * P * O d
  have hF : Continuous F := by dsimp [F, O]; fun_prop
  have hF0 : F 0 = 0 := by simp [F, O]
  have hev : ∀ᶠ d in 𝓝 (0 : ℝ), F d < b / 4 :=
    hF.continuousAt.eventually (gt_mem_nhds (by rw [hF0]; positivity))
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hev
  let δ := min δM (r / 2)
  have hδ : 0 < δ := lt_min hδM (by positivity)
  have hδle : δ ≤ δM := min_le_left _ _
  have hFδ : F δ < b / 4 := hball (by
    simp only [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hδ]
    have hh : δ ≤ r / 2 := min_le_right _ _
    linarith)
  refine ⟨δ, hδ, ?_⟩
  intro E H M _ _ _ _ I _ _ _ _ _ _ hdim g f hf y hy W μ ν hprob hflo hmom hA herr
  by_cases hW : W ≤ 0
  · subst n
    let n := Module.finrank ℝ E
    let : IsProbabilityMeasure ν := hprob
    let : IsFiniteMeasure μ := riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace g
    let Q := fun q => (∑ i, y i q ^ 2) / 4
    let D := fun q => |f q - Q q - W|
    let Hs := fun q => ∑ i, Real.sqrt (normSq0S g q 2 (hessTensorAt g (y i) q))
    let G : M → Matrix (Fin n) (Fin n) ℝ :=
      fun q i j => g.inner q (gradientFun g (y i) q) (gradientFun g (y j) q)
    let L := fun q => ∑ i, ∑ j, |G q i j - (if i = j then 1 else 0)|
    let J := fun q => Real.sqrt (G q).det
    have hQ : Continuous Q :=
      (continuous_finsetSum _ fun i _ => (hy i).continuous.pow 2).div_const 4
    have hG : Continuous G := continuous_pi fun i => continuous_pi fun j =>
      (contMDiff_g_inner_of_smooth_sections g
        ⟨gradientFun g (y i), gradientFun_smooth g (hy i)⟩
        ⟨gradientFun g (y j), gradientFun_smooth g (hy j)⟩).continuous
    have hHs : Continuous Hs := continuous_finsetSum _ fun i _ =>
      (normSq_hessTensorAt_contMDiff g (hy i)).continuous.sqrt
    have hL : Continuous L := continuous_finsetSum _ fun i _ =>
      continuous_finsetSum _ fun j _ =>
        (((continuous_apply j).comp ((continuous_apply i).comp hG)).sub continuous_const).abs
    have hD : Continuous D := ((hf.continuous.sub hQ).sub continuous_const).abs
    have intν {v : M → ℝ} (hv : Continuous v) : Integrable v ν :=
      hv.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hHs0 (q : M) : 0 ≤ Hs q := Finset.sum_nonneg fun i _ => Real.sqrt_nonneg _
    have hL0 (q : M) : 0 ≤ L q := Finset.sum_nonneg fun i _ =>
      Finset.sum_nonneg fun j _ => abs_nonneg _
    have hD0 (q : M) : 0 ≤ D q := abs_nonneg _
    have htotal := intν ((hHs.add hL).add hD)
    have hdef : (∫ q, D q ∂ν) ≤ δ :=
      (integral_mono (intν hD) htotal (fun q => by
        change D q ≤ Hs q + L q + D q
        linarith [hHs0 q, hL0 q])).trans herr
    have hgram : (∫ q, L q ∂ν) ≤ δ :=
      (integral_mono (intν hL) htotal (fun q => by
        change L q ≤ Hs q + L q + D q
        linarith [hHs0 q, hD0 q])).trans herr
    have hH : (∫ q, Hs q ∂ν) ≤ δ :=
      (integral_mono (intν hHs) htotal (fun q => by
        change Hs q ≤ Hs q + L q + D q
        linarith [hL0 q, hD0 q])).trans herr
    have hm := hMeanData E H M I rfl g f hf y hy W hW hprob hflo hmom hA
      (hdef.trans hδle) (hgram.trans hδle) (hH.trans hδle)
    have hp := hPoincare E H M I g f hf y hy Z α W A δ hZ hαP hW hA hdef hH
    let wt := entropyRigidityWeight g f y Z α
    let Y := fun q => WithLp.toLp 2 (fun i => y i q)
    let B := Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (2 * Real.sqrt Z)
    let U := fun z => ∑ᶠ q : Y ⁻¹' {z}, wt q
    let m := ⨍ z in B, U z ∂volume
    let γ := perelmanDensity n 1 (fun z : EuclideanSpace ℝ (Fin n) => ‖z‖ ^ 2 / 4)
    let c := fun q => min 1 (4 * wt q)
    have hspec := entropyRigidityWeight_spec g hf y hy Z hα
    have hreg := entropyRigidityWeight_regular g hf y hy Z ⟨hρ, hρhalf⟩ hαJ
    have hcmp := integral_perelmanDensity_le_coordinate_fiber_comparison g y hy wt
      hspec.1.continuous (HasCompactSupport.of_compactSpace _) (fun q => (hspec.2.1 q).1)
      (fun q hq => ((hreg q hq).1).trans hρhalf)
      (B := B) measurableSet_ball measure_ball_lt_top.ne hm.le
    have hc : Continuous c := continuous_const.min (continuous_const.mul hspec.1.continuous)
    have hc01 (q : M) : c q ∈ Icc (0 : ℝ) 1 :=
      ⟨le_min zero_le_one (mul_nonneg (by norm_num) (hspec.2.1 q).1), min_le_left _ _⟩
    have hcz (q : M) (hq : wt q = 0) : c q = 0 := by
      simp only [c, hq, mul_zero, min_eq_right zero_le_one]
    have hJbound (q : M) (hq : q ∈ tsupport wt) : J q ≤ 1 + η := by
      have hh := (hdet (G q) (hreg q hq).1).2
      linarith [le_abs_self (J q - 1)]
    have hvC (q : M) : c q * J q ∈ Icc (0 : ℝ) (1 + η) := by
      refine ⟨mul_nonneg (hc01 q).1 (Real.sqrt_nonneg _), ?_⟩
      by_cases hq : wt q = 0
      · rw [hcz q hq, zero_mul]
        linarith
      · exact (mul_le_of_le_one_left (Real.sqrt_nonneg _) (hc01 q).2).trans
          (hJbound q (subset_closure hq))
    have hfB (q : M) (hq : c q * J q ≠ 0) : f q ≤ Z + 2 := by
      have hwq : wt q ≠ 0 := fun hz => hq (by rw [hcz q hz, zero_mul])
      exact (hspec.2.2.2 (subset_closure hwq)).1
    have hsrc := setIntegral_mul_perelmanDensity_le_of_potential_defect μ n
      hf.continuous hQ (hc.mul hG.matrix_det.sqrt)
      (fun q => div_nonneg (Finset.sum_nonneg fun i _ => sq_nonneg _) (by norm_num))
      (by linarith : (0 : ℝ) ≤ 1 + η) hvC hfB hprob hdef (Y ⁻¹' B)
    have heq (q : M) : γ (Y q) = perelmanDensity n 1 Q q := by
      have hh : ‖Y q‖ ^ 2 = ∑ i, y i q ^ 2 := EuclideanSpace.real_norm_sq_eq (Y q)
      simp only [γ, perelmanDensity, hh, Q]
    change (∫ z in B, γ z ∂volume) ≤
      (∫ q in Y ⁻¹' B, c q * γ (Y q) * J q ∂μ) +
        (4 * P) * ∫ z in B, |U z - m| ∂volume at hcmp
    have hsourceEq : (∫ q in Y ⁻¹' B, c q * γ (Y q) * J q ∂μ) =
        ∫ q in Y ⁻¹' B, (c q * J q) * perelmanDensity n 1 Q q ∂μ := by
      apply integral_congr_ae
      exact Eventually.of_forall fun q => by
        change c q * γ (Y q) * J q = c q * J q * perelmanDensity n 1 Q q
        rw [heq]
        ring
    rw [hsourceEq] at hcmp
    have hP : 0 < P := prefactor_pos n zero_lt_one
    have hbound := hGauss.trans (hcmp.trans (add_le_add hsrc
      (mul_le_mul_of_nonneg_left hp.2.2 (by positivity : 0 ≤ 4 * P))))
    change 1 - η ≤ (1 + η) * (Real.exp W + Real.exp (Z + 2) * δ) + 4 * P * O δ at hbound
    have hexpW : Real.exp W ≤ 1 := Real.exp_le_one_iff.mpr hW
    have hηexp := mul_le_mul_of_nonneg_left hexpW hη.le
    have hexp : Real.exp (-ε) < Real.exp W := by
      dsimp only [F] at hFδ
      dsimp only [η, b] at hbound hηexp hFδ
      nlinarith
    exact (Real.exp_lt_exp.mp hexp).le
  · linarith

end RicciFlow.Bamler.Structure
