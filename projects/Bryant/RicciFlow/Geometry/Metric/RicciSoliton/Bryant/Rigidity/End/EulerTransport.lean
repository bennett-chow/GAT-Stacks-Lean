/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.End.DilationTesting

/-! # Testing a radial equation in divergence form

An Euler derivative with exponentially integrable forcing and flux can be integrated
from infinity as a distributional error of order one. Integration by parts keeps
all derivatives off the flux.
-/

noncomputable section
open Filter Function Metric MeasureTheory Set
open scoped BigOperators ContDiff Topology

namespace BryantBlueprint

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]

/-- The test derivative falls on the bump, with one inverse dilation factor. -/
private theorem test_dilated_directional {L ψ : E → ℝ} {x v : E} {t : ℝ} (ht : t ≠ 0)
    (hψ : ContDiff ℝ ∞ ψ) (hs : support ψ ⊆ closedBall x 1)
    (hL : ∀ y ∈ closedBall x 1, ContDiffAt ℝ ∞ L (t • y)) :
    ∫ y, ψ y * fderiv ℝ L (t • y) v ∂μ =
      -t⁻¹ * ∫ y, fderiv ℝ ψ y v * L (t • y) ∂μ := by
  let B := closedBall x 1
  let D : E →L[ℝ] E := t • ContinuousLinearMap.id ℝ E
  let F (y : E) := L (D y)
  have hF {y} (hy : y ∈ B) : ContDiffAt ℝ ∞ F y := (hL y hy).comp y D.contDiff.contDiffAt
  have hFD {y} (hy : y ∈ B) : fderiv ℝ F y v = t * fderiv ℝ L (t • y) v := by
    have h := ((hL y hy).differentiableAt (by simp)).hasFDerivAt.comp y D.hasFDerivAt
    change fderiv ℝ (L ∘ (fun a : E => t • a)) y v = _
    rw [h.fderiv]
    simp [D]
  have hFC : ContinuousOn F B := fun _ hy => (hF hy).continuousAt.continuousWithinAt
  have hFdC : ContinuousOn (fun y => fderiv ℝ F y v) B := fun _ hy =>
    (((hF hy).fderiv_right (m := ∞) le_rfl).clm_apply contDiffAt_const).continuousAt
      |>.continuousWithinAt
  have hc : tsupport ψ ⊆ B := closure_minimal hs isClosed_closedBall
  have hsd : support (fun y => fderiv ℝ ψ y v) ⊆ B :=
    (subset_tsupport _).trans ((tsupport_fderiv_apply_subset ℝ v).trans hc)
  have hdψ := (hψ.fderiv_right (m := ∞) le_rfl).clm_apply (contDiff_const (c := v))
  have hI := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (μ := μ) (f := ψ) (g := F) (v := v)
    (integrable_mul_of_continuousOn_ball hdψ.continuous.continuousOn hFC hsd)
    (integrable_mul_of_continuousOn_ball hψ.continuous.continuousOn hFdC hs)
    (integrable_mul_of_continuousOn_ball hψ.continuous.continuousOn hFC hs)
    (fun _ _ => hψ.differentiable (by simp) _)
    (fun _ hy => (hF (hc hy)).differentiableAt (by simp))
  have he (y : E) : ψ y * fderiv ℝ L (t • y) v = t⁻¹ * (ψ y * fderiv ℝ F y v) := by
    by_cases hy : y ∈ B
    · rw [hFD hy]
      field_simp
    · rw [notMem_support.mp (fun h => hy (hs h))]
      ring
  simp_rw [he]
  rw [integral_const_mul, hI]
  change t⁻¹ * (-(∫ y, fderiv ℝ ψ y v * L (t • y) ∂μ)) = -t⁻¹ * _
  ring

/-- Integral form of the radial equation for one dilated test. -/
theorem test_euler_divergence {n : ℕ} {u H ψ : E → ℝ} {L : Fin n → E → ℝ}
    (v : Fin n → E) {x : E} {t : ℝ} (ht : t ≠ 0)
    (hψ : ContDiff ℝ ∞ ψ) (hs : support ψ ⊆ closedBall x 1)
    (hH : ∀ y ∈ closedBall x 1, ContinuousAt H (t • y))
    (hL : ∀ i y, y ∈ closedBall x 1 → ContDiffAt ℝ ∞ (L i) (t • y))
    (he : ∀ y ∈ closedBall x 1, fderiv ℝ u (t • y) (t • y) =
      H (t • y) + ∑ i, fderiv ℝ (L i) (t • y) (v i)) :
    ∫ y, ψ y * fderiv ℝ u (t • y) y ∂μ =
      t⁻¹ * (∫ y, ψ y * H (t • y) ∂μ) -
        t⁻¹ ^ 2 * ∑ i, ∫ y, fderiv ℝ ψ y (v i) * L i (t • y) ∂μ := by
  let B := closedBall x 1
  let F (y : E) := ψ y * H (t • y)
  let G (i : Fin n) (y : E) := ψ y * fderiv ℝ (L i) (t • y) (v i)
  have hF : Integrable F μ := integrable_mul_of_continuousOn_ball hψ.continuous.continuousOn
    (fun y hy => ((hH y hy).comp (continuous_const_smul t).continuousAt).continuousWithinAt) hs
  have hG (i : Fin n) : Integrable (G i) μ := by
    apply integrable_mul_of_continuousOn_ball hψ.continuous.continuousOn _ hs
    intro y hy
    have h := ((hL i y hy).fderiv_right (m := ∞) le_rfl).clm_apply (contDiffAt_const (c := v i))
    exact (h.continuousAt.comp (continuous_const_smul t).continuousAt).continuousWithinAt
  have hr (y : E) : ψ y * fderiv ℝ u (t • y) y = t⁻¹ * (F y + ∑ i, G i y) := by
    dsimp only [F, G]
    rw [← Finset.mul_sum, ← mul_add]
    by_cases hy : y ∈ B
    · rw [← he y hy, map_smul, smul_eq_mul]
      field_simp
    · rw [notMem_support.mp (fun h => hy (hs h))]
      ring
  simp_rw [hr]
  rw [integral_const_mul, integral_add hF (integrable_finsetSum _ (fun i _ => hG i)),
    integral_finsetSum _ (fun i _ => hG i)]
  have hs' (i : Fin n) : ∫ y, G i y ∂μ =
      -t⁻¹ * ∫ y, fderiv ℝ ψ y (v i) * L i (t • y) ∂μ :=
    test_dilated_directional ht hψ hs (hL i)
  simp_rw [hs']
  rw [← Finset.mul_sum]
  change t⁻¹ * ((∫ y, ψ y * H (t • y) ∂μ) + -t⁻¹ * _) = _
  ring

/-- An error tending uniformly to zero at spatial infinity has dilated test
pairings tending to zero for every shell separated from the origin. -/
theorem tendsto_integral_dilated_test_zero {u ψ : E → ℝ} {x : E} (hx : 2 ≤ ‖x‖)
    (hψ : Continuous ψ) (hs : support ψ ⊆ closedBall x 1)
    (hlim : Tendsto u (comap (norm : E → ℝ) atTop) (𝓝 0)) :
    Tendsto (fun t : ℝ => ∫ y, ψ y * u (t • y) ∂μ) atTop (𝓝 0) := by
  have hc : HasCompactSupport ψ := HasCompactSupport.intro (isCompact_closedBall x 1)
    (fun y hy => notMem_support.mp (fun h => hy (hs h)))
  have hI : Integrable (fun y => |ψ y|) μ := (hψ.integrable_of_hasCompactSupport hc).abs
  let M := ∫ y, |ψ y| ∂μ
  have hM : 0 ≤ M := integral_nonneg fun y => abs_nonneg _
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  let δ := ε / (M + 1)
  have hδ : 0 < δ := div_pos hε (by linarith)
  obtain ⟨S, hS⟩ := eventually_atTop.mp (eventually_comap.mp (Metric.tendsto_nhds.mp hlim δ hδ))
  filter_upwards [eventually_ge_atTop (max 1 S)] with t ht
  have ht₀ : 0 < t := zero_lt_one.trans_le ((le_max_left _ _).trans ht)
  have h := norm_integral_le_of_norm_le (f := fun y => ψ y * u (t • y)) (hI.const_mul δ)
    (Eventually.of_forall fun y => by
      rw [Real.norm_eq_abs, abs_mul, mul_comm δ]
      by_cases hy : y ∈ closedBall x 1
      · have hd := mem_closedBall.mp hy
        rw [dist_comm, dist_eq_norm] at hd
        have hy₁ : 1 ≤ ‖y‖ := by linarith only [norm_sub_norm_le x y, hd, hx]
        have hty : t ≤ ‖t • y‖ := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht₀]
          exact le_mul_of_one_le_right ht₀.le hy₁
        have h' := hS ‖t • y‖ (((le_max_right _ _).trans ht).trans hty) (t • y) rfl
        apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
        simpa only [Real.dist_eq, sub_zero] using h'.le
      · rw [notMem_support.mp (fun h => hy (hs h)), abs_zero, zero_mul, zero_mul])
  rw [integral_const_mul] at h
  rw [dist_zero_right]
  refine h.trans_lt ?_
  change ε / (M + 1) * M < ε
  rw [div_mul_eq_mul_div]
  apply (div_lt_iff₀ (show 0 < M + 1 by linarith)).mpr
  nlinarith only [hε]

/-- Weighted forcing and flux in the radial divergence equation yield exponential
control against every unit-shell test with at most one differentiated slot. The
estimate uses no pointwise derivative or elliptic estimate for the flux. -/
theorem shellDistributionDecay_of_euler_divergence {n : ℕ} {u H : E → ℝ}
    {L : Fin n → E → ℝ} (v : Fin n → E) {b S : ℝ} (hb : 0 < b)
    (hH : Integrable (fun y => Real.exp (b * ‖y‖) * |H y|) μ)
    (hL : ∀ i, Integrable (fun y => Real.exp (b * ‖y‖) * |L i y|) μ)
    (hu : ∀ y, S < ‖y‖ → ContDiffAt ℝ ∞ u y)
    (hHc : ∀ y, S < ‖y‖ → ContinuousAt H y)
    (hLc : ∀ i y, S < ‖y‖ → ContDiffAt ℝ ∞ (L i) y)
    (he : ∀ y, S < ‖y‖ → fderiv ℝ u y y = H y + ∑ i, fderiv ℝ (L i) y (v i))
    (hlim : Tendsto u (comap (norm : E → ℝ) atTop) (𝓝 0)) :
    ShellDistributionDecay μ norm u 1 := by
  let mass (a : E → ℝ) := ∫ y, Real.exp (b * ‖y‖) * |a y| ∂μ
  have hm (a : E → ℝ) : 0 ≤ mass a :=
    integral_nonneg fun _ => mul_nonneg (Real.exp_pos _).le (abs_nonneg _)
  let M := mass H + ∑ i, ‖v i‖ * mass (L i)
  have hM : 0 ≤ M := add_nonneg (hm H)
    (Finset.sum_nonneg fun i _ => mul_nonneg (norm_nonneg _) (hm _))
  refine ⟨(M + 1) / b * Real.exp b, by positivity, b, hb, 2 * max S 0 + 4, ?_⟩
  intro x hx ψ hψ hs K hJ
  have hx' : 2 ≤ ‖x‖ := by linarith only [hx, le_max_right S 0]
  have hK := (norm_nonneg _).trans (hJ 0 (by decide) x)
  have hψ₀ (y : E) : |ψ y| ≤ K := by simpa using hJ 0 (by decide) y
  have hψ₁ (i : Fin n) (y : E) : |fderiv ℝ ψ y (v i)| ≤ K * ‖v i‖ := by
    have hD : ‖fderiv ℝ ψ y‖ ≤ K := by simpa using hJ 1 le_rfl y
    exact ((fderiv ℝ ψ y).le_opNorm (v i)).trans (mul_le_mul_of_nonneg_right hD (norm_nonneg _))
  have hsup (i : Fin n) : support (fun y => fderiv ℝ ψ y (v i)) ⊆ closedBall x 1 :=
    (subset_tsupport _).trans ((tsupport_fderiv_apply_subset ℝ (v i)).trans
      (closure_minimal hs isClosed_closedBall))
  have hfar {q : ℝ} (hq : 1 / 2 ≤ q) {y : E} (hy : y ∈ closedBall x 1) : S < ‖q • y‖ := by
    have hd := mem_closedBall.mp hy
    rw [dist_comm, dist_eq_norm] at hd
    have hyle : ‖x‖ - 1 ≤ ‖y‖ := by linarith only [norm_sub_norm_le x y, hd]
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith : 0 ≤ q)]
    nlinarith only [mul_le_mul_of_nonneg_right hq (norm_nonneg y), hyle, hx, le_max_left S 0]
  let J (t : ℝ) := ∫ y, ψ y * u (t • y) ∂μ
  let J' (t : ℝ) := ∫ y, ψ y * fderiv ℝ u (t • y) y ∂μ
  let a := b * (‖x‖ - 1)
  have hba : b ≤ a := le_mul_of_one_le_right hb.le (by linarith only [hx'])
  have ha := hb.trans_le hba
  have hd (t : ℝ) (ht : 1 ≤ t) : HasDerivAt J (J' t) t := by
    apply hasDerivAt_integral_dilated_test hψ.continuous hs
    intro q hq y hy
    exact hu _ (hfar (by linarith only [hq.1, ht]) hy)
  have hbound (t : ℝ) (ht : 1 ≤ t) : ‖J' t‖ ≤ K * M * Real.exp (-a * t) := by
    let d := Real.exp (-b * t * (‖x‖ - 1))
    have hd₀ : 0 ≤ d := (Real.exp_pos _).le
    have ht₀ := zero_lt_one.trans_le ht
    have ht' : t⁻¹ ≤ 1 := inv_le_one_of_one_le₀ ht
    have ht'' : t⁻¹ ^ 2 ≤ 1 := pow_le_one₀ (inv_nonneg.mpr ht₀.le) ht'
    let I₀ := ∫ y, ψ y * H (t • y) ∂μ
    let I₁ (i : Fin n) := ∫ y, fderiv ℝ ψ y (v i) * L i (t • y) ∂μ
    have h₀ : |I₀| ≤ K * mass H * d := abs_integral_dilated_test_le hb hH hs hψ₀ ht
    have h₁ (i : Fin n) : |I₁ i| ≤ K * ‖v i‖ * mass (L i) * d :=
      abs_integral_dilated_test_le hb (hL i) (hsup i) (hψ₁ i) ht
    have hsum : |∑ i, I₁ i| ≤ ∑ i, K * ‖v i‖ * mass (L i) * d :=
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => h₁ i)
    have hh : J' t = t⁻¹ * I₀ - t⁻¹ ^ 2 * ∑ i, I₁ i :=
      test_euler_divergence v ht₀.ne' hψ hs (fun y hy => hHc _ (hfar (by linarith) hy))
        (fun i y hy => hLc i _ (hfar (by linarith) hy)) (fun y hy => he _ (hfar (by linarith) hy))
    have hcoeff (i : Fin n) : K * ‖v i‖ * mass (L i) * d = (K * d) * (‖v i‖ * mass (L i)) := by
      ring
    have hexp : d = Real.exp (-a * t) := by unfold d a; congr 1; ring
    rw [hh, Real.norm_eq_abs]
    have htri := norm_sub_le (t⁻¹ * I₀) (t⁻¹ ^ 2 * ∑ i, I₁ i)
    simp only [Real.norm_eq_abs] at htri
    refine htri.trans ?_
    rw [abs_mul, abs_mul, abs_of_pos (inv_pos.mpr ht₀), abs_of_nonneg (sq_nonneg t⁻¹)]
    calc
      _ ≤ |I₀| + |∑ i, I₁ i| := add_le_add (mul_le_of_le_one_left (abs_nonneg _) ht')
        (mul_le_of_le_one_left (abs_nonneg _) ht'')
      _ ≤ K * mass H * d + ∑ i, K * ‖v i‖ * mass (L i) * d := add_le_add h₀ hsum
      _ = _ := by simp_rw [hcoeff]; rw [← Finset.mul_sum, hexp]; dsimp only [M]; ring
  have hr := norm_sub_limit_le_exp_of_deriv_bound (mul_nonneg hK hM) ha
    (tendsto_integral_dilated_test_zero hx' hψ.continuous hs hlim) hd hbound
  change ‖J 1 - 0‖ ≤ K * M / a * Real.exp (-a * 1) at hr
  have heJ : J 1 = ∫ y, ψ y * u y ∂μ := by simp [J]
  rw [sub_zero, heJ, Real.norm_eq_abs, mul_one] at hr
  have heA : Real.exp (-a) = Real.exp b * Real.exp (-b * ‖x‖) := by
    rw [← Real.exp_add]; congr 1; dsimp only [a]; ring
  rw [heA] at hr
  refine hr.trans ?_
  have hcoef : K * M / a ≤ K * (M + 1) / b :=
    (div_le_div_of_nonneg_left (mul_nonneg hK hM) hb hba).trans
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) hK) hb.le)
  calc
    _ ≤ (K * (M + 1) / b) * (Real.exp b * Real.exp (-b * ‖x‖)) :=
      mul_le_mul_of_nonneg_right hcoef (by positivity)
    _ = _ := by ring

end BryantBlueprint
