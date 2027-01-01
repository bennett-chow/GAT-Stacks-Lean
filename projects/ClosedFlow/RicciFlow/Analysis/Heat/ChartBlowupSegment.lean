/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Analysis.Heat.BlowUpChartDistance

/-! # Sharp chart upper bounds for Riemannian distances

Geometric input of the blow-up chart in Bamler III, arXiv:2009.03243v2, proof of
`Thm_NN_in_limit` (c). For a Riemannian metric `g`, the extended chart `e = extChartAt I p`, a
linear map `L` and `κ > 0` with `κ² G_y(w, w) ≤ ‖L w‖²` for the chart Gram form `G_y` of `g` at
the points `y = e⁻¹(z)` of the chart segment from `e(p)` to `e(a)`, the pushed segment is a path
of `g`-length at most `κ⁻¹ ‖L (e a - e p)‖`, so `d_g(p, a) ≤ κ⁻¹ ‖L (e a - e p)‖`
(`riemannianEDistOf_le_of_chart_segment`). This is Mathlib's proof of
`Manifold.eventually_riemannianEDist_le_edist_extChartAt` with a sharp constant.

`eventually_toBilin_le_sq_mul` is the upper companion of `eventually_sq_mul_le_toBilin`: nearby
Gram forms are at most `κ⁻² ‖L ·‖²` for `0 < κ < 1`.

As in `BlowUpChartDistance`, the file installs no global norm on tangent spaces.
-/

open Set Filter MeasureTheory Topology Manifold Bundle
open DifferentialGeometry DifferentialGeometry.Tensor.Coordinates
open scoped Manifold ContDiff ENNReal RealInnerProductSpace NNReal

noncomputable section

namespace RicciFlow.Analysis.Heat.BlowUp

section Comparison

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- **Nearby Gram forms are dominated by `κ⁻² |L ·|²`.** Let `G x` be matrices converging
entrywise to `G₀` along a filter, and `L` a continuous linear equivalence with `|L w|²` equal to
the form of `G₀` in a basis `b`. Then for every `0 < κ < 1`, eventually
`κ² G x (w, w) ≤ |L w|²` for all `w`. -/
theorem eventually_sq_mul_toBilin_le {d : ℕ} (b : Module.Basis (Fin d) ℝ E) {X : Type*}
    {l : Filter X} {G : X → Matrix (Fin d) (Fin d) ℝ} {G₀ : Matrix (Fin d) (Fin d) ℝ}
    (hG : ∀ i j, Tendsto (fun x => G x i j) l (𝓝 (G₀ i j))) (L : E ≃L[ℝ] F)
    (hL : ∀ w, ‖L w‖ ^ 2 = Matrix.toBilin b G₀ w w) {κ : ℝ} (hκ0 : 0 < κ) (hκ : κ < 1) :
    ∀ᶠ x in l, ∀ w, κ ^ 2 * Matrix.toBilin b (G x) w w ≤ ‖L w‖ ^ 2 := by
  set C₁ : ℝ := ∑ i, ‖LinearMap.toContinuousLinearMap (b.coord i)‖
  set CL : ℝ := ‖(L.symm : F →L[ℝ] E)‖
  have hC₁ : 0 ≤ C₁ := Finset.sum_nonneg fun i _ => norm_nonneg _
  have hCL : 0 ≤ CL := norm_nonneg _
  set K : ℝ := (C₁ * CL) ^ 2 + 1
  have hK : 0 < K := by positivity
  -- `κ² (1 + ε') ≤ 1` with `ε' = (1 - κ²) / κ²`
  set ε : ℝ := (1 - κ ^ 2) / (κ ^ 2 * K)
  have hκ2 : 0 < κ ^ 2 := by positivity
  have hε : 0 < ε := div_pos (by nlinarith) (by positivity)
  have hev : ∀ᶠ x in l, ∀ i j, |G x i j - G₀ i j| < ε := by
    rw [Filter.eventually_all]
    intro i
    rw [Filter.eventually_all]
    intro j
    have := (hG i j).eventually (Metric.ball_mem_nhds _ hε)
    filter_upwards [this] with x hx
    simpa [Real.dist_eq] using hx
  filter_upwards [hev] with x hx w
  set c : Fin d → ℝ := fun i => b.repr w i
  have hci (i : Fin d) : |c i| ≤ ‖LinearMap.toContinuousLinearMap (b.coord i)‖ * ‖w‖ := by
    have := (LinearMap.toContinuousLinearMap (b.coord i)).le_opNorm w
    simpa [c, Real.norm_eq_abs] using this
  have hsum : ∑ i, |c i| ≤ C₁ * ‖w‖ := by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun i _ => hci i
  have hw : ‖w‖ ≤ CL * ‖L w‖ := by
    have := (L.symm : F →L[ℝ] E).le_opNorm (L w)
    simpa using this
  have hdiff : |Matrix.toBilin b (G x) w w - Matrix.toBilin b G₀ w w| ≤ ε * (∑ i, |c i|) ^ 2 := by
    rw [Matrix.toBilin_apply, Matrix.toBilin_apply, ← Finset.sum_sub_distrib]
    calc |∑ i, (∑ j, c i * G x i j * c j - ∑ j, c i * G₀ i j * c j)|
        ≤ ∑ i, |∑ j, c i * G x i j * c j - ∑ j, c i * G₀ i j * c j| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i, ∑ j, ε * (|c i| * |c j|) := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [← Finset.sum_sub_distrib]
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
          rw [show c i * G x i j * c j - c i * G₀ i j * c j = (G x i j - G₀ i j) * (c i * c j)
            by ring, abs_mul, abs_mul]
          exact mul_le_mul_of_nonneg_right (hx i j).le (by positivity)
      _ = ε * (∑ i, |c i|) ^ 2 := by
          rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]
  have hsq : (∑ i, |c i|) ^ 2 ≤ (C₁ * CL) ^ 2 * ‖L w‖ ^ 2 := by
    have h0 : 0 ≤ ∑ i, |c i| := Finset.sum_nonneg fun i _ => abs_nonneg _
    have : ∑ i, |c i| ≤ C₁ * CL * ‖L w‖ := by
      calc ∑ i, |c i| ≤ C₁ * ‖w‖ := hsum
        _ ≤ C₁ * (CL * ‖L w‖) := mul_le_mul_of_nonneg_left hw hC₁
        _ = C₁ * CL * ‖L w‖ := by ring
    calc (∑ i, |c i|) ^ 2 ≤ (C₁ * CL * ‖L w‖) ^ 2 := pow_le_pow_left₀ h0 this 2
      _ = (C₁ * CL) ^ 2 * ‖L w‖ ^ 2 := by ring
  have hεK : κ ^ 2 * (ε * ((C₁ * CL) ^ 2 * ‖L w‖ ^ 2)) ≤ (1 - κ ^ 2) * ‖L w‖ ^ 2 := by
    have h1 : κ ^ 2 * (ε * (C₁ * CL) ^ 2) ≤ 1 - κ ^ 2 := by
      have : κ ^ 2 * ε * K = 1 - κ ^ 2 := by
        simp only [ε]; field_simp
      nlinarith [sq_nonneg (C₁ * CL)]
    nlinarith [sq_nonneg ‖L w‖]
  have := abs_le.1 hdiff
  rw [← hL] at this
  have h2 : κ ^ 2 * Matrix.toBilin b (G x) w w ≤
      κ ^ 2 * ‖L w‖ ^ 2 + κ ^ 2 * (ε * ((C₁ * CL) ^ 2 * ‖L w‖ ^ 2)) := by
    have := mul_le_mul_of_nonneg_left hsq hε.le
    nlinarith
  nlinarith

end Comparison

section Segment

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

set_option backward.isDefEq.respectTransparency false in
/-- **The chart segment bounds the distance.** If the chart segment from `e(p)` to `e(a)` lies
in the chart target and `κ² G_y(w, w) ≤ ‖L w‖²` at its points, then
`d_g(p, a) ≤ κ⁻¹ ‖L (e a - e p)‖`. -/
theorem riemannianEDistOf_le_of_chart_segment (g : SmoothRiemannianMetric I M) (p : M)
    (L : E →L[ℝ] F) {κ : ℝ} (hκ : 0 < κ) {a : M} (ha : a ∈ (extChartAt I p).source)
    (hseg : segment ℝ (extChartAt I p p) (extChartAt I p a) ⊆ (extChartAt I p).target)
    (hG : ∀ z ∈ segment ℝ (extChartAt I p p) (extChartAt I p a), ∀ w : E,
      κ ^ 2 * chartGramForm g p ((extChartAt I p).symm z) w w ≤ ‖L w‖ ^ 2) :
    riemannianEDistOf g p a ≤ ENNReal.ofReal (κ⁻¹ * ‖L (extChartAt I p a - extChartAt I p p)‖) := by
  let : RiemannianBundle (fun x : M => TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  set e := extChartAt I p with he
  have hnorm (y : M) (v : TangentSpace I y) : ‖v‖ = Real.sqrt (g.inner y v v) := by
    rw [norm_eq_sqrt_real_inner]
    rfl
  let η := ContinuousAffineMap.lineMap (R := ℝ) (e p) (e a)
  set γ := e.symm ∘ η
  have hη : Icc (0 : ℝ) 1 ⊆ ⇑η ⁻¹' segment ℝ (e p) (e a) := by
    simp only [← image_subset_iff, ContinuousAffineMap.coe_lineMap_eq,
      ← segment_eq_image_lineMap, η]
    exact subset_rfl
  have hηt : Icc (0 : ℝ) 1 ⊆ ⇑η ⁻¹' e.target := hη.trans (preimage_mono hseg)
  have η_smooth : CMDiff[Icc 0 1] 1 η := by
    apply ContMDiff.contMDiffOn
    rw [contMDiff_iff_contDiff]
    exact ContinuousAffineMap.contDiff _
  have h1 : riemannianEDistOf g p a ≤ pathELength I γ 0 1 := by
    change Manifold.riemannianEDist I p a ≤ _
    apply riemannianEDist_le_pathELength _ _ _ zero_le_one
    · exact (contMDiffOn_extChartAt_symm p).comp η_smooth hηt
    · simp [γ, η, ContinuousAffineMap.coe_lineMap_eq, e]
    · change e.symm (η 1) = a
      rw [show η 1 = e a by simp [η, ContinuousAffineMap.coe_lineMap_eq]]
      exact e.left_inv ha
  refine h1.trans ?_
  rw [pathELength_eq_lintegral_mfderivWithin_Icc]
  have hconst : ∀ t ∈ Icc (0 : ℝ) 1, ‖mfderiv[Icc 0 1] γ t 1‖ₑ ≤
      ENNReal.ofReal (κ⁻¹ * ‖L (e a - e p)‖) := by
    intro t ht
    have hcomp : mfderiv[Icc 0 1] γ t =
        (mfderiv[range I] e.symm (η t)) ∘L (mfderiv[Icc 0 1] η t) := by
      apply mfderivWithin_comp
      · exact mdifferentiableWithinAt_extChartAt_symm (hηt ht)
      · exact η_smooth.mdifferentiableOn one_ne_zero t ht
      · exact hηt.trans (preimage_mono (extChartAt_target_subset_range p))
      · rw [uniqueMDiffWithinAt_iff_uniqueDiffWithinAt]
        exact uniqueDiffOn_Icc zero_lt_one t ht
    have hη1 : mfderiv[Icc 0 1] η t 1 = e a - e p := by
      simp only [mfderivWithin_eq_fderivWithin]
      rw [fderivWithin_eq_fderiv (uniqueDiffOn_Icc zero_lt_one _ ht)
        (ContinuousAffineMap.differentiableAt _)]
      exact (show e a - e p = fderiv ℝ (ContinuousAffineMap.lineMap (R := ℝ) (e p) (e a)) t 1 by
        simp).symm
    have happ : mfderiv[Icc 0 1] γ t 1 = mfderiv[range I] e.symm (η t) (e a - e p) := by
      rw [hcomp]
      exact congrArg (mfderiv[range I] e.symm (η t)) hη1
    rw [happ]
    set z := η t
    set w : E := e a - e p
    set v : TangentSpace I (e.symm z) := mfderiv[range I] e.symm z w
    have hzt : z ∈ e.target := hηt ht
    have hys : e.symm z ∈ (chartAt H p).source := by
      have := e.map_target hzt
      rwa [he, extChartAt_source] at this
    have hDv : mfderiv I 𝓘(ℝ, E) e (e.symm z) v = w := by
      have := congrArg (fun T => T w) (mfderiv_extChartAt_comp_mfderivWithin_extChartAt_symm
        (I := I) (x := p) hzt)
      exact this
    have hin : g.inner (e.symm z) v v = chartGramForm g p (e.symm z) w w := by
      rw [inner_eq_chartGramForm g p hys v, hDv]
    have hb := hG z (hη ht) w
    rw [← hin] at hb
    have hv : ‖v‖ ≤ κ⁻¹ * ‖L w‖ := by
      rw [hnorm]
      refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
      rw [mul_pow, inv_pow]
      rw [le_inv_mul_iff₀ (by positivity)]
      exact hb
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal hv
  calc ∫⁻ t in Icc (0 : ℝ) 1, ‖mfderiv[Icc 0 1] γ t 1‖ₑ
      ≤ ∫⁻ _t in Icc (0 : ℝ) 1, ENNReal.ofReal (κ⁻¹ * ‖L (e a - e p)‖) :=
        setLIntegral_mono' measurableSet_Icc hconst
    _ = ENNReal.ofReal (κ⁻¹ * ‖L (e a - e p)‖) := by
        rw [setLIntegral_const, Real.volume_Icc, sub_zero, ENNReal.ofReal_one, mul_one]

end Segment

end RicciFlow.Analysis.Heat.BlowUp
