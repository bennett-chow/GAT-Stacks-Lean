/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Codex-assisted work on the two moment estimates in the regular measure normalization.
-/
import AnalyticLine
import PoleIntegral

noncomputable section
open Filter Set MeasureTheory
open scoped Topology ContDiff ENNReal
namespace MMPCheck

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
private theorem pole_on_compact {s : Set E} (hs : IsCompact s)
    {f : E → ℝ} (hf : Continuous f) {ε : ℝ} (hε : 0 < ε) (a : ℝ) :
    IntegrableOn (fun z => (f z ^ 2 + ε) ^ (-a)) s μ :=
  (((hf.pow 2).add continuous_const).rpow_const fun z =>
    Or.inl (add_pos_of_nonneg_of_pos (sq_nonneg (f z)) hε).ne').continuousOn.integrableOn_compact hs

/-- A finite nonzero directional jet gives a negative moment on a fixed
compact neighborhood, with a bound uniform in the regularization. -/
theorem finite_order_integral {f : E → ℝ} {x v : E} {n : ℕ} (hf : ContDiff ℝ ∞ f)
    (hn : jetDir n v f x ≠ 0) :
    ∃ (s : Set E) (a C : ℝ), s ∈ 𝓝 x ∧ IsCompact s ∧ 0 < a ∧
      ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
        ∫ z in s, (f z ^ 2 + ε) ^ (-a) ∂μ ≤ C := by
  induction n generalizing f with
  | zero =>
    change f x ≠ 0 at hn
    obtain ⟨b, hb, hx⟩ := exists_between (sq_pos_of_ne_zero hn)
    obtain ⟨r, hr, h⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
      (((hf.continuous.pow 2).continuousAt).eventually (lt_mem_nhds hx))
    let s := Metric.closedBall x r
    have hs : IsCompact s := isCompact_closedBall _ _
    refine ⟨s, 1, ∫ _ in s, b ^ (-(1 : ℝ)) ∂μ, Metric.closedBall_mem_nhds x hr,
      hs, one_pos, fun ε hε _ => ?_⟩
    apply setIntegral_mono_on (pole_on_compact μ hs hf.continuous hε 1)
      (integrableOn_const hs.measure_lt_top.ne) hs.measurableSet
    intro z hz
    have hl : b < f z ^ 2 := h hz
    exact Real.rpow_le_rpow_of_nonpos hb (hl.le.trans (le_add_of_nonneg_right hε.le))
      (neg_nonpos.mpr zero_le_one)
  | succ n ih =>
    let Y := fun z => fderiv ℝ f z v
    have hy : ContDiff ℝ ∞ Y :=
      (hf.fderiv_right (by simp)).clm_apply contDiff_const
    obtain ⟨s, a, C, hxs, hs, ha, bound⟩ := ih hy hn
    obtain ⟨r, hr, hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hxs
    let η : ContDiffBump x := ⟨r, 2 * r, hr, by linarith⟩
    obtain ⟨K, hK⟩ := pole_integral μ v hf η.contDiff η.hasCompactSupport η.nonneg'
    let t := Metric.closedBall x r
    have ht : IsCompact t := isCompact_closedBall _ _
    let b := a / (1 + a) / 4
    refine ⟨t, b, μ.real t + C + 2 * K, Metric.closedBall_mem_nhds x hr,
      ht, by unfold b; positivity, fun ε hε h1 => ?_⟩
    let D := fun z => η z * Y z ^ 2 * deriv (polePrimitive ε) (f z)
    let J := fun z => (Y z ^ 2 + ε) ^ (-a)
    have iJ : IntegrableOn J s μ := pole_on_compact μ hs hy.continuous hε a
    have sm : ∫ z in t, J z ∂μ ≤ C :=
      (setIntegral_mono_set iJ (ae_of_all _ fun z =>
        Real.rpow_nonneg (add_nonneg (sq_nonneg _) hε.le) _)
        (ae_of_all _ fun _ hz => hsub hz)).trans (bound ε hε h1)
    obtain ⟨iD, hD⟩ := hK ε hε
    have i₁ : IntegrableOn (fun _ => (1 : ℝ)) t μ := integrableOn_const ht.measure_lt_top.ne
    have i₂ : IntegrableOn J t μ := iJ.mono_set hsub
    have i₃ : IntegrableOn (fun z => 2 * D z) t μ := (iD.const_mul 2).integrableOn
    calc
      _ ≤ ∫ z in t, 1 + J z + 2 * D z ∂μ := by
        apply setIntegral_mono_on (pole_on_compact μ ht hf.continuous hε b)
          ((i₁.add i₂).add i₃) ht.measurableSet
        intro z hz
        dsimp only [D, Pi.add_apply]
        rw [η.one_of_mem_closedBall hz, one_mul, ← mul_assoc]
        exact pole_step ha hε h1 (f z) (Y z)
      _ ≤ _ := by
        have i₁₂ : IntegrableOn (fun z => 1 + J z) t μ := i₁.add i₂
        rw [integral_add i₁₂ i₃, integral_add i₁ i₂, setIntegral_const,
          smul_eq_mul, mul_one, integral_const_mul]
        exact add_le_add (add_le_add le_rfl sm) (mul_le_mul_of_nonneg_left (hD t) (by norm_num))

end MMPCheck
end
