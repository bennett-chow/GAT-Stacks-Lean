/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import DifferentialGeometry.Analysis.Integration.Measure.EuclideanCoordinates
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator

/-!
# Smooth cutoffs around two normal coordinates

Literal product bumps give support exclusion, derivative localization, uniform
scale bounds and convergence off the plane. All estimates are derived.
-/

noncomputable section

open Set Filter Metric
open scoped Topology ContDiff

namespace DifferentialGeometry.Analysis

private def normalCutoffBump : ContDiffBump (0 : ℝ) :=
  ⟨1, 2, by norm_num, by norm_num⟩

private theorem normalCutoffBump_abs_le_one (t : ℝ) :
    |normalCutoffBump t| ≤ 1 := by
  rw [abs_of_nonneg normalCutoffBump.nonneg]
  exact normalCutoffBump.le_one

private theorem normalCutoffBump_one {t : ℝ} (ht : |t| ≤ 1) :
    normalCutoffBump t = 1 := by
  apply normalCutoffBump.one_of_mem_closedBall
  simpa only [mem_closedBall, Real.dist_eq, sub_zero, normalCutoffBump] using ht

private theorem normalCutoffBump_zero {t : ℝ} (ht : 2 ≤ |t|) :
    normalCutoffBump t = 0 := by
  apply normalCutoffBump.zero_of_le_dist
  simpa only [Real.dist_eq, sub_zero, normalCutoffBump] using ht

private theorem normalCutoffBump_deriv_zero {t : ℝ} (ht : 2 < |t|) :
    deriv (normalCutoffBump : ℝ → ℝ) t = 0 := by
  apply deriv_of_notMem_tsupport
  rw [normalCutoffBump.tsupport_eq]
  simpa only [mem_closedBall, Real.dist_eq, sub_zero, not_le, normalCutoffBump] using ht

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The actual square tube around two affine normal coordinates. -/
def twoNormalTube (ℓ₁ ℓ₂ : E →L[ℝ] ℝ) (a b ε : ℝ) : Set E :=
  {x | |ℓ₁ x - a| ≤ 2 * ε ∧ |ℓ₂ x - b| ≤ 2 * ε}

/-- A genuine smooth cutoff vanishing near the intersection of two affine
normal hyperplanes. It is one outside their shrinking square tube. -/
def twoNormalCutoff (ℓ₁ ℓ₂ : E →L[ℝ] ℝ) (a b ε : ℝ) (x : E) : ℝ :=
  1 - normalCutoffBump (ε⁻¹ * (ℓ₁ x - a)) *
    normalCutoffBump (ε⁻¹ * (ℓ₂ x - b))

theorem isClosed_twoNormalTube (ℓ₁ ℓ₂ : E →L[ℝ] ℝ) (a b ε : ℝ) :
    IsClosed (twoNormalTube ℓ₁ ℓ₂ a b ε) :=
  (isClosed_le (ℓ₁.continuous.sub continuous_const).abs continuous_const).inter
    (isClosed_le (ℓ₂.continuous.sub continuous_const).abs continuous_const)

theorem contDiff_twoNormalCutoff (ℓ₁ ℓ₂ : E →L[ℝ] ℝ) (a b ε : ℝ) :
    ContDiff ℝ ∞ (twoNormalCutoff ℓ₁ ℓ₂ a b ε) :=
  contDiff_const.sub
    ((normalCutoffBump.contDiff.comp (contDiff_const.mul (ℓ₁.contDiff.sub contDiff_const))).mul
      (normalCutoffBump.contDiff.comp (contDiff_const.mul (ℓ₂.contDiff.sub contDiff_const))))

theorem twoNormalCutoff_mem_Icc (ℓ₁ ℓ₂ : E →L[ℝ] ℝ) (a b ε : ℝ) (x : E) :
    twoNormalCutoff ℓ₁ ℓ₂ a b ε x ∈ Icc (0 : ℝ) 1 := by
  have h₁ := normalCutoffBump.nonneg (x := ε⁻¹ * (ℓ₁ x - a))
  have h₂ := normalCutoffBump.nonneg (x := ε⁻¹ * (ℓ₂ x - b))
  have hprod := mul_le_mul
    (normalCutoffBump.le_one (x := ε⁻¹ * (ℓ₁ x - a)))
    (normalCutoffBump.le_one (x := ε⁻¹ * (ℓ₂ x - b))) h₂ (by norm_num : (0 : ℝ) ≤ 1)
  dsimp only [twoNormalCutoff]
  constructor <;> nlinarith [mul_nonneg h₁ h₂]

theorem twoNormalCutoff_eq_zero (ℓ₁ ℓ₂ : E →L[ℝ] ℝ) (a b : ℝ)
    {ε : ℝ} (hε : 0 < ε) {x : E}
    (h₁ : |ℓ₁ x - a| ≤ ε) (h₂ : |ℓ₂ x - b| ≤ ε) :
    twoNormalCutoff ℓ₁ ℓ₂ a b ε x = 0 := by
  have hratio {z : ℝ} (hz : |z| ≤ ε) : |ε⁻¹ * z| ≤ 1 := by
    rw [abs_mul, abs_inv, abs_of_pos hε]
    exact (mul_le_mul_of_nonneg_left hz (inv_nonneg.mpr hε.le)).trans_eq
      (inv_mul_cancel₀ hε.ne')
  rw [twoNormalCutoff, normalCutoffBump_one (hratio h₁),
    normalCutoffBump_one (hratio h₂)]
  norm_num

theorem tsupport_twoNormalCutoff_subset (ℓ₁ ℓ₂ : E →L[ℝ] ℝ) (a b : ℝ)
    {ε : ℝ} (hε : 0 < ε) :
    tsupport (twoNormalCutoff ℓ₁ ℓ₂ a b ε) ⊆
      {x | ε ≤ |ℓ₁ x - a| ∨ ε ≤ |ℓ₂ x - b|} := by
  apply closure_minimal _
    ((isClosed_le continuous_const (ℓ₁.continuous.sub continuous_const).abs).union
      (isClosed_le continuous_const (ℓ₂.continuous.sub continuous_const).abs))
  intro x hx
  by_contra hout
  have hnot := not_or.mp hout
  exact hx (twoNormalCutoff_eq_zero ℓ₁ ℓ₂ a b hε
    (le_of_not_ge hnot.1) (le_of_not_ge hnot.2))

theorem twoNormalCutoff_eq_one (ℓ₁ ℓ₂ : E →L[ℝ] ℝ) (a b : ℝ)
    {ε : ℝ} (hε : 0 < ε) {x : E}
    (hx : 2 * ε ≤ |ℓ₁ x - a| ∨ 2 * ε ≤ |ℓ₂ x - b|) :
    twoNormalCutoff ℓ₁ ℓ₂ a b ε x = 1 := by
  have hratio {z : ℝ} (hz : 2 * ε ≤ |z|) : 2 ≤ |ε⁻¹ * z| := by
    rw [abs_mul, abs_inv, abs_of_pos hε]
    have h := mul_le_mul_of_nonneg_left hz (inv_nonneg.mpr hε.le)
    have heq : ε⁻¹ * (2 * ε) = 2 := by field_simp
    rwa [heq] at h
  rcases hx with hx | hx
  · rw [twoNormalCutoff, normalCutoffBump_zero (hratio hx), zero_mul, sub_zero]
  · rw [twoNormalCutoff, normalCutoffBump_zero (hratio hx), mul_zero, sub_zero]

private theorem fderiv_twoNormalCutoff_apply (ℓ₁ ℓ₂ : E →L[ℝ] ℝ)
    (a b ε : ℝ) (x v : E) :
    fderiv ℝ (twoNormalCutoff ℓ₁ ℓ₂ a b ε) x v =
      -(deriv (normalCutoffBump : ℝ → ℝ) (ε⁻¹ * (ℓ₁ x - a)) *
          (ε⁻¹ * ℓ₁ v) * normalCutoffBump (ε⁻¹ * (ℓ₂ x - b)) +
        normalCutoffBump (ε⁻¹ * (ℓ₁ x - a)) *
          (deriv (normalCutoffBump : ℝ → ℝ) (ε⁻¹ * (ℓ₂ x - b)) * (ε⁻¹ * ℓ₂ v))) := by
  have hcomp (ℓ : E →L[ℝ] ℝ) (c : ℝ) :=
    ((normalCutoffBump.contDiff (n := (⊤ : ℕ∞))).differentiable (by simp)
      (ε⁻¹ * (ℓ x - c))).hasDerivAt.comp_hasFDerivAt x
        ((ℓ.hasFDerivAt.sub_const c).const_mul ε⁻¹)
  have hd := ((hcomp ℓ₁ a).mul (hcomp ℓ₂ b)).const_sub 1
  change HasFDerivAt (twoNormalCutoff ℓ₁ ℓ₂ a b ε) _ x at hd
  rw [hd.fderiv]
  simp only [neg_apply, add_apply, smul_apply, smul_eq_mul, Function.comp_apply]
  ring

/-- The derivative vanishes outside the genuine square tube. -/
theorem fderiv_twoNormalCutoff_eq_zero (ℓ₁ ℓ₂ : E →L[ℝ] ℝ) (a b : ℝ)
    {ε : ℝ} (hε : 0 < ε) {x : E}
    (hx : x ∉ twoNormalTube ℓ₁ ℓ₂ a b ε) (v : E) :
    fderiv ℝ (twoNormalCutoff ℓ₁ ℓ₂ a b ε) x v = 0 := by
  have hratio {z : ℝ} (hz : 2 * ε < |z|) : 2 < |ε⁻¹ * z| := by
    rw [abs_mul, abs_inv, abs_of_pos hε]
    have h := mul_lt_mul_of_pos_left hz (inv_pos.mpr hε)
    have heq : ε⁻¹ * (2 * ε) = 2 := by field_simp
    rwa [heq] at h
  rw [fderiv_twoNormalCutoff_apply]
  rcases not_and_or.mp hx with hx | hx
  · have hr := hratio (lt_of_not_ge hx)
    rw [normalCutoffBump_deriv_zero hr, normalCutoffBump_zero hr.le]
    ring
  · have hr := hratio (lt_of_not_ge hx)
    rw [normalCutoffBump_deriv_zero hr, normalCutoffBump_zero hr.le]
    ring

/-- One fixed bump supplies a uniform bound for every two-normal cutoff.
The directions on the right are the actual linear normal coordinates. -/
theorem exists_twoNormalCutoff_deriv_bound :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (ℓ₁ ℓ₂ : E →L[ℝ] ℝ) (a b : ℝ)
      (ε : ℝ), 0 < ε → ∀ x v : E,
      |fderiv ℝ (twoNormalCutoff ℓ₁ ℓ₂ a b ε) x v| ≤
        (B / ε) * (|ℓ₁ v| + |ℓ₂ v|) := by
  obtain ⟨B, hB⟩ := ContDiff.lipschitzWith_of_hasCompactSupport
    normalCutoffBump.hasCompactSupport (normalCutoffBump.contDiff (n := (⊤ : ℕ∞))) (by simp)
  have hb (t : ℝ) : |deriv (normalCutoffBump : ℝ → ℝ) t| ≤ B := by
    simpa only [Real.norm_eq_abs] using norm_deriv_le_of_lipschitz hB (x₀ := t)
  refine ⟨B, B.coe_nonneg, ?_⟩
  intro ℓ₁ ℓ₂ a b ε hε x v
  rw [fderiv_twoNormalCutoff_apply, abs_neg]
  calc
    _ ≤ |deriv (normalCutoffBump : ℝ → ℝ) (ε⁻¹ * (ℓ₁ x - a)) *
          (ε⁻¹ * ℓ₁ v) * normalCutoffBump (ε⁻¹ * (ℓ₂ x - b))| +
        |normalCutoffBump (ε⁻¹ * (ℓ₁ x - a)) *
          (deriv (normalCutoffBump : ℝ → ℝ) (ε⁻¹ * (ℓ₂ x - b)) * (ε⁻¹ * ℓ₂ v))| :=
      abs_add_le _ _
    _ = |deriv (normalCutoffBump : ℝ → ℝ) (ε⁻¹ * (ℓ₁ x - a))| *
          (ε⁻¹ * |ℓ₁ v|) * |normalCutoffBump (ε⁻¹ * (ℓ₂ x - b))| +
        |normalCutoffBump (ε⁻¹ * (ℓ₁ x - a))| *
          (|deriv (normalCutoffBump : ℝ → ℝ) (ε⁻¹ * (ℓ₂ x - b))| *
            (ε⁻¹ * |ℓ₂ v|)) := by
      simp only [abs_mul, abs_inv, abs_of_pos hε]
    _ ≤ B * (ε⁻¹ * |ℓ₁ v|) * 1 + 1 * (B * (ε⁻¹ * |ℓ₂ v|)) := by
      gcongr
      · exact hb _
      · exact normalCutoffBump_abs_le_one _
      · exact normalCutoffBump_abs_le_one _
      · exact hb _
    _ = (B / ε) * (|ℓ₁ v| + |ℓ₂ v|) := by ring

/-- At every point outside the actual normal intersection, the cutoff tends
to one. No uniform distance from the exceptional plane is assumed. -/
theorem tendsto_twoNormalCutoff_one (ℓ₁ ℓ₂ : E →L[ℝ] ℝ) (a b : ℝ) {x : E}
    (hx : ℓ₁ x ≠ a ∨ ℓ₂ x ≠ b) :
    Tendsto (fun ε : ℝ => twoNormalCutoff ℓ₁ ℓ₂ a b ε x) (𝓝[>] 0) (𝓝 1) := by
  apply tendsto_const_nhds.congr'
  rcases hx with hx | hx
  · have hpos : 0 < |ℓ₁ x - a| := abs_pos.mpr (sub_ne_zero.mpr hx)
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (Iio_mem_nhds (half_pos hpos))] with ε hε hs
    change ε < |ℓ₁ x - a| / 2 at hs
    exact (twoNormalCutoff_eq_one ℓ₁ ℓ₂ a b hε (x := x) (Or.inl (by linarith))).symm
  · have hpos : 0 < |ℓ₂ x - b| := abs_pos.mpr (sub_ne_zero.mpr hx)
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (Iio_mem_nhds (half_pos hpos))] with ε hε hs
    change ε < |ℓ₂ x - b| / 2 at hs
    exact (twoNormalCutoff_eq_one ℓ₁ ℓ₂ a b hε (x := x) (Or.inr (by linarith))).symm

end DifferentialGeometry.Analysis
end

noncomputable section

namespace DifferentialGeometry.Analysis

/-- The differential of the literal two-normal cutoff respects an actual
linear source map. -/
theorem fderiv_twoNormalCutoff_comp
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (e : E →L[ℝ] F) (ℓ₁ ℓ₂ : F →L[ℝ] ℝ) (a b ε : ℝ) (x v : E) :
    fderiv ℝ (twoNormalCutoff (ℓ₁.comp e) (ℓ₂.comp e) a b ε) x v =
      fderiv ℝ (twoNormalCutoff ℓ₁ ℓ₂ a b ε) (e x) (e v) := by
  have heq : twoNormalCutoff (ℓ₁.comp e) (ℓ₂.comp e) a b ε =
      (twoNormalCutoff ℓ₁ ℓ₂ a b ε) ∘ e := rfl
  rw [heq, fderiv_comp x
    ((contDiff_twoNormalCutoff ℓ₁ ℓ₂ a b ε).differentiable (by simp) (e x))
    e.differentiableAt, e.fderiv, ContinuousLinearMap.comp_apply]

end DifferentialGeometry.Analysis
end
