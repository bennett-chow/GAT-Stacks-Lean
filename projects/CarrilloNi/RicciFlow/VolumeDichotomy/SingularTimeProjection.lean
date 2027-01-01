/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic

/-! # Projection of the singular set to the splitting line and time

A parabolic ball of radius r contributes a rectangle of area 4r³. A covering
exponent strictly below three therefore makes the projection Lebesgue-null.
Line invariance then makes almost every time slice regular, without any
measurability assumption on the singular set itself.
-/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace RicciFlow.VolumeDichotomy

/-- Space-time rectangle containing the projection of one parabolic ball. -/
def parabolicProjectionRectangle (p : ℝ × ℝ) (r : ℝ) : Set (ℝ × ℝ) :=
  Icc (p.1-r) (p.1+r) ×ˢ Icc (p.2-r^2) (p.2+r^2)

private theorem rectangle_measure (p : ℝ × ℝ) {r : ℝ} (hr : 0 ≤ r) :
    (volume.prod volume) (parabolicProjectionRectangle p r) = ENNReal.ofReal (4*r^3) := by
  rw [parabolicProjectionRectangle, Measure.prod_prod, Real.volume_Icc, Real.volume_Icc,
    ← ENNReal.ofReal_mul (by linarith)]
  congr 1
  ring

/-- The exponent can be any d<3. In dimension four Bamler's codimension-four
bound on a bounded neighborhood gives d=2+ε, so any ε between zero and one works. -/
theorem null_of_parabolic_projection_cover {A : Set (ℝ × ℝ)} {C d : ℝ} (hd : d < 3)
    {r : ℕ → ℝ} (hr : ∀ n, 0 < r n) (hr₀ : Tendsto r atTop (𝓝 0))
    (boxes : ℕ → Finset (ℝ × ℝ))
    (hcover : ∀ n, A ⊆ ⋃ p ∈ boxes n, parabolicProjectionRectangle p (r n))
    (hcount : ∀ n, ((boxes n).card : ℝ) ≤ C * (r n) ^ (-d)) :
    (volume.prod volume) A = 0 := by
  have hle (n : ℕ) : (volume.prod volume) A ≤ ENNReal.ofReal ((4*C)*(r n)^(3-d)) := by
    calc
      _ ≤ (volume.prod volume) (⋃ p ∈ boxes n, parabolicProjectionRectangle p (r n)) :=
        measure_mono (hcover n)
      _ ≤ ∑ p ∈ boxes n, (volume.prod volume) (parabolicProjectionRectangle p (r n)) :=
        measure_biUnion_finset_le _ _
      _ = ENNReal.ofReal (((boxes n).card : ℝ) * (4*(r n)^3)) := by
        simp [rectangle_measure _ (hr n).le, nsmul_eq_mul, ENNReal.ofReal_mul]
      _ ≤ ENNReal.ofReal ((C * (r n) ^ (-d)) * (4*(r n)^3)) :=
        ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (hcount n)
          (mul_nonneg (by norm_num) (pow_nonneg (hr n).le _)))
      _ = _ := by
        congr 1
        rw [show (3:ℝ)-d = -d+3 by ring, Real.rpow_add (hr n),
          show (r n)^((3:ℝ)) = (r n)^(3:ℕ) from Real.rpow_natCast _ 3]
        ring
  have hp : Tendsto (fun n => r n ^ ((3:ℝ)-d)) atTop (𝓝 0) := by
    simpa [Function.comp_def, Real.zero_rpow (by linarith : (3:ℝ)-d ≠ 0)] using
      (Real.continuous_rpow_const (by linarith : 0 ≤ (3:ℝ)-d)).continuousAt.tendsto.comp hr₀
  have hlim : Tendsto (fun n => ENNReal.ofReal ((4*C)*(r n)^(3-d))) atTop (𝓝 0) := by
    simpa [Function.comp_def] using
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp (hp.const_mul (4*C))
  exact le_antisymm (ge_of_tendsto' hlim hle) zero_le

/-- A countable exhaustion suffices. Every bad time contains an entire singular
line, so it lies in a null vertical section of the union of the projections. -/
theorem ae_regular_time_of_null_projections {bad : Set ℝ} (A : ℕ → Set (ℝ × ℝ))
    (hnull : ∀ n, (volume.prod volume) (A n) = 0)
    (hline : ∀ t ∈ bad, ∀ x : ℝ, (x, t) ∈ ⋃ n, A n) :
    ∀ᵐ t : ℝ, t ∉ bad := by
  have h : ∀ᵐ p ∂(volume.prod volume), p ∉ ⋃ n, A n := by
    rw [ae_iff]
    simpa only [not_not, ofPred_mem_eq] using measure_iUnion_null hnull
  obtain ⟨x, hx⟩ := (Measure.ae_ae_of_ae_prod h).exists
  filter_upwards [hx] with t ht
  exact fun hb => ht (hline t hb x)

/-- A single comparison time works at every scale of a tangent-flow sequence. -/
theorem ae_good_times_at_all_parabolic_rescalings {good : Set ℝ}
    (hg : ∀ᵐ t : ℝ, t ∈ good) (s : ℝ) (scale : ℕ → ℝ) (hs : ∀ n, 0 < scale n) :
    ∀ᵐ τ : ℝ, ∀ n, s + scale n ^ 2 * τ ∈ good := by
  apply ae_all_iff.mpr
  intro n
  exact ((quasiMeasurePreserving_add_left volume s).comp
    (Measure.quasiMeasurePreserving_smul volume (pow_ne_zero 2 (hs n).ne'))).ae hg

theorem exists_good_time_at_all_parabolic_rescalings {good : Set ℝ}
    (hg : ∀ᵐ t : ℝ, t ∈ good) (s : ℝ) (scale : ℕ → ℝ) (hs : ∀ n, 0 < scale n)
    {a b : ℝ} (hab : a < b) : ∃ τ ∈ Ioo a b, ∀ n, s + scale n ^ 2 * τ ∈ good := by
  apply Measure.exists_mem_of_measure_ne_zero_of_ae _
    (ae_restrict_of_ae (ae_good_times_at_all_parabolic_rescalings hg s scale hs))
  rw [Real.volume_Ioo]
  exact ENNReal.ofReal_ne_zero_iff.mpr (sub_pos.mpr hab)

end RicciFlow.VolumeDichotomy
