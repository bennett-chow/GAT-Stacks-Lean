/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.MeasureTheory.Measure.NormalizedHausdorff
import DifferentialGeometry.Geometry.Comparison.Volume.Model

/-! Concrete volume ratios for the CJN neck definition. The model curvature is
`K`; when the Ricci lower bound is `-(n-1)δ²`, use `K = -δ²`. At radius zero we
use the supremum of positive-scale ratios. Under Bishop--Gromov monotonicity this
is the limiting density; that geometric compatibility is a separate obligation.
-/

noncomputable section
open MeasureTheory Metric Set
open DifferentialGeometry.Geometry.Riemannian.VolumeComparison
open scoped ENNReal NNReal

namespace CheegerJiangNaber
variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]

/-- Ratio to the actual constant-sectional-curvature model ball. -/
def positiveScaleVolumeRatio (n : ℕ) (K : ℝ) (x : X) (r : ℝ) : ℝ≥0∞ :=
  normalizedHausdorffMeasure n X (ball x r) / ENNReal.ofReal (modelVolume K n r)

/-- Zero radius is a density extension, not the undefined geometric expression
`volume(B₀)/volume(model B₀)`. Positive radii retain the actual ratio. -/
def volumeRatio (n : ℕ) (K : ℝ) (x : X) (r : ℝ≥0) : ℝ≥0∞ :=
  if r = 0 then ⨆ s : ℝ, ⨆ (_ : 0 < s), positiveScaleVolumeRatio n K x s
  else positiveScaleVolumeRatio n K x r

@[simp] theorem volumeRatio_of_pos (n : ℕ) (K : ℝ) (x : X)
    {r : ℝ≥0} (hr : 0 < r) :
    volumeRatio n K x r = positiveScaleVolumeRatio n K x r := by
  simp [volumeRatio, hr.ne']

theorem positiveScaleVolumeRatio_le_density (n : ℕ) (K : ℝ) (x : X)
    {r : ℝ} (hr : 0 < r) :
    positiveScaleVolumeRatio n K x r ≤ volumeRatio n K x 0 := by
  simp only [volumeRatio, ↓reduceIte]
  exact le_iSup_of_le r (le_iSup_of_le hr le_rfl)

/-- Pinching of extended nonnegative values using strict inequalities in both
directions. This rules out infinite values, rather than coercing infinity to zero. -/
def VolumeRatioPinched (a b : ℝ≥0∞) (ε : ℝ≥0) : Prop :=
  a < b + ε ∧ b < a + ε

theorem VolumeRatioPinched.left_ne_top {a b : ℝ≥0∞} {ε : ℝ≥0}
    (h : VolumeRatioPinched a b ε) : a ≠ ⊤ := ne_top_of_lt h.1

theorem VolumeRatioPinched.right_ne_top {a b : ℝ≥0∞} {ε : ℝ≥0}
    (h : VolumeRatioPinched a b ε) : b ≠ ⊤ := ne_top_of_lt h.2

/-- The nonnegative flat model has unit volume ratio at every positive scale. -/
theorem positiveScaleVolumeRatio_euclidean (n : ℕ) (hn : 0 < n)
    (x : EuclideanSpace ℝ (Fin n)) {r : ℝ} (hr : 0 < r) :
    positiveScaleVolumeRatio n 0 x r = 1 := by
  let : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  rw [positiveScaleVolumeRatio, normalizedHausdorffMeasure_euclidean,
    EuclideanSpace.volume_ball, modelVolume_zero n r hn]
  have hvol : 0 < euclideanUnitBallVolume n * r ^ n :=
    mul_pos (euclideanUnitBallVolume_pos n) (pow_pos hr n)
  have he : ENNReal.ofReal r ^ n *
      ENNReal.ofReal (Real.sqrt Real.pi ^ n / Real.Gamma ((n : ℝ) / 2 + 1)) =
      ENNReal.ofReal (euclideanUnitBallVolume n * r ^ n) := by
    rw [ENNReal.ofReal_mul (euclideanUnitBallVolume_pos n).le,
      ENNReal.ofReal_pow hr.le]
    simp only [euclideanUnitBallVolume, mul_comm]
  simp only [Fintype.card_fin] at *
  rw [he]
  exact ENNReal.div_self (ENNReal.ofReal_pos.mpr hvol).ne' ENNReal.ofReal_ne_top

/-- The density extension also gives one on the flat Euclidean model. -/
@[simp] theorem volumeRatio_euclidean (n : ℕ) (hn : 0 < n)
    (x : EuclideanSpace ℝ (Fin n)) (r : ℝ≥0) : volumeRatio n 0 x r = 1 := by
  by_cases hr : r = 0
  · subst r
    simp only [volumeRatio, ↓reduceIte]
    apply le_antisymm
    · exact iSup_le fun s => iSup_le fun hs => (positiveScaleVolumeRatio_euclidean n hn x hs).le
    · exact le_iSup_of_le 1 (le_iSup_of_le zero_lt_one
        (positiveScaleVolumeRatio_euclidean n hn x zero_lt_one).ge)
  · rw [volumeRatio_of_pos n 0 x (pos_iff_ne_zero.mpr hr)]
    exact positiveScaleVolumeRatio_euclidean n hn x
      (by exact_mod_cast (pos_iff_ne_zero.mpr hr : 0 < r))

/-- On finite values the extended-value formulation is precisely the printed
absolute-difference pinching, with no loss in its numerical tolerance. -/
theorem volumeRatioPinched_iff_abs_toReal {a b : ℝ≥0∞} {ε : ℝ≥0}
    (ha : a ≠ ⊤) (hb : b ≠ ⊤) :
    VolumeRatioPinched a b ε ↔ |a.toReal - b.toReal| < (ε : ℝ) := by
  have h₁ : a < b + ε ↔ a.toReal < b.toReal + (ε : ℝ) := by
    rw [← ENNReal.toReal_lt_toReal ha (ENNReal.add_ne_top.mpr ⟨hb, ENNReal.coe_ne_top⟩),
      ENNReal.toReal_add hb ENNReal.coe_ne_top, ENNReal.coe_toReal]
  have h₂ : b < a + ε ↔ b.toReal < a.toReal + (ε : ℝ) := by
    rw [← ENNReal.toReal_lt_toReal hb (ENNReal.add_ne_top.mpr ⟨ha, ENNReal.coe_ne_top⟩),
      ENNReal.toReal_add ha ENNReal.coe_ne_top, ENNReal.coe_toReal]
  rw [VolumeRatioPinched, h₁, h₂, abs_lt]
  constructor <;> rintro ⟨h, h'⟩ <;> constructor <;> linarith

/-- At the curvature scale, forcing the negative model onto Euclidean geometry
produces a fixed model ratio rather than the flat ratio one. This explains why
the neck definition must retain its chosen comparison curvature. -/
theorem positiveScaleVolumeRatio_euclidean_neg_sq_inv (n : ℕ) (hn : 0 < n)
    (x : EuclideanSpace ℝ (Fin n)) {δ : ℝ} (hδ : 0 < δ) :
    positiveScaleVolumeRatio n (-(δ ^ 2)) x δ⁻¹ =
      ENNReal.ofReal (euclideanUnitBallVolume n / modelVolume (-1) n 1) := by
  let : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  have hv : 0 < euclideanUnitBallVolume n := euclideanUnitBallVolume_pos n
  have hr : 0 < δ⁻¹ := inv_pos.mpr hδ
  have hm : 0 < modelVolume (-1) n 1 := modelVolume_pos hn one_pos ⟨zero_le_one, by norm_num⟩
  have hscale : modelVolume (-(δ ^ 2)) n δ⁻¹ =
      (δ⁻¹) ^ n * modelVolume (-1) n 1 := by
    simpa using modelVolume_neg_sq_scale 1 δ⁻¹ 1 n zero_le_one hr hn
  rw [positiveScaleVolumeRatio, normalizedHausdorffMeasure_euclidean,
    EuclideanSpace.volume_ball, hscale]
  simp only [Fintype.card_fin]
  change ENNReal.ofReal δ⁻¹ ^ n * ENNReal.ofReal (euclideanUnitBallVolume n) /
    ENNReal.ofReal ((δ⁻¹) ^ n * modelVolume (-1) n 1) = _
  rw [← ENNReal.ofReal_pow hr.le, ← ENNReal.ofReal_mul (pow_pos hr n).le,
    ← ENNReal.ofReal_div_of_pos (mul_pos (pow_pos hr n) hm)]
  congr 1
  field_simp

end CheegerJiangNaber
