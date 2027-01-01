/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerJiangNaber.Necks.FiniteCenters
import RicciFlow.CheegerJiangNaber.Necks.FinitePackingMass
import RicciFlow.CheegerJiangNaber.Necks.PackingBoundsContract
import RicciFlow.CheegerJiangNaber.Necks.RadiusControl

/-! Actual admissible packing bounds from a positive radius floor and relative volume growth. -/

noncomputable section
open Set Metric MeasureTheory
open scoped ENNReal NNReal
namespace CheegerJiangNaber

/-- Explicit packing constant for a positive radius floor and cardinal bound. -/
def radiusFloorPackingConstant (n : ℕ) (ℓ D : ℝ) : ℝ :=
  1 + (ℓ ^ n)⁻¹ + D ^ 2 * (5 / ℓ) ^ n

theorem radiusFloorPackingConstant_pos (n : ℕ) {ℓ D : ℝ} (hℓ : 0 < ℓ) :
    0 < radiusFloorPackingConstant n ℓ D := by
  unfold radiusFloorPackingConstant
  positivity

namespace NeckGeometry
variable {X : Type*} [MetricSpace X] [ProperSpace X] [MeasurableSpace X] [BorelSpace X]
  {n k : ℕ} {δ : ℝ≥0} {η : ℝ} {p : X}

/-- One admissible center bounds every removed radius by five, using the
actual Lipschitz radius function and the common observation ball. -/
theorem radius_le_five_of_radius_le_one (N : NeckGeometry n k δ η p)
    (hδ : δ ≤ 1) (x : N.centers) (hx : N.radius x ≤ 1) (y : N.centers) :
    (N.radius y : ℝ) ≤ 5 := by
  have hh := N.radius_le_add_mul_dist x y
  rw [dist_comm (x : X) (y : X)] at hh
  have hxR : (N.radius x : ℝ) ≤ 1 := by exact_mod_cast hx
  have hδR : (δ : ℝ) ≤ 1 := by exact_mod_cast hδ
  have hy : dist (y : X) p < 2 := N.centers_subset y.property
  have hx' : dist (x : X) p < 2 := N.centers_subset x.property
  have hd : dist (y : X) (x : X) < 4 := by
    have ht := dist_triangle (y : X) p (x : X)
    rw [dist_comm p (x : X)] at ht
    linarith
  nlinarith [mul_le_mul_of_nonneg_right hδR (dist_nonneg (x := (y : X)) (y := (x : X)))]

/-- A positive radius floor and a finite cardinal bound imply both actual
admissible packing bounds. The constant is uniform in rank k<=n. No harmonic
map, good set, or already established packing estimate is assumed. -/
theorem hasAdmissiblePackingBounds_of_radius_floor_card (N : NeckGeometry n k δ η p)
    (hkn : k ≤ n) (hδ : δ ≤ 1) {ℓ : ℝ} (hℓ : 0 < ℓ) (hℓ1 : ℓ ≤ 1)
    (hfloor : ∀ x : N.centers, ℓ ≤ (N.radius x : ℝ)) {D : ℝ≥0}
    (hcard : (Nat.card N.centers : ℝ≥0∞) ≤ (D : ℝ≥0∞) ^ 2) :
    HasAdmissibleNeckPackingBounds N (radiusFloorPackingConstant n ℓ D) := by
  let A := radiusFloorPackingConstant n ℓ D
  have hA : 0 < A := radiusFloorPackingConstant_pos n hℓ
  have hfin := N.finite_centers_of_positive_radius_floor hℓ hfloor
  have hpos (x : N.centers) : 0 < N.radius x := by exact_mod_cast hℓ.trans_le (hfloor x)
  refine ⟨hA, ?_⟩
  intro x r hr hrx hr1 _hball
  have hrR : 0 < (r : ℝ) := by exact_mod_cast hr
  have hr1R : (r : ℝ) ≤ 1 := by exact_mod_cast hr1
  have hℓr : ℓ ≤ (r : ℝ) := (hfloor x).trans (by exact_mod_cast hrx)
  have hpowr : (r : ℝ) ^ k ≤ 1 := pow_le_one₀ hrR.le hr1R
  have hℓnk : ℓ ^ n ≤ ℓ ^ k := pow_le_pow_of_le_one hℓ.le hℓ1 hkn
  have hAinv : A⁻¹ ≤ ℓ ^ n := by
    have hb : (ℓ ^ n)⁻¹ ≤ A := by
      dsimp [A, radiusFloorPackingConstant]
      have ht : 0 ≤ (D : ℝ) ^ 2 * (5 / ℓ) ^ n := by positivity
      linarith
    simpa only [inv_inv] using inv_anti₀ (inv_pos.mpr (pow_pos hℓ n)) hb
  have hl : A⁻¹ * (r : ℝ) ^ k ≤ ℓ ^ k :=
    ((mul_le_mul_of_nonneg_left hpowr (inv_pos.mpr hA).le).trans_eq (mul_one _)).trans
      (hAinv.trans hℓnk)
  refine ⟨(ENNReal.ofReal_le_ofReal hl).trans
    (neckPackingMeasure_ball_lower_of_radius_floor k N.radius x hℓ hrR (hfloor x)), ?_⟩
  have hbound := N.radius_le_five_of_radius_le_one hδ x (hrx.trans hr1)
  have htotal := neckPackingMeasure_univ_le_card_mul_radius_bound k N.radius hfin hpos hbound
  have htotal' : neckPackingMeasure k N.centers N.radius univ ≤
      ENNReal.ofReal ((D : ℝ) ^ 2 * (5 : ℝ) ^ k) := by
    apply htotal.trans
    have hm := mul_le_mul' hcard (le_rfl : ENNReal.ofReal ((5 : ℝ) ^ k) ≤ _)
    simpa only [ENNReal.ofReal_mul (sq_nonneg (D : ℝ)),
      ENNReal.ofReal_pow D.coe_nonneg, ENNReal.ofReal_coe_nnreal] using hm
  have hb : (1 : ℝ) ≤ 5 / ℓ := (le_div_iff₀ hℓ).mpr (by linarith)
  have hpk := pow_le_pow_right₀ hb hkn
  have hpr := pow_le_pow_left₀ hℓ.le hℓr k
  have he : (5 / ℓ) ^ k * ℓ ^ k = (5 : ℝ) ^ k := by
    rw [div_pow, div_mul_cancel₀ _ (pow_pos hℓ k).ne']
  have hu : (D : ℝ) ^ 2 * (5 : ℝ) ^ k ≤ A * (r : ℝ) ^ k := by
    calc
      _ = (D : ℝ) ^ 2 * ((5 / ℓ) ^ k * ℓ ^ k) := by rw [he]
      _ ≤ (D : ℝ) ^ 2 * ((5 / ℓ) ^ n * (r : ℝ) ^ k) := by gcongr
      _ = ((D : ℝ) ^ 2 * (5 / ℓ) ^ n) * (r : ℝ) ^ k := (mul_assoc _ _ _).symm
      _ ≤ A * (r : ℝ) ^ k := by
        apply mul_le_mul_of_nonneg_right _ (pow_nonneg hrR.le k)
        dsimp [A, radiusFloorPackingConstant]
        have ht : 0 ≤ (ℓ ^ n)⁻¹ := by positivity
        linarith
  exact (measure_mono (subset_univ _)).trans
    (htotal'.trans (ENNReal.ofReal_le_ofReal hu))

/-- Relative measure growth supplies the cardinal bound used by the positive
radius-floor packing theorem. This is a noncircular induction-base interface. -/
theorem hasAdmissiblePackingBounds_of_radius_floor_growth (N : NeckGeometry n k δ η p)
    (hkn : k ≤ n) (hδ : δ ≤ 1) {ℓ : ℝ} (hℓ : 0 < ℓ) (hℓ1 : ℓ ≤ 1)
    (hfloor : ∀ x : N.centers, ℓ ≤ (N.radius x : ℝ))
    (μ : Measure X) [μ.IsOpenPosMeasure] [IsFiniteMeasureOnCompacts μ] {D : ℝ≥0}
    (hgrowth : ∀ x, μ (closedBall x (2 + (neckTau n : ℝ) ^ 2 * ℓ)) ≤
      (D : ℝ≥0∞) * μ (closedBall x ((neckTau n : ℝ) ^ 2 * ℓ / 3))) :
    HasAdmissibleNeckPackingBounds N (radiusFloorPackingConstant n ℓ D) :=
  N.hasAdmissiblePackingBounds_of_radius_floor_card hkn hδ hℓ hℓ1 hfloor
    (N.card_centers_le_of_radius_floor hℓ hfloor μ hgrowth)

end NeckGeometry
end CheegerJiangNaber
