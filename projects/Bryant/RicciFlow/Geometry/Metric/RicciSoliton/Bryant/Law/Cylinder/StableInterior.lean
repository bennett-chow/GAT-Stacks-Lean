/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex - assisted)
-/

import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Cylinder.BernsteinStep

/-! # All-order interior estimates for stable tensors on potential bands

Control of the zeroth - order tensor on a larger band implies intrinsic
covariant derivative bounds on the smaller band. No derivative of the
stable tensor is prescribed on the boundary. The constants are uniform for
all centers, all tensors and all admissible inverse length scales. -/

noncomputable section
open Manifold Bundle
open scoped Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.CheegerGromovCompactness BryantBlueprint
namespace BryantLaw
local notation "I₄" => 𝓘(ℝ, Euc 4)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (Euc 4) M] [IsManifold I₄ ∞ M]
  [T3Space M] {g : SmoothRiemannianMetric I₄ M} {f : C^∞⟮I₄, M; ℝ⟯}
local notation "Field" => Tensor0SField (𝕜 := ℝ) (E := Euc 4) (H := Euc 4) (I := I₄) (M := M) ∞

/-- Constants for obtaining derivatives through order `j` on the smaller band. -/
def bandJetConstant (K D : ℝ) : ℕ → ℝ
  | 0 => 1
  | j + 1 => (1 + interiorGainConstant j K D) * bandJetConstant K D j

theorem bandJetConstant_nonneg (K D : ℝ) (j : ℕ) : 0 ≤ bandJetConstant K D j := by
  induction j with
  | zero => exact zero_le_one
  | succ j ih =>
    exact mul_nonneg (add_nonneg zero_le_one (Real.sqrt_nonneg _)) ih

/-- Intrinsic elliptic estimates at the parabolic scale on a true steady
soliton, obtained with the weighted maximum principle on compact bands. -/
theorem stable_interior_jets (C : NormalEndChart g f) (hs : PositiveSolitonChart g f)
    {A : Field 2} (hA : SteadyStabilityEquation g (-f) A) (j : ℕ) (m : ℝ) {r w D K B : ℝ}
    (hr : 0 < r) (hend : C.start < m - 2 ^ j * r) (hw : 0 < w) (hw₁ : w ≤ 1)
    (hD : 0 ≤ D) (hK : 0 ≤ K) (hB : 0 ≤ B) (hwid : r⁻¹ ≤ D * w ^ 2)
    (hR : ∀ x, |f x - m| ≤ 2 ^ j * r → ScaleJetBound g (metricRm04 g) x j 2 w K)
    (hT : ∀ x, |f x - m| ≤ 2 ^ j * r → covariantJetSize g A 0 x ≤ B) :
    ∀ x, |f x - m| ≤ r → ScaleJetBound g A x j 0 w (bandJetConstant K D j * B) := by
  induction j generalizing r with
  | zero =>
    intro x hx i hi
    obtain rfl : i = 0 := Nat.eq_zero_of_le_zero hi
    simpa [bandJetConstant] using hT x (by simpa using hx)
  | succ j ih =>
    have hr' : 0 < 2 * r := by positivity
    have he : (2:ℝ) ^ j * (2 * r) = 2 ^ (j + 1) * r := by rw [pow_succ]; ring
    have hwidth : (2 * r)⁻¹ ≤ D * w ^ 2 :=
      (inv_anti₀ hr (by linarith : r ≤ 2 * r)).trans hwid
    have hprev := ih hr' (by rwa [he]) hwidth
      (fun y hy => (hR y (he ▸ hy)).mono (Nat.le_succ _))
      (fun y hy => hT y (he ▸ hy))
    let L := bandJetConstant K D j
    let G := interiorGainConstant j K D
    have hL : 0 ≤ L := bandJetConstant_nonneg ..
    have hG : 0 ≤ G := Real.sqrt_nonneg _
    have hLB : 0 ≤ L * B := mul_nonneg hL hB
    have hscale : L * B ≤ bandJetConstant K D (j + 1) * B := by
      change L * B ≤ ((1 + G) * L) * B
      nlinarith only [mul_nonneg hG hLB]
    intro x hx i hi
    rcases lt_or_eq_of_le hi with hi | rfl
    · have H := hprev x (hx.trans (by linarith)) i (by omega)
      exact H.trans (mul_le_mul_of_nonneg_right hscale (pow_nonneg hw.le _))
    · have hbig : 2 * r ≤ 2 ^ (j + 1) * r := by
        apply mul_le_mul_of_nonneg_right _ hr.le
        exact_mod_cast Nat.pow_le_pow_right (by omega : 0 < 2) (by omega : 1 ≤ j + 1)
      have H := stable_derivative_gain C hs hA j m hr' (by linarith) hw hw₁ hD hK
        hLB hwidth (fun y hl hu => hR y ((abs_le.mpr ⟨by linarith,by linarith⟩).trans hbig))
        (fun y hl hu => hprev y (abs_le.mpr ⟨by linarith, by linarith⟩)) x
        (by linarith [(abs_le.mp hx).1]) (by linarith [(abs_le.mp hx).2])
      apply H.trans
      rw [Nat.zero_add]
      apply mul_le_mul_of_nonneg_right _ (pow_nonneg hw.le _)
      change G * (L * B) ≤ ((1 + G) * L) * B
      nlinarith only [hLB]

end BryantLaw
