/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/

import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Cylinder.ReactionJets
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Cylinder.TensorInterior

/-! # Pointwise Bochner errors for stable tensor derivatives

The highest derivative in a Bernstein estimate is initially uncontrolled.
Enlarging the amplitude by the size of that one derivative gives a linear
reaction bound at the point. Young's inequality then gives the quadratic
bound used at the maximum of the cutoff quantity. -/

noncomputable section
open Bundle Manifold
open scoped Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Tensor.RSTensor
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.CheegerGromovCompactness
open BryantBlueprint
namespace BryantLaw
local notation "I₄" => 𝓘(ℝ, Euc 4)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (Euc 4) M] [IsManifold I₄ ∞ M]
  [T3Space M] {g : SmoothRiemannianMetric I₄ M} {p : C^∞⟮I₄, M; ℝ⟯}
local notation "Field" => Tensor0SField (𝕜 := ℝ) (E := Euc 4) (H := Euc 4) (I := I₄) (M := M) ∞

/-- Pointwise connection-Laplacian estimate with all lower jets controlled
and the top jet explicitly displayed on the right. -/
theorem stable_rough_top_jet (hs : gradientRicciSoliton g p 0) {A : Field 2}
    (hA : SteadyStabilityEquation g p A) (j : ℕ) (x : M) {w K B : ℝ}
    (hw : 0 < w) (hK : 0 ≤ K) (hB : 0 ≤ B)
    (hr : ScaleJetBound g (metricRm04 g) x j 2 w K)
    (ha : ∀ i < j, covariantJetSize g A i x ≤ B * w ^ i) :
    let T := iterCov g 2 A j
    √(normSq0S g x (2+j) (weightedRoughLaplacian0S g p T x)) ≤
      stableJetConstant j 0 * K * w^2 * (B*w^j + covariantJetSize g A j x) := by
  let N := covariantJetSize g A j x
  let B' := B + N / w^j
  have hN : 0 ≤ N := Real.sqrt_nonneg _
  have hpos := pow_pos hw j
  have he : B' * w^j = B*w^j + N := by
    rw [show B' = B + N/w^j from rfl, add_mul,div_mul_cancel₀ _ hpos.ne']
  have hb : ScaleJetBound g A x (j+0) 0 w B' := by
    intro i hi
    rw [Nat.zero_add]
    rcases lt_or_eq_of_le (show i ≤ j by simpa using hi) with h | rfl
    · exact (ha i h).trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right
        (div_nonneg hN hpos.le)) (pow_nonneg hw.le _))
    · exact he.symm ▸ le_add_of_nonneg_left (mul_nonneg hB hpos.le)
  have H := stable_equation_jet_bound hs hA j 0 x hw.le hK hr hb
  change √(normSq0S g x (2+j) (weightedRoughLaplacian0S g p (iterCov g 2 A j) x)) ≤ _ at H
  apply H.trans_eq
  rw [Nat.add_zero,pow_add,← he]
  ring

/-- Lower scalar Bochner bound, with no upper bound assumed for the top derivative. -/
theorem stable_inner_top_jet (hs : gradientRicciSoliton g p 0) {A : Field 2}
    (hA : SteadyStabilityEquation g p A) (j : ℕ) (x : M) {w K B : ℝ}
    (hw : 0 < w) (hK : 0 ≤ K) (hB : 0 ≤ B)
    (hr : ScaleJetBound g (metricRm04 g) x j 2 w K)
    (ha : ∀ i < j, covariantJetSize g A i x ≤ B * w ^ i) :
    let T := iterCov g 2 A j
    0 - (stableJetConstant j 0 * K * w^2 * (3 * tensorSquare g T x + (B*w^j)^2)) ≤
      2 * inner0S g x (2+j) (weightedRoughLaplacian0S g p T x) (T x) := by
  let T := iterCov g 2 A j
  let N := covariantJetSize g A j x
  let P := stableJetConstant j 0*K*w^2
  have hP : 0 ≤ P := mul_nonneg (mul_nonneg (stableJetConstant_nonneg ..) hK) (sq_nonneg _)
  have hN : 0 ≤ N := Real.sqrt_nonneg _
  have hNs : N^2 = tensorSquare g T x := Real.sq_sqrt (normSq0S_nonneg ..)
  have hd := stable_rough_top_jet hs hA j x hw hK hB hr ha
  have hi := abs_inner0S_le g x (2+j) (weightedRoughLaplacian0S g p T x) (T x)
  have hi' := (abs_le.mp (hi.trans (mul_le_mul_of_nonneg_right hd hN))).1
  change -(P * (B*w^j + N) * N) ≤ inner0S g x (2+j) _ _ at hi'
  change 0 - P*(3*tensorSquare g T x + (B*w^j)^2) ≤ 2 * inner0S g x (2+j) _ _
  rw [← hNs]
  nlinarith only [hi', mul_nonneg hP (sq_nonneg (B*w^j - N))]

end BryantLaw
