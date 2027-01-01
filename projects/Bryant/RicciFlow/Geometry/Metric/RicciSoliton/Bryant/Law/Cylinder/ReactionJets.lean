/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/

import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Cylinder.CommutatorReaction
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Cylinder.JetAlgebra

/-! # Uniform bounds on all derivatives of the stability reaction

The induction commutes the actual weighted connection Laplacian through
successive covariant derivatives. The constants depend only on the two orders.
Curvature costs two powers of the inverse length scale. -/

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

/-- Scale-sharp derivatives of the zeroth-order curvature reaction. -/
theorem stabilityReaction_jet_bound {A : Field 2} (x : M) {m : ℕ} {w K B : ℝ}
    (hw : 0 ≤ w) (hK : 0 ≤ K) (hr : ScaleJetBound g (metricRm04 g) x m 2 w K)
    (hA : ScaleJetBound g A x m 0 w B) :
    covariantJetSize g (stabilityReaction g A) m x ≤
      (2 * doubleTraceConstant 2 m) * (K*B) * w^(2+m) := by
  rw [stabilityReaction,covariantJetSize_smul,abs_neg,abs_of_pos (by norm_num : 0 < (2:ℝ))]
  apply (mul_le_mul_of_nonneg_left (doubleContract_scale_bound g _ _ _ x hw hK hr hA)
    (by norm_num : (0:ℝ) ≤ 2)).trans_eq
  simp only [Nat.add_zero]
  ring

/-- Scale-sharp derivatives of the curvature commutator at arbitrary tensor rank. -/
theorem commutatorReaction_jet_bound {r : ℕ} (D : Field (r + 1)) (x : M)
    {m d : ℕ} {w K B : ℝ} (hw : 0 ≤ w) (hK : 0 ≤ K)
    (hr : ScaleJetBound g (metricRm04 g) x m 2 w K) (hD : ScaleJetBound g D x m d w B) :
    covariantJetSize g (commutatorReaction g D) m x ≤
      (2*r*doubleTraceConstant (r+1) m) * (K*B) * w^(2+d+m) := by
  rw [commutatorReaction,covariantJetSize_smul,abs_neg,abs_of_pos (by norm_num : 0 < (2:ℝ))]
  have h := covariantJetSize_sum g Finset.univ (fun q : Fin r =>
    doubleContract g (actionPermutation q) (metricRm04 g) D) m x
  have hb (q : Fin r) := doubleContract_scale_bound g (actionPermutation q) _ _ x hw hK hr hD
  apply (mul_le_mul_of_nonneg_left (h.trans (Finset.sum_le_sum (fun i _ => hb i)))
    (by norm_num : (0:ℝ) ≤ 2)).trans_eq
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- Constants in the iterated equation, where the first order counts derivatives
taken before applying the weighted Laplacian and the second counts those after. -/
def stableJetConstant : ℕ → ℕ → ℝ
  | 0, m => 2 * doubleTraceConstant 2 m
  | j+1, m => stableJetConstant j (m+1) + 2 * ((2+j : ℕ):ℝ) * doubleTraceConstant ((2+j)+1) m

theorem stableJetConstant_nonneg (j m : ℕ) : 0 ≤ stableJetConstant j m := by
  induction j generalizing m with
  | zero => exact mul_nonneg (by norm_num) (doubleTraceConstant_nonneg _ _)
  | succ j ih =>
    exact add_nonneg (ih _) (mul_nonneg (by positivity) (doubleTraceConstant_nonneg _ _))

/-- Intrinsic pointwise estimate on every derivative of the differentiated stable
tensor equation. All constants are universal in four dimensions. -/
theorem stable_equation_jet_bound (hs : gradientRicciSoliton g p 0) {A : Field 2}
    (hA : SteadyStabilityEquation g p A) (j m : ℕ) (x : M) {w K B : ℝ}
    (hw : 0 ≤ w) (hK : 0 ≤ K)
    (hr : ScaleJetBound g (metricRm04 g) x (j + m) 2 w K)
    (ha : ScaleJetBound g A x (j + m) 0 w B) :
    covariantJetSize g (weightedRoughField g p (iterCov g 2 A j)) m x ≤
      stableJetConstant j m * (K*B) * w^(2+j+m) := by
  induction j generalizing m with
  | zero =>
    change covariantJetSize g (weightedRoughField g p A) m x ≤ _
    rw [weightedRoughField_eq_reaction hA]
    simpa [stableJetConstant] using stabilityReaction_jet_bound x hw hK
      (by simpa using hr) (by simpa using ha)
  | succ j ih =>
    let T := iterCov g 2 A j
    change covariantJetSize g (weightedRoughField g p (metricNabla0S g T)) m x ≤ _
    rw [weightedRoughField_covariantDerivative hs]
    apply (covariantJetSize_add g _ _ m x).trans
    rw [covariantJetSize_derivative]
    have hi := ih (m+1) (hr.mono (by omega)) (ha.mono (by omega))
    have ht : ScaleJetBound g (metricNabla0S g T) x m (j+1) w B := by
      intro i him
      rw [covariantJetSize_derivative, covariantJetSize_iter]
      have h := ha (j+(i+1)) (by omega)
      simpa only [Nat.zero_add, show (j+1)+i = j+(i+1) by omega] using h
    have hc := commutatorReaction_jet_bound (metricNabla0S g T) x hw hK (hr.mono (by omega)) ht
    apply (add_le_add hi hc).trans_eq
    have he : 2+j+(m+1) = 2+(j+1)+m := by omega
    rw [he]
    simp only [stableJetConstant]
    ring

end BryantLaw
