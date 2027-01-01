/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.HarmonicRadius.EllipticBootstrap.ChangeOfFrame
import RicciFlow.CheegerNaber2015.HarmonicRadius.EuclideanLifting.SchauderEllipticity
import Mathlib.Algebra.Order.Chebyshev

/-! # Uniform ellipticity and contraction of the Hessian in a fixed coordinate frame -/

noncomputable section
open Set Matrix
open scoped Topology ContDiff NNReal Matrix
namespace DifferentialGeometry.HarmonicRadius

variable {n : ℕ} {I : Type*} [Fintype I]
local notation "E" => EuclideanSpace ℝ (Fin n)
local notation "e" => EuclideanSpace.basisFun (Fin n) ℝ

theorem standardPrincipal_eq_congruence (b : I → E) (a : I → I → E → ℝ) (x : E) :
    let P : Matrix I (Fin n) ℝ := fun i j => b i j
    (Matrix.of fun p q => standardPrincipal b a p q x) =
      P.transpose * ((Matrix.of fun i j => a i j x) * P) := by
  ext p q
  change (∑ i, ∑ j, b i p * a i j x * b j q) = ∑ i, b i p * (∑ j, a i j x * b j q)
  simp only [Finset.mul_sum, mul_assoc]

theorem contract_standardPrincipal (b : I → E) (a : I → I → E → ℝ)
    (x : E) (H : E →L[ℝ] E →L[ℝ] ℝ) :
    ∑ p, ∑ q, standardPrincipal b a p q x * H (e p) (e q) =
      ∑ i, ∑ j, a i j x * H (b i) (b j) := by
  have hrow i : b i = ∑ p, b i p • e p :=
    ((EuclideanSpace.basisFun (Fin n) ℝ).toBasis.sum_repr (b i)).symm
  have hex i j : H (b i) (b j) = ∑ p, ∑ q, (b i p * b j q) * H (e p) (e q) := by
    conv_lhs => arg 1; rw [hrow i]
    conv_lhs => arg 2; rw [hrow j]
    simp only [map_sum, _root_.sum_apply, map_smul, _root_.smul_apply, smul_eq_mul, Finset.mul_sum,
      mul_assoc]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by ring
  simp only [standardPrincipal, Finset.sum_mul, hex, Finset.mul_sum]
  conv_lhs => enter [2, p]; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  conv_lhs => enter [2, p]; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro p _
  apply Finset.sum_congr rfl
  intro q _
  ring

theorem exists_ellipticityBounds_of_frame (b : Module.Basis I ℝ E) (B K : ℝ≥0) :
    ∃ l L : ℝ, 0 < l ∧ 0 ≤ L ∧ ∀ (a : I → I → E → ℝ) (x : E),
      (∀ i j, |a i j x| ≤ K) →
      (∀ d : I → ℝ, ∑ i, d i ^ 2 ≤ B * ∑ i, ∑ j, a i j x * d i * d j) →
        HasEllipticityBounds (fun i j => standardPrincipal b a i j x) l L := by
  classical
  let P : Matrix I (Fin n) ℝ := fun i j => b i j
  let T : E →ₗ[ℝ] EuclideanSpace ℝ I := Matrix.toEuclideanLin P
  have hi : Function.Injective T := by
    intro u v hh
    exact WithLp.ofLp_injective 2 (basisMatrix_mulVec_injective b (congrArg WithLp.ofLp hh))
  have hdim : Module.finrank ℝ E = Module.finrank ℝ (EuclideanSpace ℝ I) :=
    (Module.finrank_eq_card_basis b).trans finrank_euclideanSpace.symm
  let J := (T.linearEquivOfInjective hi hdim).toContinuousLinearEquiv
  let C := 1 + ‖(J.symm : EuclideanSpace ℝ I →L[ℝ] E)‖
  let D := 1 + ‖(J : E →L[ℝ] EuclideanSpace ℝ I)‖
  have hC : 0 < C := by dsimp [C]; positivity
  have hD : 0 < D := by dsimp [D]; positivity
  refine ⟨(C ^ 2 * (1 + B))⁻¹, K * (Fintype.card I) * D ^ 2, by positivity, by positivity, ?_⟩
  intro a x hb hc v
  let d := J v
  let Q : Matrix I I ℝ := Matrix.of fun i j => a i j x
  let H := ∑ i, ∑ j, a i j x * d i * d j
  have he : inner ℝ v (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)
      (Matrix.of fun p q => standardPrincipal b a p q x) v) = H := by
    rw [standardPrincipal_eq_congruence, EuclideanSpace.inner_eq_star_dotProduct,
      Matrix.ofLp_toEuclideanCLM]
    change ((P.transpose * (Q * P)) *ᵥ v.ofLp) ⬝ᵥ (star v.ofLp) = H
    rw [star_trivial, dotProduct_comm, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
      Matrix.vecMul_transpose, ← Matrix.mulVec_mulVec]
    change (P *ᵥ v.ofLp) ⬝ᵥ (Q *ᵥ (P *ᵥ v.ofLp)) = _
    change d.ofLp ⬝ᵥ (Q *ᵥ d.ofLp) = _
    simp only [H, Q, dotProduct, Matrix.mulVec, Matrix.of_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have hsq : ∑ i, d i ^ 2 = ‖d‖ ^ 2 := (EuclideanSpace.real_norm_sq_eq d).symm
  have hc' : ‖d‖ ^ 2 ≤ B * H := hsq ▸ hc d.ofLp
  have hlo : ‖v‖ ≤ C * ‖d‖ := by
    calc ‖v‖ = ‖J.symm d‖ := (congrArg norm (J.symm_apply_apply v)).symm
         _ ≤ _ := (J.symm.toContinuousLinearMap.le_opNorm _).trans (mul_le_mul_of_nonneg_right
           (le_add_of_nonneg_left zero_le_one) (norm_nonneg _))
  have hhi : ‖d‖ ≤ D * ‖v‖ := (J.toContinuousLinearMap.le_opNorm _).trans
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (norm_nonneg _))
  have hsum : H ≤ K * (Fintype.card I) * ‖d‖ ^ 2 := by
    have h1 : H ≤ K * (∑ i, |d i|) ^ 2 := by
      calc _ ≤ ∑ i, ∑ j, (K : ℝ) * |d i| * |d j| := by
               apply Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
               apply (le_abs_self _).trans
               rw [abs_mul, abs_mul]
               gcongr
               exact hb i j
           _ = _ := by
             simp only [sq, Finset.mul_sum, Finset.sum_mul]
             exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    have h2 := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun i => |d i|)
    simp only [Finset.card_univ, sq_abs, hsq] at h2
    exact h1.trans (by simpa only [mul_assoc] using mul_le_mul_of_nonneg_left h2 K.coe_nonneg)
  change _ ≤ inner ℝ v (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (Matrix.of fun p q =>
    standardPrincipal b a p q x) v) ∧ inner ℝ v (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)
      (Matrix.of fun p q => standardPrincipal b a p q x) v) ≤ _
  rw [he]
  constructor
  · rw [inv_mul_le_iff₀ (by positivity : 0 < C ^ 2 * (1 + B))]
    have hsqlo := pow_le_pow_left₀ (norm_nonneg _) hlo 2
    rw [mul_pow] at hsqlo
    have hH : 0 ≤ H := by
      by_cases hd : d = 0
      · simp [H, hd]
      · exact (pos_of_mul_pos_right ((sq_pos_of_pos (norm_pos_iff.mpr hd)).trans_le hc')
          B.coe_nonneg).le
    have hc'' : ‖d‖ ^ 2 ≤ (1 + (B : ℝ)) * H := hc'.trans (by nlinarith)
    have hm := mul_le_mul_of_nonneg_left hc'' (sq_nonneg C)
    exact hsqlo.trans (by simpa only [mul_assoc] using hm)
  · have hs := pow_le_pow_left₀ (norm_nonneg _) hhi 2
    rw [mul_pow] at hs
    have hm := mul_le_mul_of_nonneg_left hs
      (mul_nonneg K.coe_nonneg (Nat.cast_nonneg (Fintype.card I)))
    exact hsum.trans (by simpa only [mul_assoc] using hm)

end DifferentialGeometry.HarmonicRadius
