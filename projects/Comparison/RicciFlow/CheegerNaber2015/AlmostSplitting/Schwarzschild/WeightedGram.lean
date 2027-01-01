/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.AlmostSplitting.Schwarzschild.OriginalBounds

/-! # The complete Gram quadratic form for every unit target covector -/

noncomputable section

open Set
open scoped RealInnerProductSpace

namespace DifferentialGeometry.Schwarzschild

def weightedGram {m : ℝ} (hm : 0 < m) (e ξ : Direction) (x : chartDomain) : ℝ :=
  ∑ a, ∑ b, ξ.val a * ξ.val b * originalGram hm e a b x

private def pair (ξ : E3) (A : Fin 3 → ℝ) := ∑ i, ξ i * A i

private theorem pair_inner (ξ u : E3) : pair ξ (fun i => u i) = ⟪ξ,u⟫ := by
  simp only [pair,PiLp.inner_apply,Real.inner_apply]

private theorem pair_frame {m : ℝ} (w : Polar.regular m) (ξ : Direction) :
    pair ξ.val (fun a => Polar.sph a w.val)^2 + pair ξ.val (fun a => Polar.mer a w.val)^2 +
      pair ξ.val (fun a => Polar.az a w.val)^2 = 1 := by
  let S (a : Fin 3) := Polar.sph a w.val
  let M (a : Fin 3) := Polar.mer a w.val
  let A (a : Fin 3) := Polar.az a w.val
  let q := ξ.val
  calc
    _ = ∑ i, ∑ j, q i*q j*(S i*S j+M i*M j+A i*A j) := by
      simp only [pair,Fin.sum_univ_three,S,M,A,q]; ring
    _ = ∑ i, ∑ j, q i*q j*(if i=j then 1 else 0) := by
      exact Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl
        (fun j _ => congrArg _ (Polar.frame_components w i j)))
    _ = ‖q‖^2 := by
      rw [EuclideanSpace.real_norm_sq_eq]
      simp only [mul_ite,mul_one,mul_zero,Finset.sum_ite_eq,Finset.mem_univ,ite_true,sq]
    _ = 1 := by simp [q]

private theorem weighted_modeGram (m r t : ℝ) (q : E3) (c S M A : Fin 3 → ℝ) :
    (∑ i, ∑ j, q i*q j*Polar.modeGram m (c i) (c j) r t (S i) (M i) (A i) (S j) (M j) (A j)) =
      Polar.modeGram m (pair q c) (pair q c) r t (pair q S) (pair q M) (pair q A)
        (pair q S) (pair q M) (pair q A) := by
  simp only [pair,Polar.modeGram,Fin.sum_univ_three]
  ring

theorem weightedGram_chart_le {m : ℝ} (hm : 0 < m) (e ξ : Direction) (w : Polar.regular m) :
    weightedGram hm e ξ (Polar.chartMap m w) ≤
      1 + Polar.gramPerturbationBound m (w.val 0) (w.val 4) := by
  have hc : |pair ξ.val (fun a => m * e.val a)| ≤ m := by
    have he : pair ξ.val (fun a => m * e.val a) = m * ⟪ξ.val,e.val⟫ := by
      rw [← pair_inner]
      simp only [pair,Finset.mul_sum]
      exact Finset.sum_congr rfl (fun _ _ => by ring)
    rw [he,abs_mul,abs_of_pos hm]
    apply mul_le_of_le_one_right hm.le
    simpa using abs_real_inner_le_norm ξ.val e.val
  unfold weightedGram originalGram
  simp_rw [Polar.cartComponent_gram_chartMap hm e]
  rw [weighted_modeGram]
  exact Polar.grad_square_bound hm w.property.1.le hc (pair_frame w ξ) _

theorem global_weightedGram_le {m : ℝ} (hm : 0 < m) (e ξ : Direction) (x : chartDomain) :
    weightedGram hm e ξ x ≤
      1 + Polar.gramPerturbationBound m (cartRadius m x.val) (axial x) := by
  have hG : Continuous (weightedGram hm e ξ) :=
    continuous_finsetSum _ (fun a _ => continuous_finsetSum _ (fun b _ =>
      continuous_const.mul (continuous_originalGram hm e a b)))
  have hR := (contMDiff_radius m).continuous
  have hT := contMDiff_axial.continuous
  refine (Polar.denseRange_chartMap hm).induction_on x (isClosed_le hG
    (show Continuous (fun z : chartDomain =>
      1 + Polar.gramPerturbationBound m (cartRadius m z.val) (axial z)) by
        unfold Polar.gramPerturbationBound; fun_prop)) ?_
  intro w
  rw [Polar.polar_radius hm,axial_eq]
  change _ ≤ 1 + Polar.gramPerturbationBound m (w.val 0)
    (Real.log ‖polarL (Polar.chartMap m w).val‖)
  rw [Polar.axial_chartMap,Real.log_exp]
  exact weightedGram_chart_le hm e ξ w

theorem small_ball_weightedGram_le {m : ℝ} (hm : 0 < m) (hm₁ : m ≤ 1 / 4) (e ξ : Direction)
    {x : chartDomain} (hx : x ∈ riemannianBallOf (metric m hm) (boltLine e 0) (1 / 4)) :
    weightedGram hm e ξ x ≤ (1+2*m)^2 := by
  obtain ⟨hR,hT⟩ := ball_subset_cylinder hm hm₁ e hx
  rw [radius_ofCartesian] at hR
  rw [← axial_eq] at hT
  have hRs := (sq_le_sq₀ (cartRadius_pos hm _).le (by norm_num)).mpr hR
  have hTs := (sq_le_sq₀ (abs_nonneg _) (by norm_num)).mpr hT
  rw [sq_abs] at hTs
  apply (global_weightedGram_le hm e ξ x).trans
  unfold Polar.gramPerturbationBound
  nlinarith only [mul_le_mul_of_nonneg_left hR hm.le,
    mul_le_mul_of_nonneg_left (add_le_add hRs hTs) (sq_nonneg m),hm,sq_nonneg m]

end DifferentialGeometry.Schwarzschild
