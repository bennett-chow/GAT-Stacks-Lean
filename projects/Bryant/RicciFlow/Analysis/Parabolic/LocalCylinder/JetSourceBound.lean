/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Parabolic.LocalCylinder.JetSource
import RicciFlow.Analysis.Calculus.CoordinateJetDerivativeNorm
import RicciFlow.Analysis.Calculus.LocalJetProductBounds

/-! # Quantitative actual recursive sources from coefficient jet bounds -/
set_option autoImplicit false
noncomputable section
open Set
open scoped ContDiff
namespace RicciFlow.Analysis.Parabolic.LocalCylinder
open RicciFlow.Analysis.Calculus
variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype ι]

/-- A dimension-and-order constant for the actual recursive source. -/
def jetSourceCoefficient (n : ℕ) (K : ℝ) : ℕ → ℕ → ℝ
  | 0, m => 2 ^ m * K
  | k + 1, m => jetSourceCoefficient n K k (m + 1) + ((n : ℝ) ^ 2 + 1) * 2 ^ m * K

/-- The explicit source coefficient is nonnegative for a nonnegative
coefficient bound, at every pair of derivative orders. -/
theorem jetSourceCoefficient_nonneg (n k m : ℕ) {K : ℝ} (hK : 0 ≤ K) :
    0 ≤ jetSourceCoefficient n K k m := by
  induction k generalizing m with
  | zero => exact mul_nonneg (by positivity) hK
  | succ k ih =>
    exact add_nonneg (ih (m + 1)) (by positivity)

/-- Bounds on the actual coefficient jets through k+m and scalar jets
through k+m+1 control the m-th derivative of the actual k-th source.
The explicit constant depends only on dimension, orders and the coefficient
bound. The pointwise scalar-jet bound is explicit; no uniform solution
estimate or source bound is assumed. -/
theorem norm_iteratedFDeriv_coordinateJetSource_le
    {U : Set E} (hU : IsOpen U) (e : OrthonormalBasis ι ℝ E)
    (A : E → Matrix ι ι ℝ) (drift : E → E) (c u : E → ℝ)
    (hA : ∀ i j, ContDiffOn ℝ ∞ (fun y => A y i j) U)
    (hB : ContDiffOn ℝ ∞ drift U) (hc : ContDiffOn ℝ ∞ c U)
    (hu : ContDiffOn ℝ ∞ u U) {x : E} (hx : x ∈ U)
    (k m : ℕ) (v : Fin k → ι) {K S : ℝ} (hK : 0 ≤ K) (hS : 0 ≤ S)
    (hAK : ∀ j ≤ k + m, ∀ i l, ‖iteratedFDeriv ℝ j (fun y => A y i l) x‖ ≤ K)
    (hBK : ∀ j ≤ k + m, ‖iteratedFDeriv ℝ j drift x‖ ≤ K)
    (hcK : ∀ j ≤ k + m, ‖iteratedFDeriv ℝ j c x‖ ≤ K)
    (huS : ∀ j ≤ k + m + 1, ‖iteratedFDeriv ℝ j u x‖ ≤ S) :
    ‖iteratedFDeriv ℝ m (coordinateJetSource e A drift c u k v) x‖ ≤
      jetSourceCoefficient (Fintype.card ι) K k m * S := by
  have hjet (j : ℕ) (w : Fin j → ι) :
      ContDiffOn ℝ ∞ (coordinateJetComponent e j u w) U := by
    have hh : ContDiffOn ℝ ∞ (fun p : ℝ × E => u p.2) (univ ×ˢ U) :=
      hu.comp contDiff_snd.contDiffOn (fun p hp => hp.2)
    have hd := DifferentialGeometry.Analysis.spatial_iteratedFDeriv_contDiffOn
      (G := fun (_ : ℝ) y => u y) hU hh j
    let L : (E [×j]→L[ℝ] ℝ) →L[ℝ] ℝ :=
      (ContinuousLinearMap.id ℝ (E [×j]→L[ℝ] ℝ)).flipMultilinear (fun i => e (w i))
    exact (L.contDiff.comp_contDiffOn hd).comp
      (contDiff_const.prodMk contDiff_id).contDiffOn (fun y hy => ⟨mem_univ 0, hy⟩)
  induction k generalizing m with
  | zero =>
    exact norm_iteratedFDeriv_mul_le_of_jet_bounds hU hx m
      (hc.of_le (by simp)) (hu.of_le (by simp)) hK
      (fun j hj => hcK j (by omega)) (fun j hj => huS j (by omega))
  | succ k ih =>
    let f := coordinateJetComponent e k u (Fin.tail v)
    let src := coordinateJetSource e A drift c u k (Fin.tail v)
    let p : E → ℝ := fun y => fderiv ℝ src y (e (v 0))
    let q (i j : ι) : E → ℝ := fun y =>
      fderiv ℝ (fun z => A z i j) y (e (v 0)) *
        fderiv ℝ (fderiv ℝ f) y (e i) (e j)
    let qsum : E → ℝ := fun y => ∑ i, ∑ j, q i j y
    let r : E → ℝ := fun y => fderiv ℝ f y (fderiv ℝ drift y (e (v 0)))
    have hf : ContDiffOn ℝ ∞ f U := hjet k (Fin.tail v)
    have hdf := hf.fderiv_of_isOpen hU (m := ∞) (by simp)
    have hddf := hdf.fderiv_of_isOpen hU (m := ∞) (by simp)
    have hsrc : ContDiffOn ℝ ∞ src U :=
      contDiffOn_coordinateJetSource hU e A drift c u hA hB hc hu k (Fin.tail v)
    have hp : ContDiffOn ℝ ∞ p U :=
      (hsrc.fderiv_of_isOpen hU (m := ∞) (by simp)).clm_apply contDiffOn_const
    have hq (i j : ι) : ContDiffOn ℝ ∞ (q i j) U :=
      (((hA i j).fderiv_of_isOpen hU (m := ∞) (by simp)).clm_apply contDiffOn_const).mul
        ((hddf.clm_apply contDiffOn_const).clm_apply contDiffOn_const)
    have hqsum : ContDiffOn ℝ ∞ qsum U :=
      ContDiffOn.sum (fun i _ => ContDiffOn.sum (fun j _ => hq i j))
    have hr : ContDiffOn ℝ ∞ r U :=
      hdf.clm_apply ((hB.fderiv_of_isOpen hU (m := ∞) (by simp)).clm_apply contDiffOn_const)
    have hfb (j : ℕ) (hj : j + k ≤ k + 1 + m + 1) :
        ‖iteratedFDeriv ℝ j f x‖ ≤ S :=
      (norm_iteratedFDeriv_coordinateJetComponent_le e j k
        ((hu.contDiffAt (hU.mem_nhds hx)).of_le (by simp)) (Fin.tail v)).trans
          (huS (j + k) hj)
    have hpb : ‖iteratedFDeriv ℝ m p x‖ ≤
        jetSourceCoefficient (Fintype.card ι) K k (m + 1) * S := by
      have hp' := norm_iteratedFDeriv_directional_le m
        ((hsrc.contDiffAt (hU.mem_nhds hx)).of_le (by simp)) (e (v 0))
      simp only [e.norm_eq_one, one_mul] at hp'
      exact hp'.trans (ih (m + 1) (Fin.tail v)
        (fun j hj => hAK j (by omega)) (fun j hj => hBK j (by omega))
        (fun j hj => hcK j (by omega)) (fun j hj => huS j (by omega)))
    have hqb (i l : ι) : ‖iteratedFDeriv ℝ m (q i l) x‖ ≤ 2 ^ m * K * S := by
      apply norm_iteratedFDeriv_mul_le_of_jet_bounds hU hx m
        ((((hA i l).fderiv_of_isOpen hU (m := ∞) (by simp)).clm_apply
          contDiffOn_const).of_le (by simp))
        (((hddf.clm_apply contDiffOn_const).clm_apply contDiffOn_const).of_le (by simp)) hK
      · intro j hj
        have h := norm_iteratedFDeriv_directional_le j
          (((hA i l).contDiffAt (hU.mem_nhds hx)).of_le (by simp)) (e (v 0))
        simp only [e.norm_eq_one, one_mul] at h
        exact h.trans (hAK (j + 1) (by omega) i l)
      · intro j hj
        have h₁ := norm_iteratedFDeriv_clm_apply_const
          ((hddf.contDiffAt (hU.mem_nhds hx)).clm_apply
            (contDiffAt_const (c := e i))) (c := e l) (n := j) (by simp)
        have h₂ := norm_iteratedFDeriv_clm_apply_const
          (hddf.contDiffAt (hU.mem_nhds hx)) (c := e i) (n := j) (by simp)
        simp only [e.norm_eq_one, one_mul] at h₁ h₂
        have h := h₁.trans h₂
        simp only [norm_iteratedFDeriv_fderiv] at h
        exact h.trans (hfb (j + 1 + 1) (by omega))
    have hqsb : ‖iteratedFDeriv ℝ m qsum x‖ ≤
        (Fintype.card ι : ℝ) ^ 2 * (2 ^ m * K * S) := by
      have he : iteratedFDeriv ℝ m qsum x =
          ∑ i, ∑ j, iteratedFDeriv ℝ m (q i j) x := by
        rw [show qsum = fun y => ∑ i, ∑ j, q i j y from rfl]
        rw [iteratedFDeriv_fun_sum_apply (fun i _ =>
          ((ContDiffOn.sum (fun j _ => hq i j)).contDiffAt (hU.mem_nhds hx)).of_le (by simp))]
        apply Finset.sum_congr rfl
        intro i hi
        exact iteratedFDeriv_fun_sum_apply (fun j _ =>
          ((hq i j).contDiffAt (hU.mem_nhds hx)).of_le (by simp))
      rw [he]
      calc
        _ ≤ ∑ i, ∑ j, ‖iteratedFDeriv ℝ m (q i j) x‖ :=
          (norm_sum_le _ _).trans (Finset.sum_le_sum (fun i _ => norm_sum_le _ _))
        _ ≤ ∑ i : ι, ∑ j : ι, (2 ^ m * K * S) :=
          Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => hqb i j))
        _ = _ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
    have hrb : ‖iteratedFDeriv ℝ m r x‖ ≤ 2 ^ m * S * K := by
      apply norm_iteratedFDeriv_clm_apply_le_of_jet_bounds hU hx m
        (hdf.of_le (by simp))
        (((hB.fderiv_of_isOpen hU (m := ∞) (by simp)).clm_apply
          contDiffOn_const).of_le (by simp)) hS
      · intro j hj
        rw [norm_iteratedFDeriv_fderiv]
        exact hfb (j + 1) (by omega)
      · intro j hj
        have h := norm_iteratedFDeriv_directional_le j
          ((hB.contDiffAt (hU.mem_nhds hx)).of_le (by simp)) (e (v 0))
        simp only [e.norm_eq_one, one_mul] at h
        exact h.trans (hBK (j + 1) (by omega))
    change ‖iteratedFDeriv ℝ m (fun y => p y + qsum y + r y) x‖ ≤ _
    rw [fun_iteratedFDeriv_add_apply
      (((hp.add hqsum).contDiffAt (hU.mem_nhds hx)).of_le (by simp))
      ((hr.contDiffAt (hU.mem_nhds hx)).of_le (by simp)),
      fun_iteratedFDeriv_add_apply
        ((hp.contDiffAt (hU.mem_nhds hx)).of_le (by simp))
        ((hqsum.contDiffAt (hU.mem_nhds hx)).of_le (by simp))]
    have ht : ‖iteratedFDeriv ℝ m p x + iteratedFDeriv ℝ m qsum x +
        iteratedFDeriv ℝ m r x‖ ≤ ‖iteratedFDeriv ℝ m p x‖ +
          ‖iteratedFDeriv ℝ m qsum x‖ + ‖iteratedFDeriv ℝ m r x‖ :=
      (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    have ht' := ht.trans (add_le_add (add_le_add hpb hqsb) hrb)
    exact ht'.trans_eq (by dsimp [jetSourceCoefficient]; ring)

end RicciFlow.Analysis.Parabolic.LocalCylinder
