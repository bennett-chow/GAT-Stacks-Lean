/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Calculus.MixedJetCommutation
import RicciFlow.Analysis.Calculus.LocalJetProductBounds

/-! # Uniform rectangular mixed-jet bounds for scalar products -/
set_option autoImplicit false
noncomputable section
open Set Filter
open scoped ContDiff Topology
namespace RicciFlow.Analysis.Calculus
open DifferentialGeometry.Analysis
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Actual mixed jets of a scalar product have an explicit binomial bound.
The two input rectangles are pointwise bounds through the displayed time
and spatial orders; no mixed jet of the product is assumed. -/
theorem norm_mixed_jet_mul_le
    {J : Set ℝ} {U : Set E} (hJ : UniqueDiffOn ℝ J) (hU : IsOpen U)
    {f g : ℝ → E → ℝ}
    (hf : ContDiffOn ℝ ∞ (Function.uncurry f) (J ×ˢ U))
    (hg : ContDiffOn ℝ ∞ (Function.uncurry g) (J ×ˢ U))
    {t : ℝ} (ht : t ∈ J) {x : E} (hx : x ∈ U) (k m : ℕ)
    {P Q : ℝ} (hP : 0 ≤ P)
    (hfp : ∀ i ≤ k, ∀ j ≤ m,
      ‖iteratedFDeriv ℝ j (fun y => iteratedDerivWithin i (fun s => f s y) J t) x‖ ≤ P)
    (hgq : ∀ i ≤ k, ∀ j ≤ m,
      ‖iteratedFDeriv ℝ j (fun y => iteratedDerivWithin i (fun s => g s y) J t) x‖ ≤ Q) :
    ‖iteratedFDeriv ℝ m
      (fun y => iteratedDerivWithin k (fun s => f s y * g s y) J t) x‖ ≤
      2 ^ (k + m) * P * Q := by
  let F (i : ℕ) : E → ℝ := fun y => iteratedDerivWithin i (fun s => f s y) J t
  let G (i : ℕ) : E → ℝ := fun y => iteratedDerivWithin i (fun s => g s y) J t
  let H (i : ℕ) : E → ℝ := fun y => F i y * G (k - i) y
  have hF (i : ℕ) : ContDiffOn ℝ ∞ (F i) U :=
    (time_iteratedDerivWithin_contDiffOn hJ hU hf i).comp
      (contDiff_const.prodMk contDiff_id).contDiffOn (fun y hy => ⟨ht, hy⟩)
  have hG (i : ℕ) : ContDiffOn ℝ ∞ (G i) U :=
    (time_iteratedDerivWithin_contDiffOn hJ hU hg i).comp
      (contDiff_const.prodMk contDiff_id).contDiffOn (fun y hy => ⟨ht, hy⟩)
  have hH (i : ℕ) : ContDiffOn ℝ ∞ (H i) U := (hF i).mul (hG (k - i))
  have he : (fun y => iteratedDerivWithin k (fun s => f s y * g s y) J t) =ᶠ[𝓝 x]
      (fun y => ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * H i y) := by
    filter_upwards [hU.mem_nhds hx] with y hy
    have hft : ContDiffOn ℝ ∞ (fun s => f s y) J :=
      hf.comp (contDiff_id.prodMk contDiff_const).contDiffOn (fun s hs => ⟨hs, hy⟩)
    have hgt : ContDiffOn ℝ ∞ (fun s => g s y) J :=
      hg.comp (contDiff_id.prodMk contDiff_const).contDiffOn (fun s hs => ⟨hs, hy⟩)
    simpa only [Pi.mul_def, H, F, G, mul_assoc] using
      iteratedDerivWithin_mul ht hJ ((hft t ht).of_le (by simp))
        ((hgt t ht).of_le (by simp))
  rw [(he.iteratedFDeriv (𝕜 := ℝ) m).self_of_nhds]
  rw [iteratedFDeriv_fun_sum_apply (fun i _ =>
    ((contDiffOn_const.mul (hH i)).contDiffAt (hU.mem_nhds hx)).of_le (by simp))]
  have hb (i : ℕ) (hi : i ∈ Finset.range (k + 1)) :
      ‖iteratedFDeriv ℝ m (fun y => (k.choose i : ℝ) * H i y) x‖ ≤
        (k.choose i : ℝ) * (2 ^ m * P * Q) := by
    have hmul := norm_iteratedFDeriv_mul_le_of_jet_bounds hU hx m
      ((hF i).of_le (by simp)) ((hG (k - i)).of_le (by simp)) hP
      (hfp i (by simpa only [Finset.mem_range, Nat.lt_succ_iff] using hi))
      (hgq (k - i) (Nat.sub_le _ _))
    have heq : iteratedFDeriv ℝ m (fun y => (k.choose i : ℝ) * H i y) x =
        (k.choose i : ℝ) • iteratedFDeriv ℝ m (H i) x :=
      by simpa only [Pi.smul_def, smul_eq_mul] using
        (iteratedFDeriv_const_smul_apply
          (((hH i).contDiffAt (hU.mem_nhds hx)).of_le (show (m : ℕ∞ω) ≤ ∞ by simp))
          (a := (k.choose i : ℝ)))
    rw [heq, norm_smul, Real.norm_of_nonneg (Nat.cast_nonneg _)]
    exact mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg _)
  calc
    _ ≤ ∑ i ∈ Finset.range (k + 1),
        ‖iteratedFDeriv ℝ m (fun y => (k.choose i : ℝ) * H i y) x‖ := norm_sum_le _ _
    _ ≤ ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * (2 ^ m * P * Q) :=
      Finset.sum_le_sum hb
    _ = 2 ^ k * (2 ^ m * P * Q) := by
      rw [← Finset.sum_mul]
      congr 1
      exact_mod_cast Nat.sum_range_choose k
    _ = _ := by rw [pow_add]; ring

end RicciFlow.Analysis.Calculus
