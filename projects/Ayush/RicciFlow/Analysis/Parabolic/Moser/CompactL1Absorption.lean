/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import DifferentialGeometry.Analysis.HoleFilling
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Measure.Typeclasses.Finite

/-! # L2-to-L1 absorption for actual compact-cylinder integrals -/
noncomputable section
open Set MeasureTheory
namespace RicciFlow.Analysis.Parabolic

/-- L2 estimates between actual subsets of one compact set yield an L1
pointwise estimate by absorption. Boundedness and all integral comparisons are
proved from continuity on the compact set; the ambient measure may be infinite.
The nested-set L2 costs are bounded by D times H to the step index. -/
theorem compact_l2_to_l1_absorption
    {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] [T2Space X]
    {μ : Measure X} [IsFiniteMeasureOnCompacts μ]
    {K : Set X} (hK : IsCompact K) {f : X → ℝ} (hf : ContinuousOn f K)
    (hfn : ∀ x ∈ K, 0 ≤ f x) {Q : ℕ → Set X}
    (hQ : ∀ k, MeasurableSet (Q k)) (hQK : ∀ k, Q k ⊆ K)
    {D H N : ℝ} (hD : 0 ≤ D) (hH : 1 ≤ H) (hN : 0 < N)
    (hstep : ∀ k, ∀ x ∈ Q k, f x ≤ D * H ^ k *
      ((∫ y in Q (k + 1), f y ^ 2 ∂μ) / N) ^ (1 / 2 : ℝ)) :
    ∀ x ∈ Q 0, f x ≤ D ^ 2 * H ^ 2 * ((∫ y in K, f y ∂μ) / N) := by
  let F := fun k => sSup (insert 0 (f '' Q k))
  have hbK : BddAbove (insert 0 (f '' K)) := (hK.image_of_continuousOn hf).bddAbove.insert 0
  have hsub (k : ℕ) : insert 0 (f '' Q k) ⊆ insert 0 (f '' K) :=
    insert_subset_insert (image_mono (hQK k))
  have hb (k : ℕ) : BddAbove (insert 0 (f '' Q k)) := hbK.mono (hsub k)
  have hF (k : ℕ) : 0 ≤ F k := le_csSup (hb k) (mem_insert _ _)
  have hle (k : ℕ) (x : X) (hx : x ∈ Q k) : f x ≤ F k :=
    le_csSup (hb k) (mem_insert_of_mem _ (mem_image_of_mem f hx))
  have hFb : BddAbove (range F) := by
    refine ⟨sSup (insert 0 (f '' K)), ?_⟩
    rintro _ ⟨k, rfl⟩
    exact csSup_le_csSup hbK (insert_nonempty _ _) (hsub k)
  have hi : IntegrableOn f K μ := hf.integrableOn_compact hK
  have hi2 : IntegrableOn (fun x => f x ^ 2) K μ := (hf.pow 2).integrableOn_compact hK
  let J := (∫ x in K, f x ∂μ) / N
  have hJ : 0 ≤ J := div_nonneg (setIntegral_nonneg hK.measurableSet hfn) hN.le
  have hmass (k : ℕ) : (∫ x in Q (k + 1), f x ^ 2 ∂μ) / N ≤ F (k + 1) * J := by
    have hm : (∫ x in Q (k + 1), f x ^ 2 ∂μ) ≤ F (k + 1) * ∫ x in K, f x ∂μ := by
      calc
        _ ≤ ∫ x in Q (k + 1), F (k + 1) * f x ∂μ :=
          setIntegral_mono_on (hi2.mono_set (hQK (k + 1)))
            ((hi.mono_set (hQK (k + 1))).const_mul _) (hQ (k + 1))
            (fun x hx => by nlinarith [hle (k + 1) x hx, hfn x (hQK (k + 1) hx)])
        _ = F (k + 1) * ∫ x in Q (k + 1), f x ∂μ := integral_const_mul _ _
        _ ≤ _ := mul_le_mul_of_nonneg_left
          (setIntegral_mono_set hi (by
            filter_upwards [ae_restrict_mem hK.measurableSet] with x hx
            exact hfn x hx) (Filter.Eventually.of_forall (hQK (k + 1)))) (hF (k + 1))
    simpa only [J, mul_div_assoc] using div_le_div_of_nonneg_right hm hN.le
  have hFstep (k : ℕ) : F k ≤ (D * H ^ k * J ^ (1 / 2 : ℝ)) * F (k + 1) ^ (1 / 2 : ℝ) := by
    apply csSup_le (insert_nonempty _ _)
    intro z hz
    rcases hz with rfl | ⟨x, hx, rfl⟩
    · exact mul_nonneg
        (mul_nonneg (mul_nonneg hD (pow_nonneg (zero_le_one.trans hH) k))
          (Real.rpow_nonneg hJ _)) (Real.rpow_nonneg (hF (k + 1)) _)
    calc
      _ ≤ D * H ^ k * ((∫ y in Q (k + 1), f y ^ 2 ∂μ) / N) ^ (1 / 2 : ℝ) := hstep k x hx
      _ ≤ D * H ^ k * (F (k + 1) * J) ^ (1 / 2 : ℝ) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow
          (div_nonneg (integral_nonneg (fun y => sq_nonneg (f y))) hN.le)
          (hmass k) (by norm_num)) (mul_nonneg hD (pow_nonneg (zero_le_one.trans hH) k))
      _ = _ := by rw [Real.mul_rpow (hF (k + 1)) hJ]; ring
  let θ := (2 * H ^ 2)⁻¹
  have hHpos : 0 < H := zero_lt_one.trans_le hH
  have hθ : 0 < θ := by dsimp [θ]; positivity
  have hθH : θ * H ^ 2 = (1 / 2 : ℝ) := by dsimp [θ]; field_simp
  have hyoung (k : ℕ) :
      (1 / 2 : ℝ) * ((D * H ^ k * J ^ (1 / 2 : ℝ)) *
        ((1 / 2 : ℝ) / θ) ^ (1 / 2 : ℝ)) ^ (1 / (1 / 2 : ℝ)) =
      (D ^ 2 * J / (4 * θ)) * (H ^ 2) ^ k := by
    norm_num only [one_div_div, div_one, Real.rpow_two]
    rw [mul_pow, mul_pow, mul_pow,
      ← Real.rpow_natCast (J ^ (1 / 2 : ℝ)) 2, ← Real.rpow_mul hJ,
      ← Real.rpow_natCast (((1 / 2 : ℝ) / θ) ^ (1 / 2 : ℝ)) 2,
      ← Real.rpow_mul (div_nonneg (by norm_num) hθ.le)]
    norm_num
    rw [← pow_mul, Nat.mul_comm k 2, pow_mul]
    ring
  have hbound := DifferentialGeometry.Analysis.weighted_geometric_hole_filling hFb hF
    (fun k => mul_nonneg (mul_nonneg hD (pow_nonneg hHpos.le k)) (Real.rpow_nonneg hJ _))
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num) hθ (one_le_pow₀ hH) (by positivity : 0 ≤ D ^ 2 * J / (4 * θ))
    (by rw [hθH]; norm_num) (fun k => (hyoung k).le) hFstep
  intro x hx
  apply (hle 0 x hx).trans
  convert hbound using 1
  rw [hθH]
  dsimp [θ, J]
  field_simp
  ring

end RicciFlow.Analysis.Parabolic
