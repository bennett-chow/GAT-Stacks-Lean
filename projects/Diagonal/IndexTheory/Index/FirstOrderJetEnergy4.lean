import IndexTheory.Index.OrderedWordNorm
import IndexTheory.Index.SpinorConnectionH1Bound4
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3000000
namespace IndexTheory.Index.FirstOrderJetEnergy4
open Set MeasureTheory OrderedWordNorm Spin4.ConnectionH1Comparison4
open DifferentialGeometry.Analysis.Sobolev.Euclidean
open scoped ContDiff ENNReal
variable {d : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
local notation "E" => EuclideanSpace ℝ (Fin d)

/-- The genuine finite count of all order-zero and order-one coordinate words. -/
def wordCount (d : ℕ) : ℝ := ∑ j ∈ Finset.range 2, (Fintype.card (Fin j → Fin d) : ℝ)

theorem wordCount_nonneg (d : ℕ) : 0 ≤ wordCount d :=
  Finset.sum_nonneg (fun _ _ => Nat.cast_nonneg _)

omit [NormedSpace ℝ F] in
/-- A squared integral bound gives the original L2 seminorm bound. -/
theorem eLpNorm_le_of_integral_sq {f : E → F} (hf : MemLp f 2 volume)
    {N : ℝ} (hN : 0 ≤ N) (hbound : (∫ x, ‖f x‖^2) ≤ N ^ 2) :
    eLpNorm f 2 volume ≤ ENNReal.ofReal N := by
  rw [← ENNReal.ofReal_toReal hf.eLpNorm_ne_top]
  apply ENNReal.ofReal_le_ofReal
  rw [toReal_eLpNorm_two_eq_sqrt_integral_norm_sq hf]
  have hi : 0 ≤ ∫ x, ‖f x‖^2 := integral_nonneg (fun _ => sq_nonneg _)
  nlinarith [Real.sq_sqrt hi,Real.sqrt_nonneg (∫ x, ‖f x‖^2)]

/-- Compact smooth coordinate energy controls the actual finite first-order
jet sum. Every derivative integrability assertion is produced internally. -/
theorem orderedJetNorm_one_le {f : E → F} (hf : ContDiff ℝ ∞ f)
    (hc : HasCompactSupport f) {N : ℝ} (hN : 0 ≤ N)
    (hbound : (∫ x, ‖f x‖^2) +
      (∫ x, ∑ k : Fin d, ‖fderiv ℝ f x (EuclideanSpace.single k 1)‖^2) ≤ N ^ 2) :
    orderedJetNorm 1 f ≤ ENNReal.ofReal (wordCount d * N) := by
  have hi0 : 0 ≤ ∫ x, ‖f x‖^2 := integral_nonneg (fun _ => sq_nonneg _)
  have hi1 : 0 ≤ ∫ x, ∑ k : Fin d, ‖fderiv ℝ f x (EuclideanSpace.single k 1)‖^2 :=
    integral_nonneg (fun _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _))
  have hmem0 : MemLp f 2 volume := hf.continuous.memLp_of_hasCompactSupport hc
  have hmem (k : Fin d) : MemLp (fun x => fderiv ℝ f x (EuclideanSpace.single k 1)) 2 volume :=
    ((hf.continuous_fderiv (by simp)).clm_apply continuous_const).memLp_of_hasCompactSupport
      (hc.fderiv_apply ℝ (EuclideanSpace.single k 1))
  have hint (k : Fin d) : Integrable (fun x => ‖fderiv ℝ f x (EuclideanSpace.single k 1)‖^2) volume :=
    (hmem k).norm.integrable_sq
  have hsumint : Integrable (fun x => ∑ k : Fin d, ‖fderiv ℝ f x (EuclideanSpace.single k 1)‖^2) volume :=
    integrable_finsetSum _ (fun k _ => hint k)
  have hder (k : Fin d) : eLpNorm (fun x => fderiv ℝ f x (EuclideanSpace.single k 1)) 2 volume ≤
      ENNReal.ofReal N := by
    apply eLpNorm_le_of_integral_sq (hmem k) hN
    have hs : (∫ x, ‖fderiv ℝ f x (EuclideanSpace.single k 1)‖^2) ≤
        ∫ x, ∑ l : Fin d, ‖fderiv ℝ f x (EuclideanSpace.single l 1)‖^2 :=
      integral_mono (hint k) hsumint (fun x => Finset.single_le_sum (f := fun l : Fin d => ‖fderiv ℝ f x (EuclideanSpace.single l 1)‖^2) (fun _ _ => sq_nonneg _) (Finset.mem_univ k))
    linarith
  have hword : ∀ j ∈ Finset.range 2, ∀ α : Fin j → Fin d,
      eLpNorm (orderedPartial j α f) 2 volume ≤ ENNReal.ofReal N := by
    intro j hj α
    have hj' : j=0 ∨ j=1 := by have := Finset.mem_range.mp hj; omega
    rcases hj' with rfl|rfl
    · exact eLpNorm_le_of_integral_sq hmem0 hN (by linarith)
    · exact hder (α 0)
  calc
    _ ≤ ∑ j ∈ Finset.range 2, ∑ α : Fin j → Fin d, ENNReal.ofReal N := by
      apply Finset.sum_le_sum
      intro j hj
      exact Finset.sum_le_sum (fun α _ => hword j hj α)
    _ = (∑ j ∈ Finset.range 2, (Fintype.card (Fin j → Fin d) : ℝ≥0∞)) * ENNReal.ofReal N := by
      simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Finset.sum_mul]
    _ = _ := by
      rw [ENNReal.ofReal_mul (wordCount_nonneg d),wordCount,
        ENNReal.ofReal_sum_of_nonneg (fun _ _ => Nat.cast_nonneg _)]
      simp only [ENNReal.ofReal_natCast]

/-- Each genuine scalar coordinate's order-one weak Sobolev norm is bounded
by the same vector energy, via the literal pinned weak derivative definition. -/
theorem weakSobolev_one_le (L : F →L[ℝ] ℝ) {f : E → F} (hf : ContDiff ℝ ∞ f)
    (hc : HasCompactSupport f) {N : ℝ} (hN : 0 ≤ N)
    (hbound : (∫ x, ‖f x‖^2) +
      (∫ x, ∑ k : Fin d, ‖fderiv ℝ f x (EuclideanSpace.single k 1)‖^2) ≤ N ^ 2) :
    MemWkp 1 2 (fun x => L (f x)) univ ∧
    iteratedWeakSobolevNorm 1 2 (fun x => L (f x)) univ ≤
      ENNReal.ofReal (‖L‖ * wordCount d * N) := by
  have h := weakSobolev_comp_le L 1 hf hc
  refine ⟨h.1,?_⟩
  calc
    _ ≤ ENNReal.ofReal ‖L‖ * ENNReal.ofReal (wordCount d * N) :=
      h.2.trans (mul_le_mul_right (orderedJetNorm_one_le hf hc hN hbound) _)
    _ = _ := by rw [← ENNReal.ofReal_mul (norm_nonneg L)]; congr 1;ring

end IndexTheory.Index.FirstOrderJetEnergy4
#print axioms IndexTheory.Index.FirstOrderJetEnergy4.weakSobolev_one_le
#lint- only unusedArguments simpNF synTaut
