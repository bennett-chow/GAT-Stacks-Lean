import Continuation.DiracH3Evaluation.SupportedMorrey
import Continuation.DiracH3Evaluation.EuclideanL8

/-! Uniform pointwise bounds from actual third operator derivatives on fixed support. -/
noncomputable section
namespace IndexTheory.Index.UniformSupportedMorrey
open MeasureTheory Set
open scoped ContDiff Topology ENNReal NNReal

/-- In dimension four, the actual gradient has an L8 bound from its ordered
second L2 derivatives. Combining that bound with supercritical Morrey gives a
uniform pointwise estimate from genuine third-order data. These are operator-
valued derivatives of the genuine first derivative; identification with an
original bundle's defining coordinates is a separate producer. -/
theorem exists_uniform_sup_le_third_operator_L2
    {d : ℕ} (hd : d = 4)
    (K : Set (EuclideanSpace ℝ (Fin d))) (hK : IsCompact K)
    (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (u : EuclideanSpace ℝ (Fin d) → F),
      ContDiff ℝ ∞ u → tsupport u ⊆ K →
      ∃ hthird : ∀ i j : Fin d, MemLp
        (fun x => fderiv ℝ
          (fun y => fderiv ℝ (fderiv ℝ u) y (EuclideanSpace.single i (1 : ℝ)))
          x (EuclideanSpace.single j (1 : ℝ))) 2 volume,
        ∀ x, ‖u x‖ ≤ C * ∑ i : Fin d, ∑ j : Fin d, ‖(hthird i j).toLp _‖ := by
  subst d
  let : CompleteSpace F := FiniteDimensional.complete ℝ F
  obtain ⟨C,hC,hMorrey⟩ := exists_uniform_vector_sup_le_gradient_Lp
    (p := 8) (by norm_num) K hK F
  obtain ⟨B,hB,hEight⟩ := EuclideanSobolevEight.exists_uniform_L8_le_ordered_second_L2
    (F := EuclideanSpace ℝ (Fin 4) →L[ℝ] F) rfl K hK
  refine ⟨C * B, mul_nonneg hC hB, ?_⟩
  intro u hu huK
  obtain ⟨hg,hbound⟩ := hMorrey u hu huK
  have hdu : ContDiff ℝ ∞ (fderiv ℝ u) := hu.fderiv_right (by simp)
  have hdK : tsupport (fderiv ℝ u) ⊆ K := (tsupport_fderiv_subset ℝ).trans huK
  obtain ⟨hg8,hthird,hEightBound⟩ := hEight (fderiv ℝ u) hdu hdK
  refine ⟨hthird, fun x => ?_⟩
  have hpoint := hbound x
  have hpoint' : ‖u x‖ ≤ C * ‖hg8.toLp (fderiv ℝ u)‖ := by
    rw [Lp.norm_toLp] at hpoint
    rw [Lp.norm_toLp]
    simpa only [ENNReal.coe_ofNat] using hpoint
  exact hpoint'.trans ((mul_le_mul_of_nonneg_left hEightBound hC).trans_eq
    (mul_assoc _ _ _).symm)

end IndexTheory.Index.UniformSupportedMorrey

