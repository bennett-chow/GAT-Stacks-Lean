import Continuation.DiracFirstJetImage.MatrixFirstJetBound

/-! Literal fixed-donor second coefficient bound from SecondMatrixProduct.
Source 1e3d52bee7b706c1837b2b17510d2269b178a252; only imports/header changed.
No donor resource option is retained. -/
noncomputable section
namespace IndexTheory.Index.SecondMatrixProduct
open MeasureTheory Set
open scoped Topology ContDiff
variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- A fixed smooth compact matrix has one uniform bound for its value, both
first directional derivatives and its ordered second directional derivative. -/
theorem exists_secondJet_bound (B : E → F →L[ℝ] G)
    (hB : ContDiff ℝ ∞ B) (hBc : HasCompactSupport B) (v w : E) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x, ‖B x‖ ≤ K ∧ ‖fderiv ℝ B x v‖ ≤ K ∧
      ‖fderiv ℝ B x w‖ ≤ K ∧ ‖fderiv ℝ (fun z => fderiv ℝ B z v) x w‖ ≤ K := by
  obtain ⟨K₀,hK₀,h₀⟩ := ZeroOrderH1.exists_matrix_firstJet_bound B hB hBc w
  have hdB : ContDiff ℝ ∞ (fun z => fderiv ℝ B z v) :=
    (hB.contDiff_fderiv_apply (by simp)).comp (contDiff_id.prodMk contDiff_const)
  obtain ⟨K₁,hK₁,h₁⟩ := ZeroOrderH1.exists_matrix_firstJet_bound
    (fun z => fderiv ℝ B z v) hdB (hBc.fderiv_apply ℝ v) w
  refine ⟨K₀+K₁,add_nonneg hK₀ hK₁,fun x => ?_⟩
  exact ⟨(h₀ x).1.trans (le_add_of_nonneg_right hK₁),
    (h₁ x).1.trans (le_add_of_nonneg_left hK₀),
    (h₀ x).2.trans (le_add_of_nonneg_right hK₁),
    (h₁ x).2.trans (le_add_of_nonneg_left hK₀)⟩

end IndexTheory.Index.SecondMatrixProduct
