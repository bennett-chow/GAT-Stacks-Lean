import Continuation.DiracFirstJetImage.UniformCorrection

/-! Reverse the already proved actual compact-matrix identity before estimating
the output derivative. This is scalar estimate assembly, not a new geometric operator. -/
noncomputable section
namespace Smoothability.DiracH2Upper
open MeasureTheory Set
open scoped ContDiff Topology
variable {n : ℕ} {S F G : Type*}
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
local notation "E" => EuclideanSpace ℝ (Fin n)

/-- A genuine identity `p = f + B u` and proved input bounds control `df`.
The compact correction's first derivative needs only `u` and `du`. -/
theorem exists_derivative_upper_of_matrix_identity_bound
    (B : E → F →L[ℝ] G) (hB : ContDiff ℝ ∞ B) (hBc : HasCompactSupport B)
    (v : E) (u : S → E → F) (p f : S → E → G)
    (hu : ∀ s, ContDiff ℝ ∞ (u s)) (huc : ∀ s, HasCompactSupport (u s))
    (hp : ∀ s, ContDiff ℝ ∞ (p s)) (hpc : ∀ s, HasCompactSupport (p s))
    (hf : ∀ s, p s = fun y => f s y + B y (u s y))
    (N : S → ℝ) (hN : ∀ s, 0 ≤ N s)
    (hvalue : ∃ C : ℝ, 0 ≤ C ∧ ∀ s, (eLpNorm (u s) 2 volume).toReal ≤ C * N s)
    (hdu : ∃ C : ℝ, 0 ≤ C ∧ ∀ s,
      (eLpNorm (fun y => fderiv ℝ (u s) y v) 2 volume).toReal ≤ C * N s)
    (hdp : ∃ C : ℝ, 0 ≤ C ∧ ∀ s,
      (eLpNorm (fun y => fderiv ℝ (p s) y v) 2 volume).toReal ≤ C * N s) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s,
      (eLpNorm (fun y => fderiv ℝ (f s) y v) 2 volume).toReal ≤ C * N s := by
  have hreverse : ∀ s, f s = fun y => p s y + (-B) y (u s y) := by
    intro s
    funext y
    change f s y = p s y + -(B y (u s y))
    rw [congrFun (hf s) y]
    simp only [add_neg_cancel_right]
  obtain ⟨C, hC, h⟩ := Smoothability.DiracFirstJetImage.exists_derivative_correction_bound
    (-B) hB.neg hBc.neg v u p f hu huc hp hpc hreverse N N hN hN hvalue hdu hdp
  refine ⟨2 * C, mul_nonneg (by norm_num) hC, ?_⟩
  intro s
  exact (h s).trans_eq (by ring)

end Smoothability.DiracH2Upper
