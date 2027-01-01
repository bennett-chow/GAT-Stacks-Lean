import Continuation.DiracFirstJetImage.MatrixFirstJetBound

/-! L2 value control from the same genuine compact-matrix output identity. -/
noncomputable section
namespace Smoothability.DiracH2Upper
open MeasureTheory Set
open IndexTheory.Index.Spin4.DiracChartEstimate4
open scoped ContDiff Topology
variable {n : ℕ} {S F G : Type*}
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
local notation "E" => EuclideanSpace ℝ (Fin n)

/-- The actual value difference needs only the L2 norm of the outer-cutoff input. -/
theorem exists_value_upper_of_matrix_identity_bound
    (B : E → F →L[ℝ] G) (hB : ContDiff ℝ ∞ B) (hBc : HasCompactSupport B)
    (u : S → E → F) (p f : S → E → G)
    (hu : ∀ s, MemLp (u s) 2 volume) (hp : ∀ s, MemLp (p s) 2 volume)
    (hfm : ∀ s, MemLp (f s) 2 volume)
    (hf : ∀ s, p s = fun y => f s y + B y (u s y)) (N : S → ℝ)
    (hvalue : ∃ C : ℝ, 0 ≤ C ∧ ∀ s, (eLpNorm (u s) 2 volume).toReal ≤ C * N s)
    (hpvalue : ∃ C : ℝ, 0 ≤ C ∧ ∀ s, (eLpNorm (p s) 2 volume).toReal ≤ C * N s) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s, (eLpNorm (f s) 2 volume).toReal ≤ C * N s := by
  obtain ⟨K, hK, hKb⟩ := IndexTheory.Index.ZeroOrderH1.exists_matrix_firstJet_bound B hB hBc 0
  obtain ⟨U, hU, huB⟩ := hvalue
  obtain ⟨P, hP, hpB⟩ := hpvalue
  have hL : 0 ≤ 1 + K := add_nonneg zero_le_one hK
  refine ⟨(1 + K) * (P + U), mul_nonneg hL (add_nonneg hP hU), ?_⟩
  intro s
  have h := toReal_eLpNorm_le_of_norm_le_add_sum (B := 1 + K) hL
    (hfm s).aestronglyMeasurable (hp s).norm (fun _ : Unit => (hu s).norm)
    (fun x => by
      have he : f s x = p s x - B x (u s x) := by
        rw [congrFun (hf s) x]
        simp only [add_sub_cancel_right]
      have ht := norm_sub_le (p s x) (B x (u s x))
      have hm := ((B x).le_opNorm (u s x)).trans
        (mul_le_mul_of_nonneg_right (hKb x).1 (norm_nonneg _))
      rw [he]
      simp only [norm_norm, Fintype.sum_unique]
      nlinarith [mul_nonneg hK (norm_nonneg (p s x)), norm_nonneg (u s x)])
  simp only [Fintype.sum_unique, eLpNorm_norm _ (hp s).aestronglyMeasurable,
    eLpNorm_norm _ (hu s).aestronglyMeasurable] at h
  exact h.trans ((mul_le_mul_of_nonneg_left (add_le_add (hpB s) (huB s)) hL).trans_eq
    (by ring))

end Smoothability.DiracH2Upper
