import IndexTheory.Analysis.WhitneyBlockSupertrace

/-! # Norm bounds for the full Whitney form block -/
noncomputable section
namespace IndexTheory.Whitney.FormFibre4
/-- The norm of the full Whitney block is bounded by the sum of its component norms. -/
theorem norm_blockDiag_le {n : ℕ} (K₀ K₁ K₂ K₃ K₄) :
    ‖Whitney.FormFibre4.blockDiag (n := n) K₀ K₁ K₂ K₃ K₄‖ ≤
      ‖K₀‖ + ‖K₁‖ + ‖K₂‖ + ‖K₃‖ + ‖K₄‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  have h0 : ‖v.1‖ ≤ ‖v‖ := norm_fst_le v
  have h1 : ‖v.2.1‖ ≤ ‖v‖ := (norm_fst_le v.2).trans (norm_snd_le v)
  have h2 : ‖v.2.2.1‖ ≤ ‖v‖ := (norm_fst_le v.2.2).trans
    ((norm_snd_le v.2).trans (norm_snd_le v))
  have h3 : ‖v.2.2.2.1‖ ≤ ‖v‖ := (norm_fst_le v.2.2.2).trans
    ((norm_snd_le v.2.2).trans ((norm_snd_le v.2).trans (norm_snd_le v)))
  have h4 : ‖v.2.2.2.2‖ ≤ ‖v‖ := (norm_snd_le v.2.2.2).trans
    ((norm_snd_le v.2.2).trans ((norm_snd_le v.2).trans (norm_snd_le v)))
  change max ‖K₀ v.1‖ (max ‖K₁ v.2.1‖ (max ‖K₂ v.2.2.1‖
    (max ‖K₃ v.2.2.2.1‖ ‖K₄ v.2.2.2.2‖))) ≤ _
  refine max_le ?_ (max_le ?_ (max_le ?_ (max_le ?_ ?_)))
  · exact (K₀.le_opNorm _).trans (mul_le_mul (by linarith [norm_nonneg K₀, norm_nonneg K₁, norm_nonneg K₂, norm_nonneg K₃, norm_nonneg K₄]) h0 (norm_nonneg _) (by positivity))
  · exact (K₁.le_opNorm _).trans (mul_le_mul (by linarith [norm_nonneg K₀, norm_nonneg K₁, norm_nonneg K₂, norm_nonneg K₃, norm_nonneg K₄]) h1 (norm_nonneg _) (by positivity))
  · exact (K₂.le_opNorm _).trans (mul_le_mul (by linarith [norm_nonneg K₀, norm_nonneg K₁, norm_nonneg K₂, norm_nonneg K₃, norm_nonneg K₄]) h2 (norm_nonneg _) (by positivity))
  · exact (K₃.le_opNorm _).trans (mul_le_mul (by linarith [norm_nonneg K₀, norm_nonneg K₁, norm_nonneg K₂, norm_nonneg K₃, norm_nonneg K₄]) h3 (norm_nonneg _) (by positivity))
  · exact (K₄.le_opNorm _).trans (mul_le_mul (by linarith [norm_nonneg K₀, norm_nonneg K₁, norm_nonneg K₂, norm_nonneg K₃, norm_nonneg K₄]) h4 (norm_nonneg _) (by positivity))


end IndexTheory.Whitney.FormFibre4
