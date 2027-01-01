import Continuation.DiracFirstJetImage.DerivativeMatrixEstimate

/-! Uniform L2 control of a genuine compact matrix correction, before all inputs. -/
noncomputable section
namespace Smoothability.DiracFirstJetImage
open MeasureTheory Set
open scoped ContDiff Topology
variable {n : ℕ} {S F G : Type*}
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
local notation "E" => EuclideanSpace ℝ (Fin n)

/-- Smooth compact correction matrices and genuine coordinate bounds give a
uniform derivative estimate. Equality with the concrete output is a separate
explicit input, supplied by the proved geometric product rule when applied. -/
theorem exists_derivative_correction_bound
    (B : E → F →L[ℝ] G) (hB : ContDiff ℝ ∞ B) (hBc : HasCompactSupport B)
    (v : E) (u : S → E → F) (p f : S → E → G)
    (hu : ∀ s, ContDiff ℝ ∞ (u s)) (huc : ∀ s, HasCompactSupport (u s))
    (hp : ∀ s, ContDiff ℝ ∞ (p s)) (hpc : ∀ s, HasCompactSupport (p s))
    (hf : ∀ s, f s = fun y => p s y + B y (u s y))
    (N M : S → ℝ) (hN : ∀ s, 0 ≤ N s) (hM : ∀ s, 0 ≤ M s)
    (hvalue : ∃ C : ℝ, 0 ≤ C ∧ ∀ s, (eLpNorm (u s) 2 volume).toReal ≤ C * N s)
    (hdu : ∃ C : ℝ, 0 ≤ C ∧ ∀ s,
      (eLpNorm (fun y => fderiv ℝ (u s) y v) 2 volume).toReal ≤ C * N s)
    (hdp : ∃ C : ℝ, 0 ≤ C ∧ ∀ s,
      (eLpNorm (fun y => fderiv ℝ (p s) y v) 2 volume).toReal ≤ C * M s) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s,
      (eLpNorm (fun y => fderiv ℝ (f s) y v) 2 volume).toReal ≤ C * (N s + M s) := by
  obtain ⟨K, hK, hKb⟩ := IndexTheory.Index.ZeroOrderH1.exists_matrix_firstJet_bound B hB hBc v
  obtain ⟨C₀, hC₀, hvalue⟩ := hvalue
  obtain ⟨C₁, hC₁, hdu⟩ := hdu
  obtain ⟨C₂, hC₂, hdp⟩ := hdp
  refine ⟨C₂ + K * (C₀ + C₁), add_nonneg hC₂ (mul_nonneg hK (add_nonneg hC₀ hC₁)), ?_⟩
  intro s
  have hBu : ContDiff ℝ ∞ (fun y => B y (u s y)) := hB.clm_apply (hu s)
  have hBuc : HasCompactSupport (fun y => B y (u s y)) := by
    apply (huc s).of_isClosed_subset (isClosed_tsupport _)
    apply closure_minimal ?_ (isClosed_tsupport _)
    intro y hy
    by_contra hn
    exact hy ((congrArg (B y) (image_eq_zero_of_notMem_tsupport hn)).trans (map_zero _))
  have huL : MemLp (u s) 2 volume :=
    (hu s).continuous.memLp_of_hasCompactSupport (huc s)
  have hduLp : MemLp (fun y => fderiv ℝ (u s) y v) 2 volume := by
    have hcont : Continuous (fun y => fderiv ℝ (u s) y v) :=
      ((hu s).continuous_fderiv (by simp)).clm_apply continuous_const
    exact hcont.memLp_of_hasCompactSupport ((huc s).fderiv_apply ℝ v)
  have hdpLp : MemLp (fun y => fderiv ℝ (p s) y v) 2 volume := by
    have hcont : Continuous (fun y => fderiv ℝ (p s) y v) :=
      ((hp s).continuous_fderiv (by simp)).clm_apply continuous_const
    exact hcont.memLp_of_hasCompactSupport ((hpc s).fderiv_apply ℝ v)
  have hprodLp : MemLp (fun y => fderiv ℝ (fun x => B x (u s x)) y v) 2 volume := by
    have hcont : Continuous (fun y => fderiv ℝ (fun x => B x (u s x)) y v) :=
      (hBu.continuous_fderiv (by simp)).clm_apply continuous_const
    exact hcont.memLp_of_hasCompactSupport (hBuc.fderiv_apply ℝ v)
  rw [hf s]
  calc
    _ ≤ (eLpNorm (fun y => fderiv ℝ (p s) y v) 2 volume).toReal +
        K * ((eLpNorm (u s) 2 volume).toReal +
          (eLpNorm (fun y => fderiv ℝ (u s) y v) 2 volume).toReal) :=
      derivative_sum_matrix_eLpNorm_le hB v hK hKb (hu s) (hp s) huL hduLp hdpLp hprodLp
    _ ≤ C₂ * M s + K * (C₀ * N s + C₁ * N s) :=
      add_le_add (hdp s) (mul_le_mul_of_nonneg_left (add_le_add (hvalue s) (hdu s)) hK)
    _ ≤ _ := by
      nlinarith [mul_nonneg hC₂ (hN s),
        mul_nonneg (mul_nonneg hK (add_nonneg hC₀ hC₁)) (hM s)]
end Smoothability.DiracFirstJetImage
