import Continuation.DiracFirstJetImage.UniformImageBound

/-! Finite nonnegative bound assembly with constants chosen before all inputs. -/
namespace Smoothability.DiracH3Estimate

/-- Enlarge the controlling quantity without changing the chosen constant. -/
theorem exists_bound_mono {S : Type*} {f N M : S → ℝ}
    (h : ∃ C : ℝ, 0 ≤ C ∧ ∀ s, f s ≤ C * N s) (hNM : ∀ s, N s ≤ M s) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s, f s ≤ C * M s := by
  obtain ⟨C, hC, h⟩ := h
  exact ⟨C, hC, fun s => (h s).trans (mul_le_mul_of_nonneg_left (hNM s) hC)⟩

/-- Add two genuine bounds sharing their controlling quantity. -/
theorem exists_bound_add {S : Type*} {f g N : S → ℝ}
    (hf : ∃ C : ℝ, 0 ≤ C ∧ ∀ s, f s ≤ C * N s)
    (hg : ∃ C : ℝ, 0 ≤ C ∧ ∀ s, g s ≤ C * N s) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s, f s + g s ≤ C * N s := by
  obtain ⟨A, hA, hf⟩ := hf
  obtain ⟨B, hB, hg⟩ := hg
  exact ⟨A + B, add_nonneg hA hB,
    fun s => (add_le_add (hf s) (hg s)).trans_eq (add_mul A B (N s)).symm⟩

/-- Finite sums preserve uniformity before every input. -/
theorem exists_bound_sum {S K : Type*} [Fintype K] {f : K → S → ℝ} {N : S → ℝ}
    (hf : ∀ k, ∃ C : ℝ, 0 ≤ C ∧ ∀ s, f k s ≤ C * N s) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s, (∑ k, f k s) ≤ C * N s := by
  classical
  choose C hC hf using hf
  refine ⟨∑ k, C k, Finset.sum_nonneg (fun k _ => hC k), fun s => ?_⟩
  simpa only [Finset.sum_mul] using Finset.sum_le_sum (fun k _ => hf k s)

/-- Compose the produced weighted chart value/first-jet estimate with actual input bounds. -/
theorem exists_weighted_chart_bound {S K : Type*} [Fintype K]
    (O N V : S → ℝ) (W : K → S → ℝ) (E B : ℝ) (Bk : K → ℝ)
    (hE : 0 ≤ E) (hB : 0 ≤ B) (hBk : ∀ k, 0 ≤ Bk k)
    (hraw : ∀ s, O s ≤ E * (B * V s + ∑ k, Bk k * W k s))
    (hV : ∃ C : ℝ, 0 ≤ C ∧ ∀ s, V s ≤ C * N s)
    (hW : ∀ k, ∃ C : ℝ, 0 ≤ C ∧ ∀ s, W k s ≤ C * N s) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s, O s ≤ C * N s := by
  classical
  obtain ⟨C₀, hC₀, hV⟩ := hV
  choose C hC hW using hW
  refine ⟨E * (B * C₀ + ∑ k, Bk k * C k),
    mul_nonneg hE (add_nonneg (mul_nonneg hB hC₀)
      (Finset.sum_nonneg (fun k _ => mul_nonneg (hBk k) (hC k)))), fun s => ?_⟩
  have hv := mul_le_mul_of_nonneg_left (hV s) hB
  have hw := Finset.sum_le_sum (s := Finset.univ)
    (fun k _ => mul_le_mul_of_nonneg_left (hW k s) (hBk k))
  exact (hraw s).trans ((mul_le_mul_of_nonneg_left (add_le_add hv hw) hE).trans_eq (by
    simp_rw [← mul_assoc]
    rw [← Finset.sum_mul, ← add_mul, mul_assoc]))

/-- Uniform value and first-jet estimates combine with one supported reconstruction bound. -/
theorem exists_uniform_chart_constants {S K : Type*} [Fintype K]
    (O F : S → ℝ) (Fk : K → S → ℝ) (V : S → ℝ) (W : K → S → ℝ)
    (hO : ∃ E : ℝ, 0 ≤ E ∧ ∀ s, O s ≤ E * (F s + ∑ k, Fk k s))
    (hF : ∃ B : ℝ, 0 ≤ B ∧ ∀ s, F s ≤ B * V s)
    (hFk : ∀ k, ∃ B : ℝ, 0 ≤ B ∧ ∀ s, Fk k s ≤ B * W k s) :
    ∃ E B : ℝ, ∃ Bk : K → ℝ, 0 ≤ E ∧ 0 ≤ B ∧ (∀ k, 0 ≤ Bk k) ∧
      ∀ s, O s ≤ E * (B * V s + ∑ k, Bk k * W k s) := by
  classical
  obtain ⟨E, hE, hO⟩ := hO
  obtain ⟨B, hB, hF⟩ := hF
  choose Bk hBk hFk using hFk
  exact ⟨E, B, Bk, hE, hB, hBk, fun s => (hO s).trans
    (mul_le_mul_of_nonneg_left
      (add_le_add (hF s) (Finset.sum_le_sum fun k _ => hFk k s)) hE)⟩

/-- Existential weighted constants may be eliminated before substituting a large geometric map. -/
theorem exists_bound_of_weighted_chart {S K : Type*} [Fintype K]
    (O N V : S → ℝ) (W : K → S → ℝ)
    (hraw : ∃ E B : ℝ, ∃ Bk : K → ℝ, 0 ≤ E ∧ 0 ≤ B ∧ (∀ k, 0 ≤ Bk k) ∧
      ∀ s, O s ≤ E * (B * V s + ∑ k, Bk k * W k s))
    (hV : ∃ C : ℝ, 0 ≤ C ∧ ∀ s, V s ≤ C * N s)
    (hW : ∀ k, ∃ C : ℝ, 0 ≤ C ∧ ∀ s, W k s ≤ C * N s) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s, O s ≤ C * N s := by
  obtain ⟨E, B, Bk, hE, hB, hBk, hraw⟩ := hraw
  exact exists_weighted_chart_bound O N V W E B Bk hE hB hBk hraw hV hW

end Smoothability.DiracH3Estimate
