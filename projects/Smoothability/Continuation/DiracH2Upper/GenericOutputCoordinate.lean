import Continuation.DiracH2Upper.ValueCorrection
import Continuation.DiracH2Upper.UpperCorrection

/-! All finite-coordinate case analysis and constant selection with the input
carrier abstracted. Actual applications supply proved geometric identities. -/
noncomputable section
namespace Smoothability.DiracH2Upper
open MeasureTheory Set
open scoped ContDiff Topology
variable {n : ℕ} {S F G : Type*}
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
local notation "E" => EuclideanSpace ℝ (Fin n)
local notation "dirs" => (fun k : Fin n => EuclideanSpace.single k (1 : ℝ))

/-- A concrete matrix identity and genuine value/derivative bounds yield each
specified output coordinate. `g` is tied by equality to the original L2 norms. -/
theorem exists_output_coordinate_bound
    (B : E → F →L[ℝ] G) (hB : ContDiff ℝ ∞ B) (hBc : HasCompactSupport B)
    (u : S → E → F) (p f : S → E → G)
    (hu : ∀ s, ContDiff ℝ ∞ (u s)) (huc : ∀ s, HasCompactSupport (u s))
    (hp : ∀ s, ContDiff ℝ ∞ (p s)) (hpc : ∀ s, HasCompactSupport (p s))
    (hfm : ∀ s, MemLp (f s) 2 volume)
    (hid : ∀ s, p s = fun y => f s y + B y (u s y))
    (N H : S → ℝ) (hN : ∀ s, 0 ≤ N s) (hHN : ∀ s, H s ≤ N s)
    (hP : ∃ P : ℝ, 0 ≤ P ∧ ∀ s,
      (eLpNorm (p s) 2 volume).toReal ≤ P * N s ∧
      ∀ k, (eLpNorm (fun y => fderiv ℝ (p s) y (dirs k)) 2 volume).toReal ≤ P * N s)
    (hU : ∃ U : ℝ, 0 ≤ U ∧ ∀ s, (eLpNorm (u s) 2 volume).toReal ≤ U * H s)
    (hU₁ : ∀ k, ∃ U : ℝ, 0 ≤ U ∧ ∀ s,
      (eLpNorm (fun y => fderiv ℝ (u s) y (dirs k)) 2 volume).toReal ≤ U * H s)
    (g : Option (Fin n) → S → ℝ)
    (hg₀ : ∀ s, g none s = (eLpNorm (f s) 2 volume).toReal)
    (hg₁ : ∀ k s, g (some k) s =
      (eLpNorm (fun y => fderiv ℝ (f s) y (dirs k)) 2 volume).toReal)
    (i : Option (Fin n)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s, g i s ≤ C * N s := by
  obtain ⟨P, hP, hpBound⟩ := hP
  obtain ⟨U, hU, huBound⟩ := hU
  have huN s : (eLpNorm (u s) 2 volume).toReal ≤ U * N s :=
    (huBound s).trans (mul_le_mul_of_nonneg_left (hHN s) hU)
  cases i with
  | none =>
    obtain ⟨C, hC, h⟩ := exists_value_upper_of_matrix_identity_bound
      B hB hBc u p f
      (fun s => (hu s).continuous.memLp_of_hasCompactSupport (huc s))
      (fun s => (hp s).continuous.memLp_of_hasCompactSupport (hpc s))
      hfm hid N ⟨U, hU, huN⟩ ⟨P, hP, fun s => (hpBound s).1⟩
    refine ⟨C, hC, ?_⟩
    intro s
    rw [hg₀]
    exact h s
  | some k =>
    obtain ⟨U₁, hU₁, hu1Bound⟩ := hU₁ k
    have hu1N s : (eLpNorm (fun y => fderiv ℝ (u s) y (dirs k))
        2 volume).toReal ≤ U₁ * N s :=
      (hu1Bound s).trans (mul_le_mul_of_nonneg_left (hHN s) hU₁)
    obtain ⟨C, hC, h⟩ := exists_derivative_upper_of_matrix_identity_bound
      B hB hBc (dirs k) u p f hu huc hp hpc hid N hN
      ⟨U, hU, huN⟩ ⟨U₁, hU₁, hu1N⟩ ⟨P, hP, fun s => (hpBound s).2 k⟩
    refine ⟨C, hC, ?_⟩
    intro s
    rw [hg₁]
    exact h s

end Smoothability.DiracH2Upper
