import Continuation.DiracH3Upper.SecondUpperCorrection
import Continuation.DiracH3Estimate.H1ChartBoundAssembly

/-! Finite ordered output coordinates from actual matrix identities and lower bounds. -/
noncomputable section
namespace Smoothability.DiracH3Upper
open MeasureTheory Set
open scoped ContDiff Topology
variable {n : ℕ} {S F G : Type*}
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
local notation "E" => EuclideanSpace ℝ (Fin n)
local notation "dirs" => (fun k : Fin n => EuclideanSpace.single k (1 : ℝ))

/-- A proved original matrix identity and actual lower jets bound every ordered
second output coordinate, whose size is tied to its literal Euclidean L2 norm. -/
theorem exists_output_second_coordinate_bound
    (B : E → F →L[ℝ] G) (hB : ContDiff ℝ ∞ B) (hBc : HasCompactSupport B)
    (u : S → E → F) (p f : S → E → G)
    (hu : ∀ s, ContDiff ℝ ∞ (u s)) (huc : ∀ s, HasCompactSupport (u s))
    (hp : ∀ s, ContDiff ℝ ∞ (p s)) (hpc : ∀ s, HasCompactSupport (p s))
    (hf : ∀ s, ContDiff ℝ ∞ (f s))
    (hid : ∀ s, p s = fun y => f s y + B y (u s y))
    (N H : S → ℝ) (hN : ∀ s, 0 ≤ N s) (hHN : ∀ s, H s ≤ N s)
    (hP : ∃ P : ℝ, 0 ≤ P ∧ ∀ s i k,
      (eLpNorm (fun x => fderiv ℝ (fun y => fderiv ℝ (p s) y (dirs i))
        x (dirs k)) 2 volume).toReal ≤ P * N s)
    (hU : ∃ U : ℝ, 0 ≤ U ∧ ∀ s, (eLpNorm (u s) 2 volume).toReal ≤ U * H s)
    (hU₁ : ∀ i, ∃ U : ℝ, 0 ≤ U ∧ ∀ s,
      (eLpNorm (fun y => fderiv ℝ (u s) y (dirs i)) 2 volume).toReal ≤ U * H s)
    (hU₂ : ∀ i k, ∃ U : ℝ, 0 ≤ U ∧ ∀ s,
      (eLpNorm (fun x => fderiv ℝ (fun y => fderiv ℝ (u s) y (dirs i))
        x (dirs k)) 2 volume).toReal ≤ U * H s)
    (g : Fin n → Fin n → S → ℝ)
    (hg : ∀ i k s, g i k s =
      (eLpNorm (fun x => fderiv ℝ (fun y => fderiv ℝ (f s) y (dirs i))
        x (dirs k)) 2 volume).toReal) (i k : Fin n) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s, g i k s ≤ C * N s := by
  obtain ⟨P, hP, hpb⟩ := hP
  obtain ⟨C, hC, hb⟩ := exists_second_derivative_upper_of_matrix_identity_bound
    B hB hBc (dirs i) (dirs k) u p f hu huc hp hpc hf hid N hN
    (DiracH3Estimate.exists_bound_mono hU hHN)
    (DiracH3Estimate.exists_bound_mono (hU₁ i) hHN)
    (DiracH3Estimate.exists_bound_mono (hU₁ k) hHN)
    (DiracH3Estimate.exists_bound_mono (hU₂ i k) hHN)
    ⟨P, hP, fun s => hpb s i k⟩
  exact ⟨C, hC, fun s => (hg i k s).trans_le (hb s)⟩

end Smoothability.DiracH3Upper
