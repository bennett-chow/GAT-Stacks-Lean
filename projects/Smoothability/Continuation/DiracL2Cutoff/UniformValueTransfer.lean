import Continuation.DiracL2Cutoff.LinearCoordinateValue
import Continuation.DiracL2Cutoff.EuclideanValueTransfer
import Mathlib.Tactic.Ring

/-! Uniform value-only domain and fiber transfer. The source estimate is an
actual L2 squared-integral estimate, and the output is the original target Lp
class. All constants are chosen before the section. -/
noncomputable section
open MeasureTheory Module
namespace Smoothability.SpinSpinCCompatibility
variable {S E F G W : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
local notation "EuStd" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

/-- Transfer a native L2 bound through the actual coordinate equality, retaining
both the literal domain Haar scalar and the fixed fiber-map operator norm. -/
theorem exists_coordinate_valueL2_bound_of_native_haar
    (e : F →ₗᵢ[ℝ] W) (U : G →L[ℝ] W)
    (f : S → E → G) (g : S → EuStd → F) (N : S → ℝ)
    (hN : ∀ s, 0 ≤ N s)
    (hf : ∀ s, MemLp (f s) 2 (Module.finBasis ℝ E).addHaar)
    (hg : ∀ s, MemLp (g s) 2 volume)
    (hcoord : ∀ s y, e (g s y) = U (f s ((toEuclidean (E := E)).symm y)))
    (hbound : ∃ C : ℝ, 0 ≤ C ∧ ∀ s,
      (∫ x, ‖f s x‖ ^ 2 ∂(Module.finBasis ℝ E).addHaar) ≤ C * (N s) ^ 2) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ s, ‖(hg s).toLp (g s)‖ ≤ K * N s := by
  obtain ⟨C, hC, hbound⟩ := hbound
  obtain ⟨c, hc, hvol⟩ := exists_volume_eq_smul_toEuclidean_haar (E := E)
  let B := ‖U‖ ^ 2 * c * C
  have hB : 0 ≤ B := mul_nonneg (mul_nonneg (sq_nonneg _) hc.le) hC
  refine ⟨1 + B, by linarith, fun s => ?_⟩
  apply valueL2_norm_le_of_integral_bound (hg s) B (N s) hB (hN s)
  have hf' := memLp_comp_toEuclidean_symm_volume hvol (hf s)
  have h := integral_coordinate_embedding_value_le e U (hcoord s) hf' (hg s)
  rw [integral_norm_sq_toEuclidean_volume hc hvol] at h
  calc
    (∫ y, ‖g s y‖ ^ 2) ≤
        ‖U‖ ^ 2 * (c * ∫ x, ‖f s x‖ ^ 2 ∂(Module.finBasis ℝ E).addHaar) := h
    _ ≤ ‖U‖ ^ 2 * (c * (C * (N s) ^ 2)) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (hbound s) hc.le) (sq_nonneg _)
    _ = B * (N s) ^ 2 := by dsimp only [B]; ring

/-- The same bound, stated using the original target function's L2 seminorm.
Finiteness is supplied by `hg`, rather than inferred from `ENNReal.toReal`. -/
theorem exists_coordinate_eLpNorm_bound_of_native_haar
    (e : F →ₗᵢ[ℝ] W) (U : G →L[ℝ] W)
    (f : S → E → G) (g : S → EuStd → F) (N : S → ℝ)
    (hN : ∀ s, 0 ≤ N s)
    (hf : ∀ s, MemLp (f s) 2 (Module.finBasis ℝ E).addHaar)
    (hg : ∀ s, MemLp (g s) 2 volume)
    (hcoord : ∀ s y, e (g s y) = U (f s ((toEuclidean (E := E)).symm y)))
    (hbound : ∃ C : ℝ, 0 ≤ C ∧ ∀ s,
      (∫ x, ‖f s x‖ ^ 2 ∂(Module.finBasis ℝ E).addHaar) ≤ C * (N s) ^ 2) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ s, (eLpNorm (g s) 2 volume).toReal ≤ K * N s := by
  obtain ⟨K, hK, h⟩ := exists_coordinate_valueL2_bound_of_native_haar
    e U f g N hN hf hg hcoord hbound
  exact ⟨K, hK, fun s => by simpa only [Lp.norm_toLp] using h s⟩

end Smoothability.SpinSpinCCompatibility
