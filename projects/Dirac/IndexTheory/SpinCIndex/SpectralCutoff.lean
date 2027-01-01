import IndexTheory.SpinCIndex.HilbertDiagonal
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Complex spectral cutoff through an actual isometric embedding

This extends the proof pattern in Ayush's real `HilbertBasisSpectralCutoff`
without changing that shared file. The domain need not be a subspace of the
comparison Hilbert space: an actual linear isometry retains its norm. The
weighted estimate is required on *every* domain vector. It cannot be replaced
by separate estimates on selected eigenvectors or by a dimension assertion.
-/

noncomputable section

namespace IndexTheory.SpinCIndex

variable {𝕜 ι H V : Type*} [RCLike 𝕜]
  [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [NormedAddCommGroup V] [NormedSpace 𝕜 V]

private theorem eq_zero_of_weighted_norm_bound (b : HilbertBasis ι 𝕜 H)
    (w : ι → ℝ) (C T : ℝ) (hC : 0 ≤ C) (hCT : C < T) (u : H)
    (hs : Summable (fun j => (w j) ^ 2 * ‖b.repr u j‖ ^ 2))
    (hb : (∑' j, (w j) ^ 2 * ‖b.repr u j‖ ^ 2) ≤ C ^ 2 * ‖u‖ ^ 2)
    (hz : ∀ j, w j < T → b.repr u j = 0) : u = 0 := by
  have hparseval := b.hasSum_norm_sq_repr u
  have ht : 0 ≤ T := hC.trans hCT.le
  have hlower : T ^ 2 * ‖u‖ ^ 2 ≤ ∑' j, (w j) ^ 2 * ‖b.repr u j‖ ^ 2 := by
    rw [← hparseval.tsum_eq, ← tsum_mul_left]
    apply Summable.tsum_le_tsum _ (hparseval.summable.mul_left (T ^ 2)) hs
    intro j
    by_cases hj : w j < T
    · simp only [hz j hj, norm_zero, zero_pow (by decide : 2 ≠ 0), mul_zero, le_refl]
    · exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ ht (not_lt.mp hj) 2) (sq_nonneg _)
  have hsq : C ^ 2 < T ^ 2 := (sq_lt_sq₀ hC ht).mpr hCT
  have hzero : ‖u‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖u‖]
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hzero)

/-- Original comparison-basis coordinates below the specified cutoff. -/
def cutoffCoordinates (b : HilbertBasis ι 𝕜 H) (e : V →ₗᵢ[𝕜] H)
    (w : ι → ℝ) (T : ℝ) : V →ₗ[𝕜] ({j // w j < T} → 𝕜) where
  toFun u j := b.repr (e u) j
  map_add' u v := by ext j; simp
  map_smul' c u := by ext j; simp

/-- A uniform weighted bound below the cutoff makes the actual coordinate map
injective. The complex coefficients enter through their squared norms. -/
theorem cutoffCoordinates_injective (b : HilbertBasis ι 𝕜 H)
    (e : V →ₗᵢ[𝕜] H) (w : ι → ℝ) (C T : ℝ) (hC : 0 ≤ C) (hCT : C < T)
    (hs : ∀ u, Summable (fun j => (w j) ^ 2 * ‖b.repr (e u) j‖ ^ 2))
    (hb : ∀ u, (∑' j, (w j) ^ 2 * ‖b.repr (e u) j‖ ^ 2) ≤ C ^ 2 * ‖u‖ ^ 2) :
    Function.Injective (cutoffCoordinates b e w T) := by
  intro u v huv
  apply sub_eq_zero.mp
  apply e.injective
  rw [map_zero]
  apply eq_zero_of_weighted_norm_bound b w C T hC hCT (e (u - v)) (hs _)
  · simpa only [e.norm_map] using hb (u - v)
  · intro j hj
    have he := congrFun huv ⟨j, hj⟩
    change b.repr (e u) j = b.repr (e v) j at he
    simpa only [map_sub, lp.coeFn_sub, Pi.sub_apply] using sub_eq_zero.mpr he

/-- Finite comparison sublevels force the original domain to be finite
 dimensional, with no finite-dimensional hypothesis on that domain. -/
theorem finiteDimensional_of_isometric_weighted_bound (b : HilbertBasis ι 𝕜 H)
    (e : V →ₗᵢ[𝕜] H) (w : ι → ℝ) (C T : ℝ) (hC : 0 ≤ C) (hCT : C < T)
    (hf : {j | w j < T}.Finite)
    (hs : ∀ u, Summable (fun j => (w j) ^ 2 * ‖b.repr (e u) j‖ ^ 2))
    (hb : ∀ u, (∑' j, (w j) ^ 2 * ‖b.repr (e u) j‖ ^ 2) ≤ C ^ 2 * ‖u‖ ^ 2) :
    FiniteDimensional 𝕜 V := by
  let : Fintype {j // w j < T} := hf.fintype
  exact FiniteDimensional.of_injective (cutoffCoordinates b e w T)
    (cutoffCoordinates_injective b e w C T hC hCT hs hb)

/-- The complex dimension is bounded by actual comparison modes below the
cutoff; realification would require its separate factor-of-two accounting. -/
theorem finrank_le_card_of_isometric_weighted_bound (b : HilbertBasis ι 𝕜 H)
    (e : V →ₗᵢ[𝕜] H) (w : ι → ℝ) (C T : ℝ) (hC : 0 ≤ C) (hCT : C < T)
    (hf : {j | w j < T}.Finite)
    (hs : ∀ u, Summable (fun j => (w j) ^ 2 * ‖b.repr (e u) j‖ ^ 2))
    (hb : ∀ u, (∑' j, (w j) ^ 2 * ‖b.repr (e u) j‖ ^ 2) ≤ C ^ 2 * ‖u‖ ^ 2) :
    Module.finrank 𝕜 V ≤ Nat.card {j // w j < T} := by
  let : Fintype {j // w j < T} := hf.fintype
  have hi := cutoffCoordinates_injective b e w C T hC hCT hs hb
  simpa only [Module.finrank_pi, Module.finrank_self, Finset.sum_const,
    Finset.card_univ, smul_eq_mul, mul_one, Nat.card_eq_fintype_card] using
    LinearMap.finrank_le_finrank_of_injective hi

end IndexTheory.SpinCIndex
