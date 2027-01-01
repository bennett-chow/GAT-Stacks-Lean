import Continuation.DiracQuaternionicTransport.TraceCancellation

/-! Complex linearity forced by skew compatibility with the original Hermitian form. -/
noncomputable section
open scoped Matrix
namespace Smoothability.PositiveCliffordQuaternionic
local notation "S" => Fin 4 → ℂ

/-- A real continuous linear operator skew for the full original complex Hermitian
pairing is the restriction of a unique complex continuous linear operator. -/
theorem existsUnique_complex_of_skewHermitian (T : S →L[ℝ] S)
    (hH : ∀ u v : S, spinorHermitian (T u) v + spinorHermitian u (T v) = 0) :
    ∃! D : S →L[ℂ] S, D.restrictScalars ℝ = T := by
  have hsmul (z : ℂ) (u : S) : T (z • u) = z • T u := by
    have heq (v : S) : spinorHermitian (T (z • u) - z • T u) v = 0 := by
      have h1 := hH (z • u) v
      have h2 := hH u v
      rw [spinorHermitian.map_smulₛₗ, LinearMap.smul_apply] at h1
      rw [map_sub, LinearMap.sub_apply, spinorHermitian.map_smulₛₗ,
        LinearMap.smul_apply]
      simp only [smul_eq_mul] at h1 ⊢
      linear_combination h1 - (starRingEnd ℂ) z * h2
    apply sub_eq_zero.mp
    by_contra hn
    have hp := spinorHermitian_pos (T (z • u) - z • T u) hn
    rw [heq, Complex.zero_re] at hp
    exact (lt_irrefl 0) hp
  let D : S →L[ℂ] S :=
    { toFun := T
      map_add' := T.map_add
      map_smul' := hsmul
      cont := T.continuous }
  refine ⟨D, rfl, ?_⟩
  intro C hC
  apply ContinuousLinearMap.ext
  intro u
  exact congrArg (fun L : S →L[ℝ] S => L u) hC

/-- A quaternionic skew-Hermitian complex operator has zero ordinary trace and zero
original chirality-weighted trace in the original four-coordinate representation. -/
theorem trace_toMatrix_eq_zero_of_quaternionic_of_skewHermitian
    (D : S →L[ℂ] S)
    (hQ : ∀ u, D (quaternionic u) = quaternionic (D u))
    (hH : ∀ u v, spinorHermitian (D u) v + spinorHermitian u (D v) = 0) :
    Matrix.trace (LinearMap.toMatrix' D.toLinearMap) = 0 ∧
      Matrix.trace (chirality * LinearMap.toMatrix' D.toLinearMap) = 0 := by
  have hq : ∀ u, LinearMap.toMatrix' D.toLinearMap *ᵥ quaternionic u =
      quaternionic (LinearMap.toMatrix' D.toLinearMap *ᵥ u) := by
    simpa only [LinearMap.toMatrix'_mulVec] using! hQ
  have hh : ∀ u v, spinorHermitian (LinearMap.toMatrix' D.toLinearMap *ᵥ u) v +
      spinorHermitian u (LinearMap.toMatrix' D.toLinearMap *ᵥ v) = 0 := by
    simpa only [LinearMap.toMatrix'_mulVec] using! hH
  exact ⟨trace_eq_zero_of_quaternionic_of_skewHermitian _ hq hh,
    trace_chirality_mul_eq_zero_of_quaternionic_of_skewHermitian _ hq hh⟩

end Smoothability.PositiveCliffordQuaternionic
