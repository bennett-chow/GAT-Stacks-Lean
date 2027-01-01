import IndexTheory.Donaldson.ThetaSubgroup
import Mathlib.NumberTheory.ModularForms.NormTrace

/-!
# A two-cusp constancy criterion for the theta subgroup

This is an analytic theorem for an actual function on the upper half-plane.
To apply it to the lattice theta quotient, one must still produce holomorphy,
the two generator identities, and uniform cusp bounds for that specific quotient.
No compactified modular curve or new maximum-principle proof is required.
-/

namespace IndexTheory.Donaldson

open Complex ModularGroup UpperHalfPlane Matrix Matrix.SpecialLinearGroup Filter
open scoped UpperHalfPlane MatrixGroups ModularForm Manifold Topology

theorem boundedAtImInfty_T {f : ℍ → ℂ} (hf : IsBoundedAtImInfty f) :
    IsBoundedAtImInfty (fun τ => f (T • τ)) := by
  obtain ⟨M, A, h⟩ := isBoundedAtImInfty_iff.mp hf
  apply isBoundedAtImInfty_iff.mpr
  refine ⟨M, A, fun τ hτ => h _ ?_⟩
  simpa only [im_T_smul] using hτ

/-- The two cusp estimates control every SL₂(Z) translate. Bounds at infinity
are uniform over the real part, as encoded by `atImInfty`. -/
theorem theta_bounded_slash_all {f : ℍ → ℂ}
    (hS : ∀ τ, f (S • τ) = f τ) (hT : ∀ τ, f (T ^ 2 • τ) = f τ)
    (hInfinity : IsBoundedAtImInfty f)
    (hTS : IsBoundedAtImInfty (fun τ => f (T • (S • τ))))
    (g : SL(2, ℤ)) : IsBoundedAtImInfty (f ∣[(0 : ℤ)] g) := by
  obtain ⟨i, h, hh, rfl⟩ := thetaSubgroup_right_coset_cover g
  have heq : f ∣[(0 : ℤ)] (h * thetaRightCosetRep i) =
      fun τ => f (thetaRightCosetRep i • τ) := by
    ext τ
    simp only [ModularForm.SL_slash_apply, neg_zero, zpow_zero, mul_one, mul_smul]
    exact thetaSubgroup_invariant f hS hT hh _
  rw [heq]
  fin_cases i
  · simpa [thetaRightCosetRep] using hInfinity
  · simpa [thetaRightCosetRep] using boundedAtImInfty_T hInfinity
  · simpa [thetaRightCosetRep, mul_smul] using hTS

/-- Package a function with proved generator invariance and the two uniform
cusp bounds as an actual weight-zero modular form for the theta subgroup. -/
def thetaWeightZeroForm (f : ℍ → ℂ)
    (hS : ∀ τ, f (S • τ) = f τ) (hT : ∀ τ, f (T ^ 2 • τ) = f τ)
    (hhol : MDiff f) (hInfinity : IsBoundedAtImInfty f)
    (hTS : IsBoundedAtImInfty (fun τ => f (T • (S • τ)))) :
    ModularForm thetaSubgroup 0 where
  toFun := f
  slash_action_eq' γ hγ := by
    obtain ⟨g, hg, rfl⟩ := hγ
    ext τ
    change (f ∣[(0 : ℤ)] g) τ = f τ
    simp only [ModularForm.SL_slash_apply, neg_zero, zpow_zero, mul_one]
    exact thetaSubgroup_invariant f hS hT hg τ
  holo' := hhol
  bdd_at_cusps' {c} hc := by
    have hc' : IsCusp c 𝒮ℒ :=
      (Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z thetaSubgroup).mp hc
    apply (OnePoint.isBoundedAt_iff_forall_SL2Z hc').mpr
    intro g _
    exact theta_bounded_slash_all hS hT hInfinity hTS g

/-- A holomorphic theta-subgroup invariant function bounded at its two cusps
is constant. This is a proved criterion; its lattice-theta hypotheses remain
separate obligations in the Elkies proof. -/
theorem theta_const_of_two_cusp_bounds (f : ℍ → ℂ)
    (hS : ∀ τ, f (S • τ) = f τ) (hT : ∀ τ, f (T ^ 2 • τ) = f τ)
    (hhol : MDiff f) (hInfinity : IsBoundedAtImInfty f)
    (hTS : IsBoundedAtImInfty (fun τ => f (T • (S • τ)))) :
    ∃ c : ℂ, f = Function.const ℍ c :=
  ModularForm.eq_const_of_weight_zero (thetaWeightZeroForm f hS hT hhol hInfinity hTS)

/-- The normalization at infinity identifies the constant without coefficient
extraction or a choice of a fundamental-domain boundary point. -/
theorem theta_eq_one_of_two_cusp_bounds (f : ℍ → ℂ)
    (hS : ∀ τ, f (S • τ) = f τ) (hT : ∀ τ, f (T ^ 2 • τ) = f τ)
    (hhol : MDiff f) (hInfinity : Tendsto f atImInfty (𝓝 1))
    (hTS : IsBoundedAtImInfty (fun τ => f (T • (S • τ)))) :
    ∀ τ, f τ = 1 := by
  obtain ⟨c, hc⟩ := theta_const_of_two_cusp_bounds f hS hT hhol
    (hInfinity.isBigO_one ℝ) hTS
  have hc1 : c = 1 := by
    rw [hc] at hInfinity
    exact tendsto_nhds_unique tendsto_const_nhds hInfinity
  simp [hc, hc1]

end IndexTheory.Donaldson
