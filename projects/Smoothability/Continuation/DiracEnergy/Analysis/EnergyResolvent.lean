import Continuation.DiracEnergy.Analysis.CoerciveOperator
import Mathlib.Analysis.Normed.Operator.Compact.Basic

/-!
# Resolvent of an energy form on a Hilbert form domain

For bounded maps `i : V →L[𝕜] H` and `D : V →L[𝕜] F`, the energy operator on
`V` is `i† i + D† D`. Coercivity makes it invertible. The solution map is its
inverse composed with `i†`, and the resolvent on `H` is `i` composed with the
solution map. All maps stay linear over the original real or complex field.

In the intended spinor application, `V` is the genuine H¹ form domain, `i` its
L² inclusion and `D` the bounded chiral H¹-to-L² Dirac operator. The adjoints
used here are Hilbert-space adjoints into `V`; they are not geometric opposite
chiral Dirac operators. The geometric spaces, density, compactness and
coercivity are separate Pro-owned inputs.
-/

noncomputable section

open RCLike InnerProductSpace
open scoped InnerProductSpace

namespace ContinuousLinearMap

variable {𝕜 V H F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup V] [InnerProductSpace 𝕜 V] [CompleteSpace V]
  [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]

/-- The Riesz operator of the sum of the inclusion and differential energies. -/
def energyOperator (i : V →L[𝕜] H) (D : V →L[𝕜] F) : V →L[𝕜] V :=
  i.adjoint.comp i + D.adjoint.comp D

/-- The energy operator represents the original sesquilinear form. -/
theorem energyOperator_inner (i : V →L[𝕜] H) (D : V →L[𝕜] F) (v w : V) :
    inner 𝕜 (energyOperator i D v) w = inner 𝕜 (i v) (i w) + inner 𝕜 (D v) (D w) := by
  simp only [energyOperator, add_apply, comp_apply, inner_add_left, adjoint_inner_left]

/-- Its quadratic form is exactly the sum of the two squared norms. -/
theorem re_energyOperator_inner (i : V →L[𝕜] H) (D : V →L[𝕜] F) (v : V) :
    re (inner 𝕜 (energyOperator i D v) v) = ‖i v‖ ^ 2 + ‖D v‖ ^ 2 := by
  rw [energyOperator_inner, map_add, inner_self_eq_norm_sq, inner_self_eq_norm_sq]

/-- The same energy operator as an equivalence, using a supplied elliptic bound. -/
def energyEquiv (i : V →L[𝕜] H) (D : V →L[𝕜] F)
    (h : ∃ c : ℝ, 0 < c ∧ ∀ v, c * ‖v‖ ^ 2 ≤ ‖i v‖ ^ 2 + ‖D v‖ ^ 2) :
    V ≃L[𝕜] V :=
  (energyOperator i D).equivOfReInnerCoercive (by
    simpa only [re_energyOperator_inner] using h)

@[simp]
theorem energyEquiv_apply (i : V →L[𝕜] H) (D : V →L[𝕜] F)
    (h : ∃ c : ℝ, 0 < c ∧ ∀ v, c * ‖v‖ ^ 2 ≤ ‖i v‖ ^ 2 + ‖D v‖ ^ 2) (v : V) :
    energyEquiv i D h v = energyOperator i D v := rfl

/-- The unique form-domain solution of the coercive energy equation. -/
def energySolution (i : V →L[𝕜] H) (D : V →L[𝕜] F)
    (h : ∃ c : ℝ, 0 < c ∧ ∀ v, c * ‖v‖ ^ 2 ≤ ‖i v‖ ^ 2 + ‖D v‖ ^ 2) : H →L[𝕜] V :=
  (energyEquiv i D h).symm.toContinuousLinearMap.comp i.adjoint

/-- The resolvent on the ambient Hilbert space, constructed from the same maps. -/
def energyResolvent (i : V →L[𝕜] H) (D : V →L[𝕜] F)
    (h : ∃ c : ℝ, 0 < c ∧ ∀ v, c * ‖v‖ ^ 2 ≤ ‖i v‖ ^ 2 + ‖D v‖ ^ 2) : H →L[𝕜] H :=
  i.comp (energySolution i D h)

@[simp]
theorem energyResolvent_apply (i : V →L[𝕜] H) (D : V →L[𝕜] F)
    (h : ∃ c : ℝ, 0 < c ∧ ∀ v, c * ‖v‖ ^ 2 ≤ ‖i v‖ ^ 2 + ‖D v‖ ^ 2) (f : H) :
    energyResolvent i D h f = i (energySolution i D h f) := rfl

/-- The constructed solution satisfies the original variational equation. -/
theorem energySolution_spec (i : V →L[𝕜] H) (D : V →L[𝕜] F)
    (h : ∃ c : ℝ, 0 < c ∧ ∀ v, c * ‖v‖ ^ 2 ≤ ‖i v‖ ^ 2 + ‖D v‖ ^ 2)
    (f : H) (v : V) :
    inner 𝕜 (i (energySolution i D h f)) (i v) +
      inner 𝕜 (D (energySolution i D h f)) (D v) = inner 𝕜 f (i v) := by
  rw [← energyOperator_inner]
  change inner 𝕜 (energyEquiv i D h ((energyEquiv i D h).symm (i.adjoint f))) v = _
  rw [ContinuousLinearEquiv.apply_symm_apply, adjoint_inner_left]

/-- No other form-domain vector solves the same variational equation. -/
theorem energySolution_unique (i : V →L[𝕜] H) (D : V →L[𝕜] F)
    (h : ∃ c : ℝ, 0 < c ∧ ∀ v, c * ‖v‖ ^ 2 ≤ ‖i v‖ ^ 2 + ‖D v‖ ^ 2)
    (f : H) (u : V)
    (hu : ∀ v, inner 𝕜 (i u) (i v) + inner 𝕜 (D u) (D v) = inner 𝕜 f (i v)) :
    energySolution i D h f = u := by
  apply (energyEquiv i D h).injective
  apply ext_inner_right 𝕜
  intro v
  simp only [energyEquiv_apply, energyOperator_inner]
  rw [energySolution_spec, hu]

/-- A compact form-domain inclusion makes the constructed resolvent compact. -/
theorem energyResolvent_isCompactOperator (i : V →L[𝕜] H) (D : V →L[𝕜] F)
    (h : ∃ c : ℝ, 0 < c ∧ ∀ v, c * ‖v‖ ^ 2 ≤ ‖i v‖ ^ 2 + ‖D v‖ ^ 2)
    (hi : IsCompactOperator i) : IsCompactOperator (energyResolvent i D h) :=
  hi.comp_clm (energySolution i D h)

/-- The variational equation makes the constructed resolvent symmetric. -/
theorem energyResolvent_isSymmetric (i : V →L[𝕜] H) (D : V →L[𝕜] F)
    (h : ∃ c : ℝ, 0 < c ∧ ∀ v, c * ‖v‖ ^ 2 ≤ ‖i v‖ ^ 2 + ‖D v‖ ^ 2) :
    (energyResolvent i D h).IsSymmetric := by
  intro f g
  change inner 𝕜 (i (energySolution i D h f)) g =
    inner 𝕜 f (i (energySolution i D h g))
  rw [← energySolution_spec i D h f (energySolution i D h g)]
  have hg := congrArg (starRingEnd 𝕜)
    (energySolution_spec i D h g (energySolution i D h f))
  simpa only [map_add, inner_conj_symm] using hg.symm

/-- Testing against the solution recovers the full energy, not just positivity. -/
theorem energyResolvent_energy_identity (i : V →L[𝕜] H) (D : V →L[𝕜] F)
    (h : ∃ c : ℝ, 0 < c ∧ ∀ v, c * ‖v‖ ^ 2 ≤ ‖i v‖ ^ 2 + ‖D v‖ ^ 2) (f : H) :
    re (inner 𝕜 f (energyResolvent i D h f)) =
      ‖energyResolvent i D h f‖ ^ 2 + ‖D (energySolution i D h f)‖ ^ 2 := by
  rw [energyResolvent_apply, ← energySolution_spec i D h f (energySolution i D h f),
    map_add, inner_self_eq_norm_sq, inner_self_eq_norm_sq]

/-- The energy resolvent is a positive operator on the original Hilbert space. -/
theorem energyResolvent_isPositive (i : V →L[𝕜] H) (D : V →L[𝕜] F)
    (h : ∃ c : ℝ, 0 < c ∧ ∀ v, c * ‖v‖ ^ 2 ≤ ‖i v‖ ^ 2 + ‖D v‖ ^ 2) :
    (energyResolvent i D h).IsPositive := by
  refine ⟨energyResolvent_isSymmetric i D h, fun f => ?_⟩
  change 0 ≤ re (inner 𝕜 (energyResolvent i D h f) f)
  rw [inner_re_symm, energyResolvent_energy_identity]
  positivity

/-- The shift by one gives a contraction on the ambient Hilbert space. -/
theorem energyResolvent_norm_le (i : V →L[𝕜] H) (D : V →L[𝕜] F)
    (h : ∃ c : ℝ, 0 < c ∧ ∀ v, c * ‖v‖ ^ 2 ≤ ‖i v‖ ^ 2 + ‖D v‖ ^ 2) (f : H) :
    ‖energyResolvent i D h f‖ ≤ ‖f‖ := by
  by_cases hz : energyResolvent i D h f = 0
  · simp [hz]
  · have hid := energyResolvent_energy_identity i D h f
    have hb := re_inner_le_norm (𝕜 := 𝕜) f (energyResolvent i D h f)
    have hp := norm_pos_iff.mpr hz
    nlinarith [sq_nonneg ‖D (energySolution i D h f)‖]

/-- Zero ambient solution forces zero form-domain solution, even without
injectivity of the inclusion. Coercivity supplies the missing control. -/
theorem energySolution_eq_zero_of_resolvent_eq_zero
    (i : V →L[𝕜] H) (D : V →L[𝕜] F)
    (h : ∃ c : ℝ, 0 < c ∧ ∀ v, c * ‖v‖ ^ 2 ≤ ‖i v‖ ^ 2 + ‖D v‖ ^ 2)
    {f : H} (hf : energyResolvent i D h f = 0) : energySolution i D h f = 0 := by
  have hcopy := h
  obtain ⟨c, hc, hbound⟩ := hcopy
  have hlow : c * ‖energySolution i D h f‖ ^ 2 ≤ 0 := by
    calc
      _ ≤ ‖energyResolvent i D h f‖ ^ 2 + ‖D (energySolution i D h f)‖ ^ 2 := hbound _
      _ = re (inner 𝕜 f (energyResolvent i D h f)) :=
        (energyResolvent_energy_identity i D h f).symm
      _ = 0 := by simp [hf]
  have hsq : ‖energySolution i D h f‖ ^ 2 ≤ 0 :=
    (mul_le_mul_iff_right₀ hc).mp (by simpa using hlow)
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg _)))

/-- A dense form-domain inclusion makes the energy resolvent injective. -/
theorem energyResolvent_injective (i : V →L[𝕜] H) (D : V →L[𝕜] F)
    (h : ∃ c : ℝ, 0 < c ∧ ∀ v, c * ‖v‖ ^ 2 ≤ ‖i v‖ ^ 2 + ‖D v‖ ^ 2)
    (hi : DenseRange i) : Function.Injective (energyResolvent i D h) := by
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro f hf
  have hs := energySolution_eq_zero_of_resolvent_eq_zero i D h hf
  have hpair : ∀ v, inner 𝕜 f (i v) = 0 := by
    intro v
    simpa only [hs, map_zero, inner_zero_left, zero_add] using
      (energySolution_spec i D h f v).symm
  have heq : (fun x : H => inner 𝕜 f x) = fun _ => 0 :=
    hi.equalizer (continuous_const.inner continuous_id) continuous_const (funext hpair)
  exact (inner_self_eq_zero (𝕜 := 𝕜)).mp (congrFun heq f)

/-- The positive symmetric resolvent has dense range when the form inclusion does. -/
theorem energyResolvent_denseRange (i : V →L[𝕜] H) (D : V →L[𝕜] F)
    (h : ∃ c : ℝ, 0 < c ∧ ∀ v, c * ‖v‖ ^ 2 ≤ ‖i v‖ ^ 2 + ‖D v‖ ^ 2)
    (hi : DenseRange i) : DenseRange (energyResolvent i D h) := by
  have hrange : (energyResolvent i D h).range.topologicalClosure = ⊤ := by
    rw [Submodule.topologicalClosure_eq_top_iff, orthogonal_range,
      (energyResolvent_isSymmetric i D h).clm_adjoint_eq, LinearMap.ker_eq_bot]
    exact energyResolvent_injective i D h hi
  change Dense (Set.range (energyResolvent i D h))
  rw [dense_iff_closure_eq]
  simpa [SetLike.ext'_iff, LinearMap.coe_range] using hrange

end ContinuousLinearMap
