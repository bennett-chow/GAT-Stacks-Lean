import IndexTheory.Index.FredholmRealizationComparison

/-!
# Weak-space extensions of stronger-space cokernel functionals

A continuous functional annihilating the strong realization factors through its
actual cokernel. Transport across the proved cokernel equivalence, then use
finite dimensionality to obtain a continuous functional on the weak quotient.
The resulting functional on the weak target extends the original one and
annihilates the actual weak operator.

Applied over ℝ to the underlying real complex Dirac realizations, this allows
L² Riesz representation and weak formal-adjoint regularity in the universal
transversality argument. It avoids a separate negative-order Sobolev dual
regularity theorem. The geometric inclusions and finite bootstrap are still
required; no spinor or distribution identification is assumed as a definition.
-/

noncomputable section
namespace IndexTheory.Index.RealizationComparison

variable {𝕜 Es Fs Eh Fh : Type*} [RCLike 𝕜]
  [NormedAddCommGroup Es] [NormedSpace 𝕜 Es]
  [NormedAddCommGroup Fs] [NormedSpace 𝕜 Fs]
  [NormedAddCommGroup Eh] [NormedSpace 𝕜 Eh]
  [NormedAddCommGroup Fh] [NormedSpace 𝕜 Fh]

/-- An actual continuous cokernel functional on the stronger target extends
to one on the weak target, by finite-cokernel transport. -/
theorem exists_weak_annihilator_extension
    (Ds : Es →L[𝕜] Fs) (Dh : Eh →L[𝕜] Fh)
    (jE : Es →L[𝕜] Eh) (jF : Fs →L[𝕜] Fh)
    (hcomm : ∀ x, Dh (jE x) = jF (Ds x))
    (hjF : Function.Injective jF)
    (hreg : ∀ (x : Eh) (y : Fs), Dh x = jF y → x ∈ jE.range)
    (hDh : Dh.IsFredholm) (hdense : DenseRange jF)
    (ℓ : Fs →L[𝕜] 𝕜) (hAnn : ∀ x, ℓ (Ds x) = 0) :
    ∃ ℓh : Fh →L[𝕜] 𝕜, (∀ y, ℓh (jF y) = ℓ y) ∧ (∀ x, ℓh (Dh x) = 0) := by
  let : IsClosed (Dh.range : Set Fh) := hDh.isClosed_range
  let : FiniteDimensional 𝕜 (Fh ⧸ Dh.range) := hDh.finite_coker
  let e := cokerEquiv Ds Dh jE jF hcomm hjF hreg hDh hdense
  let L : (Fs ⧸ Ds.range) →ₗ[𝕜] 𝕜 := Ds.range.liftQ ℓ.toLinearMap (by
    rintro y ⟨x, rfl⟩
    exact hAnn x)
  let Lh : (Fh ⧸ Dh.range) →L[𝕜] 𝕜 :=
    (L.comp e.symm.toLinearMap).toContinuousLinearMap
  let ℓh := Lh.comp Dh.range.mkQL
  refine ⟨ℓh, ?_, ?_⟩
  · intro y
    have he : e (Submodule.Quotient.mk y) = Submodule.Quotient.mk (jF y) :=
      cokerEquiv_apply_mk Ds Dh jE jF hcomm hjF hreg hDh hdense y
    change L (e.symm (Submodule.Quotient.mk (jF y))) = ℓ y
    rw [← he, e.symm_apply_apply]
    rfl
  · intro x
    have hx : (Submodule.Quotient.mk (Dh x) : Fh ⧸ Dh.range) = 0 :=
      (Submodule.Quotient.mk_eq_zero Dh.range).mpr ⟨x, rfl⟩
    change Lh (Submodule.Quotient.mk (Dh x)) = 0
    rw [hx, map_zero]

end IndexTheory.Index.RealizationComparison
