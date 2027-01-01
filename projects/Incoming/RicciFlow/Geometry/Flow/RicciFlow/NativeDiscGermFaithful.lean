/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscClassBounds

/-! # Faithfulness of full rank affine evaluation germs -/
noncomputable section
open CategoryTheory AlgebraicGeometry HomogeneousLocalization
open Set Filter DifferentialGeometry.ComplexDifferential
open scoped _root_.Topology ContDiff
namespace DifferentialGeometry.PDE.RicciFlow

/-- No nonzero element of the affine domain can vanish as a
germ at a point of full differential rank. -/
def nativeDiscGermFaithfulContract : Prop :=
  ∀ {R : Type*} [CommRing R] [IsDomain R] [Algebra ℂ R]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {ι : Type*} [Fintype ι] (e : E → R →ₐ[ℂ] ℂ) (z : ι → R) (x : E) (F : E → ι → ℂ),
    Algebra.trdeg ℂ R ≤ ↑(Module.finrank ℂ E) →
    ContDiffAt ℂ ∞ F x → Function.Injective (fderiv ℂ F x) →
    (∀ᶠ y in 𝓝 x, ∀ i, F y i = e y (z i)) →
    ∀ a : R, a ≠ 0 → ∃ᶠ y in 𝓝 x, e y a ≠ 0

open private lift_one from RicciFlow.Geometry.Flow.RicciFlow.NativeDiscRowLift

private lemma vanishing_relation {R : Type*} [CommRing R] [IsDomain R] [Algebra ℂ R]
    {Y : Type*} (e : Y → R →ₐ[ℂ] ℂ) (L : Filter Y) (a : R) (ha : a ≠ 0)
    (h : ∀ᶠ y in L, e y a = 0) (n : ℕ) (hn : Algebra.trdeg ℂ R ≤ ↑n) (z : Fin n → R) :
    ∃ f : MvPolynomial (Fin n) ℂ, f ≠ 0 ∧ ∀ᶠ y in L, e y (MvPolynomial.aeval z f) = 0 := by
  let I : Ideal R :=
    { carrier := {b | ∀ᶠ y in L, e y b = 0}
      zero_mem' := Eventually.of_forall fun y => map_zero _
      add_mem' := by
        intro b c hb hc
        exact (Filter.Eventually.and hb hc).mono fun y hy => by
          rw [map_add, hy.1, hy.2, add_zero]
      smul_mem' := by
        intro b c hc
        exact Filter.Eventually.mono hc fun y hy => by
          rw [smul_eq_mul, map_mul, hy, mul_zero] }
  let π := Ideal.Quotient.mkₐ ℂ I
  by_contra hbad
  have hi : AlgebraicIndependent ℂ (π ∘ z) := by
    apply algebraicIndependent_iff.mpr
    intro f hf
    by_contra hf'
    have he : MvPolynomial.aeval (π ∘ z) = π.comp (MvPolynomial.aeval z) := by ext; simp
    rw [he, AlgHom.comp_apply] at hf
    have hz : MvPolynomial.aeval z f ∈ I := Ideal.Quotient.eq_zero_iff_mem.mp hf
    exact hbad ⟨f, hf', hz⟩
  have ha' : π a = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (show a ∈ I from h)
  have ht := (lift_one π z hi a ha ha').lift_cardinalMk_le_trdeg.trans (Cardinal.lift_le.mpr hn)
  simp only [Cardinal.mk_fintype, Fintype.card_option, Fintype.card_fin,
    Cardinal.lift_natCast, Nat.cast_le] at ht
  omega

/-- The full rank hypothesis is at one center only. Apply the
polynomial relation argument to the ideal of vanishing germs. -/
theorem native_disc_germ_faithful : nativeDiscGermFaithfulContract := by
  intro R _ _ _ E _ _ _ ι _ e z x F hdim hf hinj he a ha
  by_contra hbad
  have hz : ∀ᶠ y in 𝓝 x, e y a = 0 := by simpa only [not_frequently, not_not] using hbad
  let n := Module.finrank ℂ E
  let d := Fintype.card ι
  let T : Model n ≃L[ℂ] E := ContinuousLinearEquiv.ofFinrankEq (by simp [n])
  let u : Fin d ≃ ι := (Fintype.equivFin ι).symm
  let U : (ι → ℂ) ≃L[ℂ] (Fin d → ℂ) :=
    (ContinuousLinearEquiv.piCongrLeft ℂ (fun _ : ι => ℂ) u).symm
  let y := T.symm x
  have ht : T y = x := T.apply_symm_apply x
  have ht' : Tendsto T (𝓝 y) (𝓝 x) := ht ▸ T.continuous.continuousAt.tendsto
  let L := U.toContinuousLinearMap.comp ((fderiv ℂ F x).comp T.toContinuousLinearMap)
  have hd : HasStrictFDerivAt (U ∘ F ∘ T) L y := by
    have h₀ : HasStrictFDerivAt F (fderiv ℂ F x) (T y) := by
      rw [ht]
      exact hf.hasStrictFDerivAt (by simp)
    exact U.toContinuousLinearMap.hasStrictFDerivAt.comp y
      (h₀.comp y T.toContinuousLinearMap.hasStrictFDerivAt)
  have hval : (fun w i => e (T w) (z (u i))) =ᶠ[𝓝 y] U ∘ F ∘ T := by
    filter_upwards [ht'.eventually he] with w hw
    exact funext fun i => (hw (u i)).symm
  obtain ⟨w, hw, hw'⟩ := native_disc_row_derivative R n d (e ∘ T) (z ∘ u) y L
    (hd.congr_of_eventuallyEq hval.symm)
    (vanishing_relation (e ∘ T) (𝓝 y) a ha (ht'.eventually hz) n hdim)
  have hi : Function.Injective L := U.injective.comp (hinj.comp T.injective)
  exact hw (hi (hw'.trans (map_zero L).symm))

end DifferentialGeometry.PDE.RicciFlow
end
