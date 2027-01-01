import Continuation.DiracLinearODE.OpenExistence
import Continuation.DiracLinearODE.ParametricRegularity

/-! # Jointly smooth solutions of parameter-dependent linear equations

The given smooth coefficients and initial data produce one smooth family on the whole
open time interval. Existence is obtained before parameter regularity is proved.
-/

noncomputable section
open Set Function
open scoped ContDiff

namespace ODE

/-- Smooth finite-dimensional linear equations with smooth initial data have a jointly
smooth solution family on the entire open interval. The coefficients, initial data and
time interval are the original ones, and no uniform coefficient bound is required. -/
theorem exists_contDiffOn_linearODE_solution
    {P G : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
    {U : Set P} (hU : IsOpen U) {a b t₀ : ℝ} (ht₀ : t₀ ∈ Ioo a b)
    {A : P → ℝ → G →L[ℝ] G}
    (hA : ContDiffOn ℝ ∞ (uncurry A) (U ×ˢ Ioo a b))
    {z₀ : P → G} (hz₀ : ContDiffOn ℝ ∞ z₀ U) :
    ∃ Z : P → ℝ → G,
      ContDiffOn ℝ ∞ (uncurry Z) (U ×ˢ Ioo a b) ∧
      (∀ p ∈ U, Z p t₀ = z₀ p) ∧
      ∀ p ∈ U, ∀ t ∈ Ioo a b, HasDerivAt (Z p) (A p t (Z p t)) t := by
  classical
  let _ : CompleteSpace G := FiniteDimensional.complete ℝ G
  have hex (p : P) : ∃ Z : ℝ → G, p ∈ U →
      Z t₀ = z₀ p ∧ ∀ t ∈ Ioo a b, HasDerivAt Z (A p t (Z t)) t := by
    by_cases hp : p ∈ U
    · obtain ⟨Z, hZ₀, hZ⟩ := exists_linearODE_solution_on_Ioo ht₀
        (ContinuousOn.uncurry_left (a := p) hp hA.continuousOn) (z₀ p)
      exact ⟨Z, fun _ => ⟨hZ₀, hZ⟩⟩
    · exact ⟨fun _ => z₀ p, fun h => (hp h).elim⟩
  choose Z hZ using hex
  have hinit : ContDiffOn ℝ ∞ (fun p => Z p t₀) U :=
    hz₀.congr (fun p hp => (hZ p hp).1)
  have hode := fun p hp => (hZ p hp).2
  exact ⟨Z, contDiffOn_linearODE_solutions hU ht₀ hA hinit hode,
    fun p hp => (hZ p hp).1, hode⟩

end ODE
