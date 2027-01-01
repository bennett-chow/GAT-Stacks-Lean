import Continuation.DiracLinearODE.SmoothExistence
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-! # Smooth fundamental operators for the original linear equation

The equation is solved in the original continuous-linear-map space. Uniqueness
prevents a nonzero vector from entering the kernel, and finite dimensionality then
supplies the canonical continuous inverse.
-/

noncomputable section
open Set Function
open scoped ContDiff

namespace ODE

private theorem linearODE_fundamental_injective
    {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {A : ℝ → G →L[ℝ] G} {Φ : ℝ → G →L[ℝ] G} {a b t₀ : ℝ}
    (ht₀ : t₀ ∈ Ioo a b) (hA : ContinuousOn A (Ioo a b))
    (hinit : Φ t₀ = ContinuousLinearMap.id ℝ G)
    (hΦ : ∀ s ∈ Ioo a b, HasDerivAt Φ ((A s).comp (Φ s)) s)
    {t : ℝ} (ht : t ∈ Ioo a b) : Injective (Φ t) := by
  have hker (v : G) (hv : Φ t v = 0) : v = 0 := by
    have hval : ∀ s ∈ Ioo a b,
        HasDerivAt (fun r => Φ r v) (A s (Φ s v)) s := by
      intro s hs
      simpa only [ContinuousLinearMap.comp_apply, map_zero, add_zero] using
        (hΦ s hs).clm_apply (hasDerivAt_const s v)
    have hzero : ∀ s ∈ Ioo a b,
        HasDerivAt (fun _ : ℝ => (0 : G)) (A s 0) s := by
      intro s _
      simpa only [map_zero] using hasDerivAt_const s (0 : G)
    have heq := linearODE_unique_on_Ioo ht hA hval hzero hv ht₀
    simpa only [hinit, ContinuousLinearMap.id_apply] using heq
  intro v w hvw
  apply sub_eq_zero.mp
  exact hker (v - w) (by simp only [map_sub, hvw, sub_self])

/-- Smooth finite-dimensional linear equations admit a jointly smooth fundamental
operator family with the prescribed identity initial value. Each operator is
invertible on the original space, and its canonical inverse is jointly smooth on
the same parameter/time domain. -/
theorem exists_contDiffOn_linearODE_fundamental
    {P G : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
    {U : Set P} (hU : IsOpen U) {a b t₀ : ℝ} (ht₀ : t₀ ∈ Ioo a b)
    {A : P → ℝ → G →L[ℝ] G}
    (hA : ContDiffOn ℝ ∞ (uncurry A) (U ×ˢ Ioo a b)) :
    ∃ Φ : P → ℝ → G →L[ℝ] G,
      ContDiffOn ℝ ∞ (uncurry Φ) (U ×ˢ Ioo a b) ∧
      (∀ p ∈ U, Φ p t₀ = ContinuousLinearMap.id ℝ G) ∧
      (∀ p ∈ U, ∀ t ∈ Ioo a b,
        HasDerivAt (Φ p) ((A p t).comp (Φ p t)) t) ∧
      (∀ p ∈ U, ∀ t ∈ Ioo a b, (Φ p t).IsInvertible) ∧
      ContDiffOn ℝ ∞ (fun q : P × ℝ => (Φ q.1 q.2).inverse) (U ×ˢ Ioo a b) := by
  classical
  let _ : CompleteSpace G := FiniteDimensional.complete ℝ G
  let B : P → ℝ → (G →L[ℝ] G) →L[ℝ] (G →L[ℝ] G) :=
    fun p t => ContinuousLinearMap.compL ℝ G G G (A p t)
  have hB : ContDiffOn ℝ ∞ (uncurry B) (U ×ˢ Ioo a b) :=
    (ContinuousLinearMap.compL ℝ G G G).contDiff.comp_contDiffOn hA
  obtain ⟨Φ, hΦsmooth, hΦinit, hΦodeB⟩ :=
    exists_contDiffOn_linearODE_solution (G := G →L[ℝ] G) hU ht₀ hB
      (z₀ := fun _ => ContinuousLinearMap.id ℝ G) contDiffOn_const
  have hΦode : ∀ p ∈ U, ∀ t ∈ Ioo a b,
      HasDerivAt (Φ p) ((A p t).comp (Φ p t)) t := by
    simpa only [B, ContinuousLinearMap.compL_apply] using hΦodeB
  have hΦinv : ∀ p ∈ U, ∀ t ∈ Ioo a b, (Φ p t).IsInvertible := by
    intro p hp t ht
    have hinj : Injective (Φ p t) := linearODE_fundamental_injective ht₀
      (ContinuousOn.uncurry_left (a := p) hp hA.continuousOn)
      (hΦinit p hp) (hΦode p hp) ht
    have hsurj : Surjective (Φ p t) :=
      LinearMap.surjective_of_injective (f := (Φ p t).toLinearMap) hinj
    refine ⟨(LinearEquiv.ofBijective (Φ p t).toLinearMap
      ⟨hinj, hsurj⟩).toContinuousLinearEquiv, ?_⟩
    ext v
    rfl
  refine ⟨Φ, hΦsmooth, hΦinit, hΦode, hΦinv, ?_⟩
  intro q hq
  exact (hΦinv q.1 hq.1 q.2 hq.2).contDiffAt_map_inverse.comp_contDiffWithinAt
    q (hΦsmooth q hq)

end ODE
