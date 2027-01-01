/- Selected original producer at IndexTheory 1e3d52bee7b706c1837b2b17510d2269b178a252.
Import and receiving API adaptations are recorded separately. -/

import Continuation.DeterminantThom.Donor.OrbitLineThomRefinement

/-! # OrbitLineTransitionScalar
Original integral Thom producer dependency on the actual carriers. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace IndexTheory.Index.OrbitLineTransitionScalar
open Set Topology Bundle OrbitPrincipalFiber OrbitAssociatedLine
variable {X : Type} [MulAction Circle X] [IsCancelSMul Circle X] [TopologicalSpace X]
  [FiberBundle Circle (Fiber (X := X))] [Bundle.IsPrincipalBundle (Fiber (X := X))]
  (n : ℤ) (e d : Bundle.Trivialization Circle (π Circle (Fiber (X := X))))
  [MemTrivializationAtlas e] [MemTrivializationAtlas d]

/-- Actual native complex-linear transition evaluated at one. -/
def scalar (q : QuotientBase (X := X)) : ℂ :=
  (Bundle.Trivialization.coordChangeL ℂ (trivialization n e) (trivialization n d) q) 1

theorem scalar_eq (q : QuotientBase (X := X)) (hq : q ∈ e.baseSet ∩ d.baseSet) :
    scalar n e d q = ((d.principalSection q /ₛ e.principalSection q : Circle) : ℂ)^n := by
  simp only [scalar, coordChange n e d q hq 1, mul_one]

theorem scalar_continuousOn : ContinuousOn (scalar n e d) (e.baseSet ∩ d.baseSet) := by
  have h := (IndexTheory.Donaldson.ComplexHopfAtlas.continuous_circleCharacter n).comp_continuousOn
    (e.continuousOn_principalSection_sdiv d)
  have hh := h.clm_apply (continuousOn_const (c := (1 : ℂ)))
  apply hh.congr
  intro q hq
  rw [scalar_eq n e d q hq]
  change (((d.principalSection q /ₛ e.principalSection q : Circle) : ℂ)^n) =
    (((d.principalSection q /ₛ e.principalSection q : Circle) : ℂ)^n)*1
  exact (mul_one _).symm

theorem scalar_ne_zero (q : QuotientBase (X := X)) (hq : q ∈ e.baseSet ∩ d.baseSet) :
    scalar n e d q ≠ 0 := by
  rw [scalar_eq n e d q hq]
  exact zpow_ne_zero _ (Circle.coe_ne_zero _)

/-- The transition relation holds on the original equivariant-function fiber. -/
theorem evaluation_change (q : QuotientBase (X := X)) (hq : q ∈ e.baseSet ∩ d.baseSet)
    (s : Line n q) :
    evaluation n q (d.principalSection q) s =
      scalar n e d q * evaluation n q (e.principalSection q) s := by
  rw [scalar_eq n e d q hq]
  have h := map_smulₛₗ s (d.principalSection q /ₛ e.principalSection q : Circle)
    (e.principalSection q)
  change s ((d.principalSection q /ₛ e.principalSection q : Circle) • e.principalSection q) =
    (((d.principalSection q /ₛ e.principalSection q : Circle) : ℂ)^n) *
      s (e.principalSection q) at h
  rwa [sdiv_smul] at h

end IndexTheory.Index.OrbitLineTransitionScalar
