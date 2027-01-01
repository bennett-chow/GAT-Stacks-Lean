/- Selected original producer at IndexTheory 1e3d52bee7b706c1837b2b17510d2269b178a252.
Import and receiving API adaptations are recorded separately. -/

import Continuation.DeterminantThom.Donor.OrbitAssociatedLine
import Continuation.DeterminantThom.Topology.Homology.ComplexLocalThomClass
import DifferentialGeometry.External.CanonicalTopology.Topology.Homology.CochainExcision

/-! # OrbitLineFiberThom
Original integral Thom producer dependency on the actual carriers. -/

noncomputable section
namespace IndexTheory.Index.OrbitLineFiberThom
open Set Topology Bundle OrbitPrincipalFiber OrbitAssociatedLine
open DifferentialGeometry.Topology ComplexLocalThomClass
-- The inherited integral cochain functor in this statement uses Type 0.
variable {X : Type} [MulAction Circle X] [IsCancelSMul Circle X]

/-- Evaluation preserves the actual complement of zero, by its proved injectivity. -/
theorem evaluation_mapsTo (n : ℤ) (q : QuotientBase (X := X)) (x : Fiber q) :
    MapsTo (ContinuousMap.ofClass (evaluation n q x)) ({0}ᶜ : Set (Line n q)) puncturedPlane := by
  intro s hs h
  apply hs
  exact (evaluation n q x).injective (h.trans (map_zero (evaluation n q x)).symm)

/-- Pullback on the ORIGINAL integral relative cohomology of the actual line fiber. -/
def evaluationPullback (n : ℤ) (q : QuotientBase (X := X)) (x : Fiber q) :=
  integralRelativeCohomologyMap 2 (ContinuousMap.ofClass (evaluation n q x)) (evaluation_mapsTo
    n q x)

theorem evaluationPullback_bijective (n : ℤ) (q : QuotientBase (X := X)) (x : Fiber q) :
    Function.Bijective (evaluationPullback n q x) := by
  let e := evaluation n q x
  have hi : (ContinuousMap.ofClass e) '' ({0} : Set (Line n q)) = ({0} : Set ℂ) := by
    rw [image_singleton]
    change {e 0} = ({0} : Set ℂ)
    rw [map_zero]
  have hc : IsClosed ((ContinuousMap.ofClass e) '' ({0} : Set (Line n q))) := by
    rw [hi]
    exact isClosed_singleton
  have h := integralRelativeCohomologyMap_bijective_of_isOpenEmbedding_of_isClosed_image
    2 (ContinuousMap.ofClass e) e.toHomeomorph.isOpenEmbedding {0} hc
  have H : ∀ hmap : MapsTo (ContinuousMap.ofClass e) ({0}ᶜ : Set (Line n q))
      ((ContinuousMap.ofClass e) '' ({0} : Set (Line n q)))ᶜ,
      Function.Bijective (integralRelativeCohomologyMap 2 (ContinuousMap.ofClass e) hmap) :=
        fun _ => h
  rw [hi] at H
  exact H (evaluation_mapsTo n q x)

/-- Changing the genuine orbit representative changes evaluation by its actual
nonzero complex character, with the exact integer-weight convention. -/
theorem evaluation_change (n : ℤ) (q : QuotientBase (X := X)) (x y : Fiber q) :
    ContinuousMap.ofClass (evaluation n q y) =
      (ContinuousMap.ofClass ((scalarEquiv (((y /ₛ x : Circle) : ℂ)^n)
        (zpow_ne_zero _ (Circle.coe_ne_zero _))).restrictScalars ℝ)).comp
        (ContinuousMap.ofClass (evaluation n q x)) := by
  ext s
  have h := map_smulₛₗ s (y /ₛ x : Circle) x
  change s y = (((y /ₛ x : Circle) : ℂ)^n)*s x
  change s ((y /ₛ x : Circle) • x) = (((y /ₛ x : Circle) : ℂ)^n)*s x at h
  rwa [sdiv_smul] at h

/-- The actual normalized local class does not depend on an orbit representative.
This is fiberwise invariance, not a global Thom gluing theorem. -/
theorem evaluationPullback_normalized_independent
    (n : ℤ) (q : QuotientBase (X := X)) (x y : Fiber q) :
    evaluationPullback n q x normalizedClass = evaluationPullback n q y normalizedClass := by
  let z : ℂ := ((y /ₛ x : Circle) : ℂ)^n
  have hz : z ≠ 0 := zpow_ne_zero _ (Circle.coe_ne_zero _)
  have h := integralRelativeCohomologyMap_comp 2
    (ContinuousMap.ofClass (evaluation n q x))
    (ContinuousMap.ofClass ((scalarEquiv z hz).restrictScalars ℝ))
    (evaluation_mapsTo n q x) (scalarEquiv_mapsTo_punctured z hz)
  have hval := LinearMap.congr_fun h normalizedClass
  rw [LinearMap.comp_apply, normalizedClass_invariant_complex_scalar] at hval
  simpa only [evaluationPullback, evaluation_change n q x y] using hval.symm

/-- A genuine original integral local class on each ACTUAL equivariant-function
line fiber. The representative used in the definition is irrelevant by theorem. -/
def fiberClass (n : ℤ) (q : QuotientBase (X := X)) :
    integralRelativeCohomology 2 ({0}ᶜ : Set (Line n q)) :=
  evaluationPullback n q ⟨q.out, Quotient.out_eq q⟩ normalizedClass

theorem fiberClass_eq_evaluation (n : ℤ) (q : QuotientBase (X := X)) (x : Fiber q) :
    fiberClass n q = evaluationPullback n q x normalizedClass :=
  evaluationPullback_normalized_independent n q _ x

/-- Actual fiber relative cohomology is normalized against the original local
complex-plane cap/augmentation generator. -/
def fiberClassEquiv (n : ℤ) (q : QuotientBase (X := X)) :
    integralRelativeCohomology 2 ({0}ᶜ : Set (Line n q)) ≃ₗ[ℤ] ℤ :=
  (LinearEquiv.ofBijective (evaluationPullback n q ⟨q.out, Quotient.out_eq q⟩)
    (evaluationPullback_bijective n q _)).symm.trans localClassEquiv

theorem fiberClassEquiv_fiberClass (n : ℤ) (q : QuotientBase (X := X)) :
    fiberClassEquiv n q (fiberClass n q) = 1 := by
  let e := LinearEquiv.ofBijective (evaluationPullback n q ⟨q.out, Quotient.out_eq q⟩)
    (evaluationPullback_bijective n q ⟨q.out, Quotient.out_eq q⟩)
  change localClassEquiv (e.symm (e normalizedClass)) = 1
  rw [LinearEquiv.symm_apply_apply]
  exact localClassEquiv_normalizedClass

theorem fiberClass_ne_zero (n : ℤ) (q : QuotientBase (X := X)) : fiberClass n q ≠ 0 := by
  intro h
  have h1 := fiberClassEquiv_fiberClass n q
  rw [h, map_zero] at h1
  exact zero_ne_one h1

end IndexTheory.Index.OrbitLineFiberThom
