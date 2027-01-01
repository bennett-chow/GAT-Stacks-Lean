import IndexTheory.Index.OrbitLinePullbackHomeomorph
import IndexTheory.Index.OrbitLinePullback
import IndexTheory.Index.ComplexLocalThomClass
import DifferentialGeometry.External.CanonicalTopology.Topology.Homology.CochainExcision

noncomputable section
set_option Elab.async false
namespace IndexTheory.Index.OrbitLineFiberThom
open Set Topology Bundle OrbitPrincipalFiber OrbitAssociatedLine
open DifferentialGeometry.Topology ComplexLocalThomClass
-- The inherited integral cochain functor in this statement uses Type 0.
variable {X : Type} [MulAction Circle X] [IsCancelSMul Circle X]

/-- Evaluation preserves the actual complement of zero, by its proved injectivity. -/
theorem evaluation_mapsTo (n : ℤ) (q : QuotientBase (X := X)) (x : Fiber q) :
    MapsTo (toContinuousMap (evaluation n q x)) ({0}ᶜ : Set (Line n q)) puncturedPlane := by
  intro s hs h
  apply hs
  exact (evaluation n q x).injective (h.trans (map_zero (evaluation n q x)).symm)

/-- Pullback on the ORIGINAL integral relative cohomology of the actual line fiber. -/
def evaluationPullback (n : ℤ) (q : QuotientBase (X := X)) (x : Fiber q) :=
  integralRelativeCohomologyMap 2 (toContinuousMap (evaluation n q x)) (evaluation_mapsTo n q x)

theorem evaluationPullback_bijective (n : ℤ) (q : QuotientBase (X := X)) (x : Fiber q) :
    Function.Bijective (evaluationPullback n q x) := by
  let e := evaluation n q x
  have hi : (toContinuousMap e) '' ({0} : Set (Line n q))=({0} : Set ℂ) := by
    rw [image_singleton]
    change {e 0}=({0} : Set ℂ)
    rw [map_zero]
  have hc : IsClosed ((toContinuousMap e) '' ({0} : Set (Line n q))) := by
    rw [hi]
    exact isClosed_singleton
  have h := integralRelativeCohomologyMap_bijective_of_isOpenEmbedding_of_isClosed_image
    2 (toContinuousMap e) e.toHomeomorph.isOpenEmbedding {0} hc
  have H : ∀ hmap : MapsTo (toContinuousMap e) ({0}ᶜ : Set (Line n q))
      ((toContinuousMap e) '' ({0} : Set (Line n q)))ᶜ,
      Function.Bijective (integralRelativeCohomologyMap 2 (toContinuousMap e) hmap) := fun _ => h
  rw [hi] at H
  exact H (evaluation_mapsTo n q x)

/-- Changing the genuine orbit representative changes evaluation by its actual
nonzero complex character, with the exact integer-weight convention. -/
theorem evaluation_change (n : ℤ) (q : QuotientBase (X := X)) (x y : Fiber q) :
    toContinuousMap (evaluation n q y)=
      (toContinuousMap ((scalarEquiv (((y /ₛ x : Circle):ℂ)^n)
        (zpow_ne_zero _ (Circle.coe_ne_zero _))).restrictScalars ℝ)).comp
        (toContinuousMap (evaluation n q x)) := by
  ext s
  have h := map_smulₛₗ s (y /ₛ x : Circle) x
  change s y=(((y /ₛ x : Circle):ℂ)^n)*s x
  change s ((y /ₛ x : Circle) • x)=(((y /ₛ x : Circle):ℂ)^n)*s x at h
  rwa [sdiv_smul] at h

/-- The actual normalized local class does not depend on an orbit representative.
This is fiberwise invariance, not a global Thom gluing theorem. -/
theorem evaluationPullback_normalized_independent
    (n : ℤ) (q : QuotientBase (X := X)) (x y : Fiber q) :
    evaluationPullback n q x normalizedClass=evaluationPullback n q y normalizedClass := by
  let z : ℂ := ((y /ₛ x : Circle):ℂ)^n
  have hz : z≠0 := zpow_ne_zero _ (Circle.coe_ne_zero _)
  have h := integralRelativeCohomologyMap_comp 2
    (toContinuousMap (evaluation n q x))
    (toContinuousMap ((scalarEquiv z hz).restrictScalars ℝ))
    (evaluation_mapsTo n q x) (scalarEquiv_mapsTo_punctured z hz)
  have hval := LinearMap.congr_fun h normalizedClass
  rw [LinearMap.comp_apply,normalizedClass_invariant_complex_scalar] at hval
  simpa only [evaluationPullback, evaluation_change n q x y] using hval.symm

/-- A genuine original integral local class on each ACTUAL equivariant-function
line fiber. The representative used in the definition is irrelevant by theorem. -/
def fiberClass (n : ℤ) (q : QuotientBase (X := X)) :
    integralRelativeCohomology 2 ({0}ᶜ : Set (Line n q)) :=
  evaluationPullback n q ⟨q.out,Quotient.out_eq q⟩ normalizedClass

theorem fiberClass_eq_evaluation (n : ℤ) (q : QuotientBase (X := X)) (x : Fiber q) :
    fiberClass n q=evaluationPullback n q x normalizedClass :=
  evaluationPullback_normalized_independent n q _ x

/-- Actual fiber relative cohomology is normalized against the original local
complex-plane cap/augmentation generator. -/
def fiberClassEquiv (n : ℤ) (q : QuotientBase (X := X)) :
    integralRelativeCohomology 2 ({0}ᶜ : Set (Line n q)) ≃ₗ[ℤ] ℤ :=
  (LinearEquiv.ofBijective (evaluationPullback n q ⟨q.out,Quotient.out_eq q⟩)
    (evaluationPullback_bijective n q _)).symm.trans localClassEquiv

theorem fiberClassEquiv_fiberClass (n : ℤ) (q : QuotientBase (X := X)) :
    fiberClassEquiv n q (fiberClass n q)=1 := by
  let e := LinearEquiv.ofBijective (evaluationPullback n q ⟨q.out,Quotient.out_eq q⟩)
    (evaluationPullback_bijective n q ⟨q.out,Quotient.out_eq q⟩)
  change localClassEquiv (e.symm (e normalizedClass))=1
  rw [LinearEquiv.symm_apply_apply]
  exact localClassEquiv_normalizedClass

theorem fiberClass_ne_zero (n : ℤ) (q : QuotientBase (X := X)) : fiberClass n q≠0 := by
  intro h
  have h1 := fiberClassEquiv_fiberClass n q
  rw [h,map_zero] at h1
  exact zero_ne_one h1


section Restriction
variable {Y : Type} [MulAction Circle Y] [IsCancelSMul Circle Y]
  (j : Y → X) (hj : ∀ (z : Circle) y, j (z • y)=z • j y)

/-- Genuine line restriction preserves the actual punctured fibers. -/
theorem restriction_mapsTo (n : ℤ) (q : QuotientBase (X := Y)) :
    MapsTo (toContinuousMap (OrbitLinePullback.fiberEquiv j hj n q))
      ({0}ᶜ : Set (Line n (OrbitLinePullback.baseMap j hj q)))
      ({0}ᶜ : Set (Line n q)) := by
  intro s hs h
  apply hs
  exact (OrbitLinePullback.fiberEquiv j hj n q).injective
    (h.trans (map_zero (OrbitLinePullback.fiberEquiv j hj n q)).symm)

/-- The normalized genuine integral local classes commute with actual equivariant
function restriction. This is fiberwise naturality; global Thom gluing is separate. -/
theorem fiberClass_naturality (n : ℤ) (q : QuotientBase (X := Y)) :
    integralRelativeCohomologyMap 2
      (toContinuousMap (OrbitLinePullback.fiberEquiv j hj n q))
      (restriction_mapsTo j hj n q) (fiberClass n q)=
        fiberClass n (OrbitLinePullback.baseMap j hj q) := by
  let y : Fiber q := ⟨q.out,Quotient.out_eq q⟩
  have hc : (toContinuousMap (evaluation n q y)).comp
      (toContinuousMap (OrbitLinePullback.fiberEquiv j hj n q))=
      toContinuousMap (evaluation n (OrbitLinePullback.baseMap j hj q)
        (OrbitLinePullback.fiberMap j hj q y)) := by
    ext s
    exact OrbitLinePullback.fiberEquiv_apply j hj n q s y
  have h := integralRelativeCohomologyMap_comp 2
    (toContinuousMap (OrbitLinePullback.fiberEquiv j hj n q))
    (toContinuousMap (evaluation n q y))
    (restriction_mapsTo j hj n q) (evaluation_mapsTo n q y)
  have hv := LinearMap.congr_fun h normalizedClass
  rw [LinearMap.comp_apply] at hv
  rw [fiberClass_eq_evaluation n q y,
    fiberClass_eq_evaluation n (OrbitLinePullback.baseMap j hj q)
      (OrbitLinePullback.fiberMap j hj q y)]
  simpa only [evaluationPullback,hc] using hv.symm
end Restriction

end IndexTheory.Index.OrbitLineFiberThom
#lint- only unusedArguments simpNF synTaut
