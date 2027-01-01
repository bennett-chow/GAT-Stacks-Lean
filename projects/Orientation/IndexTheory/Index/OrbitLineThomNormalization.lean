import IndexTheory.Index.OrbitLineEulerPullback

noncomputable section
set_option Elab.async false
namespace IndexTheory.Index.OrbitLineThomNormalization
open Set Topology Bundle OrbitPrincipalFiber OrbitAssociatedLine OrbitLineFiberThom
open DifferentialGeometry.Topology OrbitLineEulerPullback
variable {X : Type} [MulAction Circle X] [IsCancelSMul Circle X] [TopologicalSpace X]
  [FiberBundle Circle (Fiber (X := X))] [Bundle.IsPrincipalBundle (Fiber (X := X))]

def fiberInclusion (n : ℤ) (q : QuotientBase (X := X)) :
    C(Line n q,TotalSpace ℂ (Line (X := X) n)) :=
  ⟨fun s => ⟨q,s⟩,FiberBundle.continuous_totalSpaceMk ℂ (Line n) q⟩

theorem fiberInclusion_mapsTo (n : ℤ) (q : QuotientBase (X := X)) :
    MapsTo (fiberInclusion n q) ({0}ᶜ : Set (Line n q)) (puncturedTotal n) := fun _ hs => hs

/-- A precise normalization PROPERTY of an explicitly supplied GLOBAL integral
relative class. No existence or uniqueness of such a class is assumed by this definition. -/
def IsNormalized (n : ℤ) (τ : integralRelativeCohomology 2 (puncturedTotal (X := X) n)) : Prop :=
  ∀ q : QuotientBase (X := X), integralRelativeCohomologyMap 2
    (fiberInclusion n q) (fiberInclusion_mapsTo n q) τ=fiberClass n q

/-- The actual constructed zero-character global class satisfies the property. -/
theorem zeroThom_normalized : IsNormalized (X := X) 0 OrbitLineZeroThom.thomClass :=
  fun q => OrbitLineZeroThom.thomClass_restrict_fiber q

variable {Y : Type} [MulAction Circle Y] [IsCancelSMul Circle Y] [TopologicalSpace Y]
  [FiberBundle Circle (Fiber (X := Y))] [Bundle.IsPrincipalBundle (Fiber (X := Y))]
  (j : Y → X) (hj : ∀ (z : Circle) y, j (z • y)=z • j y) (hc : Continuous j)

omit [TopologicalSpace X] [FiberBundle Circle (Fiber (X := X))]
  [Bundle.IsPrincipalBundle (Fiber (X := X))] [TopologicalSpace Y]
  [FiberBundle Circle (Fiber (X := Y))] [Bundle.IsPrincipalBundle (Fiber (X := Y))] in
theorem inverseFiber_mapsTo (n : ℤ) (q : QuotientBase (X := Y)) :
    MapsTo (toContinuousMap (OrbitLinePullback.fiberEquiv j hj n q).symm)
      ({0}ᶜ : Set (Line n q))
      ({0}ᶜ : Set (Line n (OrbitLinePullback.baseMap j hj q))) := by
  intro s hs h
  apply hs
  exact (OrbitLinePullback.fiberEquiv j hj n q).symm.injective
    (h.trans (map_zero (OrbitLinePullback.fiberEquiv j hj n q).symm).symm)

omit [TopologicalSpace X] [FiberBundle Circle (Fiber (X := X))]
  [Bundle.IsPrincipalBundle (Fiber (X := X))] [TopologicalSpace Y]
  [FiberBundle Circle (Fiber (X := Y))] [Bundle.IsPrincipalBundle (Fiber (X := Y))] in
/-- Actual inverse function restriction pulls the ambient normalized integral
fiber class back to the SAME retained generator. -/
theorem inverseFiber_class (n : ℤ) (q : QuotientBase (X := Y)) :
    integralRelativeCohomologyMap 2
      (toContinuousMap (OrbitLinePullback.fiberEquiv j hj n q).symm)
      (inverseFiber_mapsTo j hj n q)
      (fiberClass n (OrbitLinePullback.baseMap j hj q))=fiberClass n q := by
  let y : Fiber q := ⟨q.out,Quotient.out_eq q⟩
  have he : (toContinuousMap (evaluation n (OrbitLinePullback.baseMap j hj q)
      (OrbitLinePullback.fiberMap j hj q y))).comp
      (toContinuousMap (OrbitLinePullback.fiberEquiv j hj n q).symm)=
      toContinuousMap (evaluation n q y) := by
    ext s
    exact OrbitLinePullback.fiberEquiv_symm_apply j hj n q s y
  have h := integralRelativeCohomologyMap_comp 2
    (toContinuousMap (OrbitLinePullback.fiberEquiv j hj n q).symm)
    (toContinuousMap (evaluation n (OrbitLinePullback.baseMap j hj q)
      (OrbitLinePullback.fiberMap j hj q y)))
    (inverseFiber_mapsTo j hj n q)
    (evaluation_mapsTo n (OrbitLinePullback.baseMap j hj q) (OrbitLinePullback.fiberMap j hj q y))
  have hv := LinearMap.congr_fun h ComplexLocalThomClass.normalizedClass
  rw [LinearMap.comp_apply] at hv
  rw [fiberClass_eq_evaluation n q y,
    fiberClass_eq_evaluation n (OrbitLinePullback.baseMap j hj q) (OrbitLinePullback.fiberMap j hj q y)]
  simpa only [evaluationPullback,he] using hv.symm

/-- The actual continuous total-space/fiber square commutes before applying any
cohomology functor. Both fiber maps are the existing literal restriction maps. -/
theorem totalMap_fiber (n : ℤ) (q : QuotientBase (X := Y)) :
    (totalMap j hj hc n).comp (fiberInclusion n q)=
      (fiberInclusion n (OrbitLinePullback.baseMap j hj q)).comp
        (toContinuousMap (OrbitLinePullback.fiberEquiv j hj n q).symm) := rfl

/-- Restricting the pulled-back GLOBAL class to a fiber is the genuine inverse
fiber pullback of its original fiber restriction. -/
theorem restrict_pullback (n : ℤ) (q : QuotientBase (X := Y))
    (τ : integralRelativeCohomology 2 (puncturedTotal (X := X) n)) :
    integralRelativeCohomologyMap 2 (fiberInclusion n q) (fiberInclusion_mapsTo n q)
      (integralRelativeCohomologyMap 2 (totalMap j hj hc n) (totalMap_mapsTo j hj hc n) τ)=
    integralRelativeCohomologyMap 2
      (toContinuousMap (OrbitLinePullback.fiberEquiv j hj n q).symm)
      (inverseFiber_mapsTo j hj n q)
      (integralRelativeCohomologyMap 2 (fiberInclusion n (OrbitLinePullback.baseMap j hj q))
        (fiberInclusion_mapsTo n (OrbitLinePullback.baseMap j hj q)) τ) := by
  have h1 := LinearMap.congr_fun (integralRelativeCohomologyMap_comp 2
    (fiberInclusion n q) (totalMap j hj hc n)
    (fiberInclusion_mapsTo n q) (totalMap_mapsTo j hj hc n)) τ
  have h2 := LinearMap.congr_fun (integralRelativeCohomologyMap_comp 2
    (toContinuousMap (OrbitLinePullback.fiberEquiv j hj n q).symm)
    (fiberInclusion n (OrbitLinePullback.baseMap j hj q))
    (inverseFiber_mapsTo j hj n q) (fiberInclusion_mapsTo n (OrbitLinePullback.baseMap j hj q))) τ
  simp only [totalMap_fiber j hj hc n q,LinearMap.comp_apply] at h1
  simpa only [LinearMap.comp_apply] using h1.symm.trans h2

/-- Genuine naturality preserves the explicit normalization property. The
GLOBAL input class and its normalization remain hypotheses for arbitrary weight. -/
theorem pullback_normalized (n : ℤ)
    (τ : integralRelativeCohomology 2 (puncturedTotal (X := X) n))
    (hτ : IsNormalized n τ) :
    IsNormalized n (integralRelativeCohomologyMap 2 (totalMap j hj hc n)
      (totalMap_mapsTo j hj hc n) τ) := by
  intro q
  rw [restrict_pullback,hτ,inverseFiber_class]

end IndexTheory.Index.OrbitLineThomNormalization
#lint- only unusedArguments simpNF synTaut
