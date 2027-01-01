import IndexTheory.Index.OrbitLineRegionScalarInvariance
import IndexTheory.Index.OrbitLineEulerPullback
import Mathlib.Tactic.Linter

noncomputable section
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option backward.isDefEq.respectTransparency false
namespace IndexTheory.Index.OrbitLineLocalPullbackCoordinates
open Set Topology Bundle OrbitPrincipalFiber OrbitAssociatedLine DifferentialGeometry.Topology
open OrbitLineThomRefinement OrbitLineRegionCohomology
variable {X Y : Type} [MulAction Circle X] [IsCancelSMul Circle X] [TopologicalSpace X]
  [FiberBundle Circle (Fiber (X := X))] [Bundle.IsPrincipalBundle (Fiber (X := X))]
  [MulAction Circle Y] [IsCancelSMul Circle Y] [TopologicalSpace Y]
  [FiberBundle Circle (Fiber (X := Y))] [Bundle.IsPrincipalBundle (Fiber (X := Y))]
  (j : Y → X) (hj : ∀ (z : Circle) y, j (z • y)=z • j y) (hc : Continuous j)
  (n : ℤ) (d : Bundle.Trivialization Circle (π Circle (Fiber (X := Y))))
  (e : Bundle.Trivialization Circle (π Circle (Fiber (X := X))))
  [MemTrivializationAtlas d] [MemTrivializationAtlas e]

def region : Set (QuotientBase (X := Y)) :=
  d.baseSet ∩ OrbitLinePullback.baseMap j hj ⁻¹' e.baseSet

include hc in
omit [IsCancelSMul Circle X] [FiberBundle Circle (Fiber (X := X))]
  [Bundle.IsPrincipalBundle (Fiber (X := X))] [IsCancelSMul Circle Y]
  [FiberBundle Circle (Fiber (X := Y))] [Bundle.IsPrincipalBundle (Fiber (X := Y))]
  [MemTrivializationAtlas d] [MemTrivializationAtlas e] in
theorem region_open : IsOpen (region j hj d e) :=
  d.open_baseSet.inter (e.open_baseSet.preimage (OrbitLinePullback.continuous_baseMap j hj hc))

/-- Actual restricted total map between the SAME source and target native lines. -/
def chartMap : C(RefinedTotal (X := Y) n (region j hj d e),OrbitLineLocalThom.ChartTotal n e) :=
  ⟨fun p => ⟨OrbitLineTotalMap.totalMap j hj n p.val,p.property.2⟩,
    ((OrbitLineTotalMap.continuous_totalMap j hj hc n).comp continuous_subtype_val).subtype_mk _⟩

omit [MemTrivializationAtlas d] [MemTrivializationAtlas e] in
theorem chartMap_mapsTo : MapsTo (chartMap j hj hc n d e)
    (puncturedRefinement n (region j hj d e)) (OrbitLineLocalThom.puncturedChart n e) :=
  fun _ hp => OrbitLineEulerPullback.totalMap_mapsTo j hj hc n hp

/-- Genuine local comparison of the source coordinate with the target
coordinate after the actual inverse function-restriction fiber map. -/
def frameEquiv (q : QuotientBase (X := Y)) : ℂ ≃L[ℂ] ℂ :=
  (((evaluation n q (d.principalSection q)).symm).trans
    (OrbitLinePullback.fiberEquiv j hj n q).symm).trans
      (evaluation n (OrbitLinePullback.baseMap j hj q)
        (e.principalSection (OrbitLinePullback.baseMap j hj q)))

def scalar (q : QuotientBase (X := Y)) : ℂ := frameEquiv j hj n d e q 1

omit [FiberBundle Circle (Fiber (X := X))] [Bundle.IsPrincipalBundle (Fiber (X := X))]
  [FiberBundle Circle (Fiber (X := Y))] [Bundle.IsPrincipalBundle (Fiber (X := Y))]
  [MemTrivializationAtlas d] [MemTrivializationAtlas e] in
theorem scalar_ne_zero (q : QuotientBase (X := Y)) : scalar j hj n d e q ≠ 0 := by
  intro h
  have hh := (frameEquiv j hj n d e q).injective (h.trans (map_zero _).symm)
  exact one_ne_zero hh

/-- The source chart's actual unit section, constructed through its original
native restriction homeomorphism, not postulated as a continuous frame. -/
def unitSection : C(region j hj d e,RefinedTotal n (region j hj d e)) :=
  ⟨fun q => ((trivialization n d).preimageHomeomorph (s := region j hj d e) inter_subset_left).symm (q,1),
    ((trivialization n d).preimageHomeomorph (s := region j hj d e) inter_subset_left).continuous_symm.comp
      (continuous_id.prodMk continuous_const)⟩

omit [IsCancelSMul Circle X] [FiberBundle Circle (Fiber (X := X))]
  [Bundle.IsPrincipalBundle (Fiber (X := X))] [MemTrivializationAtlas e] in
theorem unitSection_val (q : region j hj d e) :
    (unitSection j hj n d e q).val =
      (⟨q.val,(evaluation n q.val (d.principalSection q.val)).symm 1⟩ :
        TotalSpace ℂ (Line (X := Y) n)) := rfl

include hc in
theorem scalar_continuousOn : ContinuousOn (scalar j hj n d e) (region j hj d e) := by
  rw [continuousOn_iff_continuous_domRestrict]
  have hh := ((OrbitLineLocalThom.coordinate n e).continuous.comp
    (chartMap j hj hc n d e).continuous).comp (unitSection j hj n d e).continuous
  exact hh

theorem coordinate_change (p : RefinedTotal n (region j hj d e)) :
    OrbitLineLocalThom.coordinate n e (chartMap j hj hc n d e p) =
      scalar j hj n d e p.val.proj *
        coordinate n (region j hj d e) d inter_subset_left p := by
  let A := frameEquiv j hj n d e p.val.proj
  let z := evaluation n p.val.proj (d.principalSection p.val.proj) p.val.snd
  have h : A z = A 1 * z := by
    calc
      A z = A (z • (1:ℂ)) := by simp
      _ = z • A 1 := A.map_smulₛₗ z 1
      _ = A 1 * z := mul_comm _ _
  simp only [A,z,frameEquiv,ContinuousLinearEquiv.trans_apply,
    ContinuousLinearEquiv.symm_apply_apply] at h
  exact h

/-- Original local Thom pullback along the genuine native associated-line map
agrees with the source class on the WHOLE actual source/target chart overlap. -/
theorem localClass_pullback :
    integralRelativeCohomologyMap 2 (chartMap j hj hc n d e)
        (chartMap_mapsTo j hj hc n d e) (OrbitLineLocalThom.localClass n e) =
      restriction 2 n d.baseSet (region j hj d e) inter_subset_left
        (OrbitLineLocalThom.localClass n d) := by
  have hcomp := LinearMap.congr_fun (integralRelativeCohomologyMap_comp 2
    (chartMap j hj hc n d e) (OrbitLineLocalThom.coordinate n e)
    (chartMap_mapsTo j hj hc n d e) (OrbitLineLocalThom.coordinate_mapsTo n e))
    ComplexLocalThomClass.normalizedClass
  have h := OrbitLineRegionScalarInvariance.coordinate_class_invariant n d (region j hj d e)
    (region_open j hj hc d e) inter_subset_left (scalar j hj n d e)
    (scalar_continuousOn j hj hc n d e) (fun q _ => scalar_ne_zero j hj n d e q)
    ((OrbitLineLocalThom.coordinate n e).comp (chartMap j hj hc n d e))
    ((OrbitLineLocalThom.coordinate_mapsTo n e).comp (chartMap_mapsTo j hj hc n d e))
    (coordinate_change j hj hc n d e)
  exact hcomp.symm.trans h

end IndexTheory.Index.OrbitLineLocalPullbackCoordinates
#lint- only unusedArguments simpNF checkType synTaut
