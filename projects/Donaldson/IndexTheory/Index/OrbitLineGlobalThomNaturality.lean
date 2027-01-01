import IndexTheory.Index.OrbitLineLocalPullbackCoordinates
import IndexTheory.Index.OrbitLineConstructedEulerClass
import Mathlib.Tactic.Linter

noncomputable section
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option backward.isDefEq.respectTransparency false
namespace IndexTheory.Index.OrbitLineGlobalThomNaturality
open Set Topology Bundle OrbitPrincipalFiber OrbitAssociatedLine DifferentialGeometry.Topology
open OrbitLineGlobalClassGluing OrbitLineGlobalThomConstruction OrbitLineThomRefinement
open OrbitLineRegionCohomology OrbitLineFiniteClassUniqueness OrbitLineMayerVietoris
open OrbitLineLocalPullbackCoordinates
variable {X Y : Type} [MulAction Circle X] [IsCancelSMul Circle X] [TopologicalSpace X]
  [FiberBundle Circle (Fiber (X := X))] [Bundle.IsPrincipalBundle (Fiber (X := X))]
  [MulAction Circle Y] [IsCancelSMul Circle Y] [TopologicalSpace Y]
  [FiberBundle Circle (Fiber (X := Y))] [Bundle.IsPrincipalBundle (Fiber (X := Y))]
  (j : Y → X) (hj : ∀ (z : Circle) y, j (z • y)=z • j y) (hc : Continuous j)
  (n : ℤ)

/-- Restriction of the genuine total-space pullback commutes with the actual
source/target chart map, before any local class identification. -/
theorem restriction_pullback
    (d : Bundle.Trivialization Circle (π Circle (Fiber (X := Y))))
    (e : Bundle.Trivialization Circle (π Circle (Fiber (X := X))))
    (τ : integralRelativeCohomology 2 (OrbitLineSmallPair.puncturedTotal (X := X) n)) :
    globalRestriction 2 n (region j hj d e)
        (integralRelativeCohomologyMap 2 (OrbitLineEulerPullback.totalMap j hj hc n)
          (OrbitLineEulerPullback.totalMap_mapsTo j hj hc n) τ) =
      integralRelativeCohomologyMap 2 (chartMap j hj hc n d e)
        (chartMap_mapsTo j hj hc n d e) (globalRestriction 2 n e.baseSet τ) := by
  let a : C(RefinedTotal (X := Y) n (region j hj d e),OrbitLineSmallPair.NativeTotal (X := Y) n) :=
    ⟨Subtype.val,continuous_subtype_val⟩
  let b : C(OrbitLineLocalThom.ChartTotal n e,OrbitLineSmallPair.NativeTotal (X := X) n) :=
    ⟨Subtype.val,continuous_subtype_val⟩
  have ha : MapsTo a (puncturedRefinement n (region j hj d e))
      (OrbitLineSmallPair.puncturedTotal n) := fun _ h => h
  have hb : MapsTo b (OrbitLineLocalThom.puncturedChart n e)
      (OrbitLineSmallPair.puncturedTotal n) := fun _ h => h
  have h₁ := LinearMap.congr_fun (integralRelativeCohomologyMap_comp 2 a
    (OrbitLineEulerPullback.totalMap j hj hc n) ha (OrbitLineEulerPullback.totalMap_mapsTo j hj hc n)) τ
  have h₂ := LinearMap.congr_fun (integralRelativeCohomologyMap_comp 2
    (chartMap j hj hc n d e) b (chartMap_mapsTo j hj hc n d e) hb) τ
  exact h₁.symm.trans h₂

/-- Actual nested region restriction equals original full-pair restriction. -/
theorem restriction_global (U V : Set (QuotientBase (X := Y))) (h : V ⊆ U)
    (τ : integralRelativeCohomology 2 (OrbitLineSmallPair.puncturedTotal (X := Y) n)) :
    restriction 2 n U V h (globalRestriction 2 n U τ) = globalRestriction 2 n V τ := by
  exact (LinearMap.congr_fun (integralRelativeCohomologyMap_comp 2
    (IntegralRelativeRegionCohomology.inclusion (totalSet n U) (totalSet n V) (preimage_mono h))
    (singularSubspaceInclusion (totalSet n U))
    (show MapsTo _ (puncturedRefinement n V) (puncturedRefinement n U) from fun _ hp => hp)
    (show MapsTo _ (puncturedRefinement n U) (OrbitLineSmallPair.puncturedTotal n) from fun _ hp => hp)) τ).symm

/-- A finite target chart cover and actual local coordinate comparison prove
the original pullback class has the prescribed WHOLE source-chart restriction. -/
theorem thom_pullback_restrict_chart [CompactSpace (QuotientBase (X := X))]
    (d : Bundle.Trivialization Circle (π Circle (Fiber (X := Y))))
    [MemTrivializationAtlas d] :
    globalRestriction 2 n d.baseSet
        (integralRelativeCohomologyMap 2 (OrbitLineEulerPullback.totalMap j hj hc n)
          (OrbitLineEulerPullback.totalMap_mapsTo j hj hc n) (thomClass n)) =
      OrbitLineLocalThom.localClass n d := by
  let e := fun q : QuotientBase (X := X) => trivializationAt Circle (Fiber (X := X)) q
  have hcX : (univ : Set (QuotientBase (X := X))) ⊆ ⋃ q, (e q).baseSet := by
    intro q _
    exact mem_iUnion.mpr ⟨q,FiberBundle.mem_baseSet_trivializationAt Circle (Fiber (X := X)) q⟩
  obtain ⟨t,ht⟩ := isCompact_univ.elim_finite_subcover (fun q => (e q).baseSet)
    (fun q => (e q).open_baseSet) hcX
  let U := fun q : QuotientBase (X := X) => region j hj d (e q)
  have hU : ∀ q, IsOpen (U q) := fun q => region_open j hj hc d (e q)
  have hsub : ∀ q, U q ⊆ d.baseSet := fun _ => inter_subset_left
  have hcover : unionSet U t = d.baseSet := by
    ext q
    constructor
    · intro h
      obtain ⟨i,hi⟩ := mem_iUnion.mp h
      obtain ⟨_,hi⟩ := mem_iUnion.mp hi
      exact hi.1
    · intro hq
      obtain ⟨i,hi⟩ := mem_iUnion.mp (ht (mem_univ (OrbitLinePullback.baseMap j hj q)))
      obtain ⟨hit,hi⟩ := mem_iUnion.mp hi
      exact mem_iUnion.mpr ⟨i,mem_iUnion.mpr ⟨hit,⟨hq,hi⟩⟩⟩
  have hdetect := finite_detect n U hU (fun _ => d) hsub t
  rw [hcover] at hdetect
  apply hdetect
  intro i _hi hUi
  rw [restriction_global,restriction_pullback,
    OrbitLineGlobalThomChartIndependence.thomClass_restrict_chart]
  exact localClass_pullback j hj hc n d (e i)

/-- Naturality of the CONSTRUCTED global original integral Thom class for
actual continuous equivariant maps. Source and target retain their native
associated-line carriers and the same integer weight. -/
theorem thomClass_naturality [CompactSpace (QuotientBase (X := X))]
    [CompactSpace (QuotientBase (X := Y))] :
    integralRelativeCohomologyMap 2 (OrbitLineEulerPullback.totalMap j hj hc n)
        (OrbitLineEulerPullback.totalMap_mapsTo j hj hc n) (thomClass (X := X) n) =
      thomClass (X := Y) n := by
  apply OrbitLineConstructedEulerClass.thomClass_eq_of_chart_restrictions n
  intro q
  exact thom_pullback_restrict_chart j hj hc n (trivializationAt Circle (Fiber (X := Y)) q)

/-- Consequently the constructed integral zero-section class is natural on
the SAME original quotient map, with no supplied-global-class premise. -/
theorem eulerClass_naturality [CompactSpace (QuotientBase (X := X))]
    [CompactSpace (QuotientBase (X := Y))] :
    OrbitLineConstructedEulerClass.eulerClass (X := Y) n =
      integralSingularCohomologyMap 2 (OrbitLineEulerPullback.baseMap j hj hc)
        (OrbitLineConstructedEulerClass.eulerClass (X := X) n) := by
  have h := OrbitLineEulerPullback.eulerMap_naturality j hj hc n (thomClass (X := X) n)
  rw [thomClass_naturality j hj hc n] at h
  exact h

end IndexTheory.Index.OrbitLineGlobalThomNaturality
#lint- only unusedArguments simpNF checkType synTaut
