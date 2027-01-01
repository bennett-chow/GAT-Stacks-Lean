/- Selected original producer at IndexTheory 1e3d52bee7b706c1837b2b17510d2269b178a252.
Import and receiving API adaptations are recorded separately. -/

import Continuation.DeterminantThom.Donor.OrbitLineTransitionScalar
import Continuation.DeterminantThom.Topology.Homology.ComplexConvexScalarPullback
import Continuation.DeterminantThom.Donor.OrbitLineRegionCohomology

/-! # OrbitLineConvexTransitionThom
Original integral Thom producer dependency on the actual carriers. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace IndexTheory.Index.OrbitLineConvexTransitionThom
open Set Topology Bundle OrbitPrincipalFiber OrbitAssociatedLine DifferentialGeometry.Topology
open ComplexLocalThomClass OrbitLineThomRefinement OrbitLineRegionCohomology
variable {X : Type} [MulAction Circle X] [IsCancelSMul Circle X] [TopologicalSpace X]
  [FiberBundle Circle (Fiber (X := X))] [Bundle.IsPrincipalBundle (Fiber (X := X))]
  (n : ℤ)

/-- Original region restriction of the actual chart class is the coordinate
pullback on the SAME refined native total space. -/
theorem restriction_eq_coordinate (e : Bundle.Trivialization Circle (π Circle (Fiber (X := X))))
    [MemTrivializationAtlas e] (V : Set (QuotientBase (X := X))) (hV : V ⊆ e.baseSet) :
    restriction 2 n e.baseSet V hV (OrbitLineLocalThom.localClass n e) =
      integralRelativeCohomologyMap 2 (coordinate n V e hV) (coordinate_mapsTo n V e hV)
        normalizedClass := by
  exact (LinearMap.congr_fun (integralRelativeCohomologyMap_comp 2
    (chartInclusion n V e hV) (OrbitLineLocalThom.coordinate n e)
    (chartInclusion_mapsTo n V e hV) (OrbitLineLocalThom.coordinate_mapsTo n e))
    normalizedClass).symm

/-- WHOLE original class equality on an arbitrary refinement whose actual
transition scalar lies in one genuine convex region avoiding zero. No
contractibility of the base or refinement is assumed. -/
theorem restriction_eq_of_convex_scalar
    (e d : Bundle.Trivialization Circle (π Circle (Fiber (X := X))))
    [MemTrivializationAtlas e] [MemTrivializationAtlas d]
    (V : Set (QuotientBase (X := X))) (he : V ⊆ e.baseSet) (hd : V ⊆ d.baseSet)
    (C : Set ℂ) (hC : Convex ℝ C) (hzero : (0 : ℂ) ∉ C)
    (hscalar : ∀ q ∈ V, OrbitLineTransitionScalar.scalar n e d q ∈ C)
    (c : ℂ) (hc : c ∈ C) :
    restriction 2 n e.baseSet V he (OrbitLineLocalThom.localClass n e) =
      restriction 2 n d.baseSet V hd (OrbitLineLocalThom.localClass n d) := by
  let a : C(RefinedTotal n V, ℂ) := ⟨fun p => OrbitLineTransitionScalar.scalar n e d p.val.proj,
    (OrbitLineTransitionScalar.scalar_continuousOn n e d).comp_continuous
      ((FiberBundle.continuous_proj ℂ (Line (X := X) n)).comp continuous_subtype_val)
      (fun p => ⟨he p.property, hd p.property⟩)⟩
  have hcoord : coordinate n V d hd = a * coordinate n V e he := by
    ext p
    exact OrbitLineTransitionScalar.evaluation_change n e d p.val.proj
      ⟨he p.property, hd p.property⟩ p.val.snd
  rw [restriction_eq_coordinate, restriction_eq_coordinate]
  have h := ComplexConvexScalarPullback.normalized_invariant (puncturedRefinement n V)
    (coordinate n V e he) (coordinate_mapsTo n V e he) a C hC hzero
    (fun p => hscalar p.val.proj p.property) c hc
  simpa only [← hcoord] using h.symm

end IndexTheory.Index.OrbitLineConvexTransitionThom
