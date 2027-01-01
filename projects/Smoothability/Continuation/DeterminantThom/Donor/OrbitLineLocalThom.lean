/- Selected original producer at IndexTheory 1e3d52bee7b706c1837b2b17510d2269b178a252.
Import and receiving API adaptations are recorded separately. -/

import Continuation.DeterminantThom.Donor.OrbitLineFiberThom

/-! # OrbitLineLocalThom
Original integral Thom producer dependency on the actual carriers. -/

noncomputable section
namespace IndexTheory.Index.OrbitLineLocalThom
open Set Topology Bundle OrbitPrincipalFiber OrbitAssociatedLine OrbitLineFiberThom
open DifferentialGeometry.Topology ComplexLocalThomClass
variable {X : Type} [MulAction Circle X] [IsCancelSMul Circle X] [TopologicalSpace X]
  [FiberBundle Circle (Fiber (X := X))] [Bundle.IsPrincipalBundle (Fiber (X := X))]
  (n : ℤ) (e : Bundle.Trivialization Circle (π Circle (Fiber (X := X))))
  [MemTrivializationAtlas e]

/-- The actual native associated-line total space over an original principal chart. -/
abbrev ChartTotal := {p : TotalSpace ℂ (Line (X := X) n) // p.proj ∈ e.baseSet}

/-- Genuine principal-section evaluation, continuous in the native total topology. -/
def coordinate : C(ChartTotal n e, ℂ) :=
  ⟨fun p => p.val.2 (e.principalSection p.val.proj),
    continuous_snd.comp ((trivialization n e).continuousOn.comp_continuous
      continuous_subtype_val (fun p => (trivialization n e).mem_source.mpr p.property))⟩

/-- The actual complement of the zero section on this chart. -/
def puncturedChart : Set (ChartTotal n e) := {p | p.val.2 ≠ 0}

theorem coordinate_mapsTo : MapsTo (coordinate n e) (puncturedChart n e) puncturedPlane := by
  intro p hp h
  apply hp
  exact (evaluation n p.val.proj (e.principalSection p.val.proj)).injective
    (h.trans (map_zero (evaluation n p.val.proj (e.principalSection p.val.proj))).symm)

/-- A genuine original relative integral H² class on each actual chart total
space. This definition is not a global gluing theorem. -/
def localClass : integralRelativeCohomology 2 (puncturedChart n e) :=
  integralRelativeCohomologyMap 2 (coordinate n e) (coordinate_mapsTo n e) normalizedClass

/-- The actual continuous inclusion of a native line fiber in the chart total space. -/
def fiberInclusion (q : QuotientBase (X := X)) (hq : q ∈ e.baseSet) :
    C(Line n q, ChartTotal n e) :=
  ⟨fun s => ⟨⟨q, s⟩, hq⟩, (FiberBundle.continuous_totalSpaceMk ℂ (Line n) q).subtype_mk _⟩

omit [MemTrivializationAtlas e] in
theorem fiberInclusion_mapsTo (q : QuotientBase (X := X)) (hq : q ∈ e.baseSet) :
    MapsTo (fiberInclusion n e q hq) ({0}ᶜ : Set (Line n q)) (puncturedChart n e) :=
  fun _ hs => hs

/-- Restriction of the actual chart class is exactly the previously normalized
integral class of the SAME original line fiber. -/
theorem localClass_restrict_fiber (q : QuotientBase (X := X)) (hq : q ∈ e.baseSet) :
    integralRelativeCohomologyMap 2 (fiberInclusion n e q hq)
      (fiberInclusion_mapsTo n e q hq) (localClass n e) = fiberClass n q := by
  have hc : (coordinate n e).comp (fiberInclusion n e q hq) =
      ContinuousMap.ofClass (evaluation n q (e.principalSection q)) := rfl
  have h := integralRelativeCohomologyMap_comp 2 (fiberInclusion n e q hq)
    (coordinate n e) (fiberInclusion_mapsTo n e q hq) (coordinate_mapsTo n e)
  have hv := LinearMap.congr_fun h normalizedClass
  rw [LinearMap.comp_apply] at hv
  rw [fiberClass_eq_evaluation n q (e.principalSection q)]
  simpa only [localClass, evaluationPullback, hc] using hv.symm

/-- A chart containing an actual base point carries a nonzero local class. -/
theorem localClass_ne_zero (q : QuotientBase (X := X)) (hq : q ∈ e.baseSet) :
    localClass n e ≠ 0 := by
  intro h
  have hr := localClass_restrict_fiber n e q hq
  rw [h, map_zero] at hr
  exact fiberClass_ne_zero n q hr.symm

/-- On an overlap both chart classes give the SAME normalized fiber generator.
This is fiberwise compatibility; equality of classes on the whole overlap still
requires a genuine local-to-global theorem. -/
theorem fiberwise_overlap
    (d : Bundle.Trivialization Circle (π Circle (Fiber (X := X))))
    [MemTrivializationAtlas d] (q : QuotientBase (X := X)) (hq : q ∈ e.baseSet ∩ d.baseSet) :
    integralRelativeCohomologyMap 2 (fiberInclusion n e q hq.1)
      (fiberInclusion_mapsTo n e q hq.1) (localClass n e) =
    integralRelativeCohomologyMap 2 (fiberInclusion n d q hq.2)
      (fiberInclusion_mapsTo n d q hq.2) (localClass n d) := by
  rw [localClass_restrict_fiber, localClass_restrict_fiber]

end IndexTheory.Index.OrbitLineLocalThom
