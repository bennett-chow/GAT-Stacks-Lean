import Continuation.DeterminantThom.Donor.SpinCDeterminantThomNormalization4

/-! Independent consumers of local cap normalization, whole charts
and the original determinant pair. -/
noncomputable section
open Bundle Set
open scoped Manifold ContDiff Topology
open IndexTheory.Index IndexTheory.Index.Spin4 DifferentialGeometry.Topology
open ComplexLocalThomClass DeterminantCircle4 DeterminantOrbitBase4
open DeterminantAssociatedHomeomorph4 DeterminantIntegralClass4
open OrbitPrincipalFiber OrbitAssociatedLine

example : integralZeroAugmentation
    (integralRelativeCohomologyCapToAbsolute puncturedPlane 2 0
      normalizedClass localGenerator) = 1 :=
  augmentation_cap_normalizedClass

example : normalizedClass ≠ 0 := normalizedClass_ne_zero

example : integralZeroAugmentation
    (integralRelativeCohomologyCapToAbsolute puncturedPlane 2 0
      (integralRelativeCohomologyMap 2
        (ContinuousMap.ofClass ((scalarEquiv Complex.I Complex.I_ne_zero).restrictScalars ℝ))
        (scalarEquiv_mapsTo_punctured Complex.I Complex.I_ne_zero) normalizedClass)
      localGenerator) = 1 := by
  rw [normalizedClass_invariant_complex_scalar]
  exact augmentation_cap_normalizedClass

section GenericPrincipal
variable {X : Type} [MulAction Circle X] [IsCancelSMul Circle X] [TopologicalSpace X]
  [FiberBundle Circle (Fiber (X := X))] [Bundle.IsPrincipalBundle (Fiber (X := X))]
  [CompactSpace (QuotientBase (X := X))]

example (q : QuotientBase (X := X)) :
    OrbitLineGlobalClassGluing.globalRestriction 2 (-1)
      (trivializationAt Circle (Fiber (X := X)) q).baseSet
      (OrbitLineGlobalThomConstruction.thomClass (X := X) (-1)) =
        integralRelativeCohomologyMap 2
          (OrbitLineLocalThom.coordinate (-1) (trivializationAt Circle (Fiber (X := X)) q))
          (OrbitLineLocalThom.coordinate_mapsTo (-1)
            (trivializationAt Circle (Fiber (X := X)) q)) normalizedClass :=
  OrbitLineGlobalThomConstruction.thomClass_canonical_restriction (-1) q
end GenericPrincipal

section ActualDeterminant
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M]
  {ι : Type*} (C : SpinCCocycle4 I M ι)

example : MapsTo (forwardMap C)
    (OrbitLineSmallPair.puncturedTotal (X := (circleCore C).TotalSpace) (-1))
    (puncturedDeterminant C) := forwardMap_punctured C

example : MapsTo (inverseMap C) (puncturedDeterminant C)
    (OrbitLineSmallPair.puncturedTotal (X := (circleCore C).TotalSpace) (-1)) :=
  inverseMap_punctured C

example (p : C.determinantCore.TotalSpace) :
    ((totalHomeomorph C).symm p).proj = (baseHomeomorph C).symm p.proj :=
  inverse_proj C p

example (q : QuotientBase (X := (circleCore C).TotalSpace)) :
    forwardMap C (Bundle.zeroSection ℂ (Line (-1)) q) =
      zeroSection C (baseHomeomorph C q) := forward_zero C q

example : (inverseMap C).comp (zeroSection C) =
    (OrbitLineEulerPullback.zeroSectionMap (X := (circleCore C).TotalSpace) (-1)).comp
      (inverseBase C) := inverse_zero C

variable [CompactSpace M]

example (x : M) : integralZeroAugmentation
    (integralRelativeCohomologyCapToAbsolute puncturedPlane 2 0
      (integralRelativeCohomologyMap 2 (DeterminantThomNormalization4.fiberInclusion C x)
        (DeterminantThomNormalization4.fiberInclusion_punctured C x) (thomClass C))
      localGenerator) = 1 :=
  DeterminantThomNormalization4.thomClass_fiber_cap C x

example (x : M) : thomClass C ≠ 0 := by
  intro h
  have hf := DeterminantThomNormalization4.thomClass_fiber C x
  rw [h, map_zero] at hf
  exact normalizedClass_ne_zero hf.symm
end ActualDeterminant
