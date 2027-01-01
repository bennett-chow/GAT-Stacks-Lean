import Continuation.DeterminantThom.ThomNonvanishing
import Continuation.DeterminantThom.NamedChernVanishing

/-! The same actual Spin-induced bundle has nonzero calibrated Thom class and zero named c₁. -/
noncomputable section
open Bundle Set
open scoped Manifold ContDiff Topology
open Smoothability Smoothability.SpinSpinCCompatibility
open IndexTheory.Index IndexTheory.Index.Spin4 DifferentialGeometry.Topology
open SpinCIndexProComplexCalibration SpinCIndexProPositiveDeterminantClass

example : calibrationSign = 1 ∨ calibrationSign = -1 := calibrationSign_eq_one_or_neg_one

example : Function.Bijective (fun z : ℤ => z • positiveGenerator) := positiveGenerator_bijective

variable {H : Type} [TopologicalSpace H]
  {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 4)) H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] {s : TangentSpinLift I M} (c : s.SmoothFrameLiftCover)

example (x : M) : integralZeroAugmentation
    (integralRelativeCohomologyCapToAbsolute ComplexLocalThomClass.puncturedPlane 2 0
      (integralRelativeCohomologyMap 2
        (DeterminantThomNormalization4.fiberInclusion (spinCCocycle c) x)
        (DeterminantThomNormalization4.fiberInclusion_punctured (spinCCocycle c) x)
        (positiveDeterminantThomClass (spinCCocycle c))) positiveGenerator) = 1 :=
  positiveDeterminantThomClass_fiber_cap (spinCCocycle c) x

example (x : M) :
    positiveDeterminantThomClass (spinCCocycle c) ≠ 0 ∧
      IndexTheory.SpinCIndex.determinantFirstChernClass (spinCCocycle c) = 0 :=
  ⟨DeterminantThom.positiveDeterminantThomClass_ne_zero (spinCCocycle c) x,
    determinantFirstChernClass_eq_zero c⟩
