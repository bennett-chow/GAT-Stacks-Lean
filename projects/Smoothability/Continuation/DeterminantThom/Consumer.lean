import Continuation.SpinCCompatibility.Consumer
import Continuation.DeterminantThom.All
import Continuation.DeterminantThom.PositiveThomConsumer
import Continuation.DeterminantThom.AssociatedConsumer
import Continuation.DeterminantThom.ThomConsumer
import Continuation.DeterminantThom.NamedChernVanishing

/-! Receiving consumer of the accepted root, native Spin/SpinC bridge
and original named Chern class. -/
noncomputable section
open Bundle Set
open scoped Manifold ContDiff Topology
open Smoothability Smoothability.SpinSpinCCompatibility
open IndexTheory.Index IndexTheory.Index.Spin4 DifferentialGeometry.Topology

variable {H : Type} [TopologicalSpace H]
  {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 4)) H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] (s : TangentSpinLift I M)

example : IndexTheory.SpinCIndex.determinantFirstChernClass
    (spinCCocycle s.smoothFrameLiftCover) = 0 :=
  determinantFirstChernClass_eq_zero s.smoothFrameLiftCover

example : DeterminantIntegralClass4.firstChernClass
    (spinCCocycle s.smoothFrameLiftCover) = 0 :=
  determinant_firstChernClass_eq_zero s.smoothFrameLiftCover

example (x : M) : DeterminantIntegralClass4.thomClass
    (spinCCocycle s.smoothFrameLiftCover) ≠ 0 := by
  intro h
  have hf := DeterminantThomNormalization4.thomClass_fiber
    (spinCCocycle s.smoothFrameLiftCover) x
  rw [h, map_zero] at hf
  exact ComplexLocalThomClass.normalizedClass_ne_zero hf.symm

example (x : M) :
    SpinCIndexProPositiveDeterminantClass.positiveDeterminantThomClass
        (spinCCocycle s.smoothFrameLiftCover) ≠ 0 ∧
      IndexTheory.SpinCIndex.determinantFirstChernClass (spinCCocycle s.smoothFrameLiftCover) = 0 :=
  ⟨DeterminantThom.positiveDeterminantThomClass_ne_zero (spinCCocycle s.smoothFrameLiftCover) x,
    determinantFirstChernClass_eq_zero s.smoothFrameLiftCover⟩

example : integralRelativeToAbsoluteCohomology 2
    (DeterminantIntegralClass4.puncturedDeterminant (spinCCocycle s.smoothFrameLiftCover))
    (SpinCIndexProPositiveDeterminantClass.positiveDeterminantThomClass
      (spinCCocycle s.smoothFrameLiftCover)) = 0 :=
  determinant_relativeToAbsolute_eq_zero s.smoothFrameLiftCover 2 _
