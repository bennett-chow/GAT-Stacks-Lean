import Continuation.KirbySiebenmannOverlapOrientation.All

/-! The original local orientation in a diagonal chart fiber is nonzero in degree four. -/
noncomputable section
open DifferentialGeometry.Topology IndexTheory.Donaldson Smoothability
open Smoothability.TopologicalMicrobundleChart
open Topology TopologicalSpace Set

private theorem generator_ne_zero {G : Type*} [AddCommGroup G] (v : G)
    (hv : Function.Injective fun k : ℤ => k • v) : v ≠ 0 := by
  intro h
  apply one_ne_zero (α := ℤ)
  apply hv
  simp [h]

example {M : Type} [TopologicalSpace M] [T1Space M]
    (c : TopologicalMicrobundleChart Model4 (topologicalDiagonalSection (M := M))
      (topologicalDiagonalProjection (M := M))) (b : c.baseSet)
    (u : integralSingularHomology 4 M) (hu : IsFundamentalClass4 u) :
    c.diagonalFiberLocalClass b 4 u ≠ 0 := by
  exact generator_ne_zero _ (c.diagonalFiberLocalClass_generator b u hu).injective
