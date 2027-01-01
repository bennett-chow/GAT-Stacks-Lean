/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedMovingBallParabolicMeasurable

/-! # The literal past P-star region as a measurable spacetime set -/
noncomputable section
open Set MeasureTheory DifferentialGeometry DifferentialGeometry.Geometry
open RicciFlow.Analysis.Heat.Evolving
open scoped Manifold ContDiff Topology NNReal
namespace RicciFlow.VolumeDichotomy
variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [T2Space M] [CompactSpace M] [ConnectedSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The same past slices used by BamlerPastCurvatureMomentStatement, in time-first order. -/
def closedPastMomentRegion (G : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (K : KernelFunction M) (R : ℝ≥0) (p : M) : Set (ℝ × M) :=
  {z | z.1 ∈ Icc (-(R:ℝ)^2) 0 ∧ z.2 ∈ closedMomentParabolicSlice G K R p z.1}

/-- The literal region for a supplied genuine closed heat kernel. -/
def closedPastKernelMomentRegion (R : ℝ≥0)
    {G : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) M} {K : KernelFunction M}
    (hK : IsEvolvingHeatKernel G (-2 * (R : ℝ) ^ 2) 0 K) (p : M) : Set (ℝ × M) :=
  {z | z.1 ∈ Icc (-(R:ℝ)^2) 0 ∧ (z.2,z.1) ∈ kernelParabolicBall hK (p,0) R}

/-- The comparison definition equals the actual P-star ball whenever the
supplied density is a genuine kernel on the full background history. -/
theorem closedPastKernelMomentRegion_eq (R : ℝ≥0)
    {G : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) M} {K : KernelFunction M}
    (hK : IsEvolvingHeatKernel G (-2 * (R : ℝ) ^ 2) 0 K) (p : M) :
    closedPastKernelMomentRegion R hK p = closedPastMomentRegion G K R p := by
  ext z
  constructor
  · intro hz
    exact ⟨hz.1,hK,hz.2⟩
  · rintro ⟨ht,hk,hz⟩
    exact ⟨ht,hz⟩

/-- Relative openness of the genuine P-star ball gives ambient spacetime measurability. -/
theorem measurableSet_closedPastMomentRegion
    (G : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) M) (K : KernelFunction M)
    (R : ℝ≥0) (p : M) : MeasurableSet (closedPastMomentRegion G K R p) := by
  let T := Icc (-(R:ℝ)^2) 0
  let A := {z : T × M | z.2 ∈ closedMomentParabolicSlice G K R p z.1}
  let i := fun z : T × M => ((z.1 : ℝ),z.2)
  have hi : MeasurableEmbedding i :=
    (MeasurableEmbedding.subtype_coe measurableSet_Icc).prodMap MeasurableEmbedding.id
  have hA : MeasurableSet A := (isOpen_closedMomentParabolicSlice_family G K R p).measurableSet
  have he : closedPastMomentRegion G K R p = i '' A := by
    ext z
    constructor
    · intro hz
      exact ⟨(⟨z.1,hz.1⟩,z.2),hz.2,rfl⟩
    · rintro ⟨w,hw,rfl⟩
      exact ⟨w.1.property,hw⟩
  rw [he]
  exact hi.measurableSet_image.mpr hA

end RicciFlow.VolumeDichotomy
