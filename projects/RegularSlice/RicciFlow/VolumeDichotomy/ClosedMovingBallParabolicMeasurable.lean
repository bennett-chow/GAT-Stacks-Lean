/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedMovingBallBamlerEstimate
import RicciFlow.VolumeDichotomy.ClosedMovingBallMassMeasurable
import RicciFlow.Analysis.Heat.Evolving.TransportContinuity

/-! # Measurability of the actual kernel transport balls and their moving curvature mass -/
noncomputable section
open Set MeasureTheory DifferentialGeometry RicciFlow.Geometry
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Geometry.Metric.Family
open scoped Manifold ContDiff Topology NNReal ENNReal
namespace RicciFlow.VolumeDichotomy
variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [SigmaCompactSpace M] [T2Space M] [ConnectedSpace M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

omit [SigmaCompactSpace M] in
/-- On the closed time slab the genuine transport ball is relatively open, including the pole
time and the common earlier reference time. Continuity includes the diagonal Dirac kernels. -/
theorem isOpen_closedMomentParabolicSlice_family
    (G : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) M) (K : KernelFunction M) (R : ℝ≥0) (p : M) :
    IsOpen {z : Icc (-(R:ℝ)^2) 0 × M | z.2 ∈ closedMomentParabolicSlice G K R p z.1} := by
  classical
  let T := Icc (-(R:ℝ)^2) 0
  by_cases hk : IsEvolvingHeatKernel G (-2 * (R : ℝ) ^ 2) 0 K
  · have ha : -2*(R:ℝ)^2 ≤ -(R:ℝ)^2 := by linarith [sq_nonneg (R:ℝ)]
    have h0 : -(R:ℝ)^2 ≤ 0 := neg_nonpos.mpr (sq_nonneg _)
    let D (z : T × M) :=
      conjugateKernelDistance G K hk ha h0 le_rfl z.1.2.1 z.1.2.2 p z.2
    have hc := hk.continuous_conjugateKernelDistance (I := 𝓘(ℝ, E))
      (s := -(R:ℝ)^2) (t := 0) ha h0 (le_refl (0:ℝ)) p
    have hswap : Continuous (Prod.swap : T × M → M × T) := continuous_swap
    have hD := hc.comp hswap
    change Continuous D at hD
    convert isOpen_lt hD (continuous_const (y := (R:ℝ))) using 1
    ext z
    constructor
    · rintro ⟨_,_,_,_,_,_,hh⟩
      change D z < (R:ℝ)
      simpa only [D,conjugateKernelDistance,zero_sub,NNReal.coe_pow] using hh
    · intro hh
      change D z < (R:ℝ) at hh
      refine ⟨hk,?_,le_rfl,?_,z.1.2.2,?_,?_⟩
      · simpa using ha
      · simpa using z.1.2.1
      · simpa using z.1.2.2.trans (sq_nonneg (R:ℝ))
      · simpa only [D,conjugateKernelDistance,zero_sub,NNReal.coe_pow] using hh
  · have he : {z : T × M | z.2 ∈ closedMomentParabolicSlice G K R p z.1} = ∅ :=
      eq_empty_iff_forall_notMem.mpr fun _ ⟨h,_⟩ => hk h
    rw [he]
    exact isOpen_empty

omit [SigmaCompactSpace M] in
/-- Every spatial slice of the actual transport ball is measurable. -/
theorem measurableSet_closedMomentParabolicSlice
    (G : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) M) (K : KernelFunction M)
    (R : ℝ≥0) (p : M) (s : ℝ) : MeasurableSet (closedMomentParabolicSlice G K R p s) := by
  by_cases hs : s ∈ Icc (-(R:ℝ)^2) 0
  · let t : Icc (-(R:ℝ)^2) 0 := ⟨s,hs⟩
    exact measurable_prodMk_left (x := t)
      (isOpen_closedMomentParabolicSlice_family G K R p).measurableSet
  · suffices h : closedMomentParabolicSlice G K R p s = ∅ by rw [h]; exact MeasurableSet.empty
    apply eq_empty_iff_forall_notMem.mpr
    rintro y ⟨_,_,_,hy,hy',_,_⟩
    exact hs ⟨by simpa only [zero_sub,NNReal.coe_pow] using hy,hy'⟩

/-- The time regularity used by Fatou follows from the genuine metric and kernel data. -/
theorem aemeasurable_closedMomentParabolicMass
    (G : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) M) (K : KernelFunction M)
    (R : ℝ≥0) (p : M) {ε : ℝ} (hε : ε ≤ 2)
    (hg : IsRicciFlowOn G (Icc (-2 * (R : ℝ) ^ 2) 0)) :
    AEMeasurable (fun s => comparisonSetCurvatureMass (G s)
      (closedMomentParabolicSlice G K R p s) ε) (volume.restrict (Icc (-(R:ℝ)^2) 0)) := by
  have hb : -2*(R:ℝ)^2 ≤ -(R:ℝ)^2 := by linarith [sq_nonneg (R:ℝ)]
  have h0 : -(R:ℝ)^2 ≤ 0 := neg_nonpos.mpr (sq_nonneg _)
  have hsm := hg.locallySmooth _ ⟨hb,h0⟩ 0 ⟨hb.trans h0,le_rfl⟩ h0
  apply aemeasurable_restrict_of_measurable_subtype measurableSet_Icc
  exact measurable_comparisonSetCurvatureMass G hsm _ (isOpen_closedMomentParabolicSlice_family
    G K R p).measurableSet ε hε

end RicciFlow.VolumeDichotomy
