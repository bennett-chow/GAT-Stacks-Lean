/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.Geometry.Operator.SquaredDistanceDefect
import RicciFlow.Geometry.Operator.JetRegularity

/-! Local continuity and compact-buffer integrability of the actual scalar
squared-distance defect. Ambient smooth extension is not assumed. -/

noncomputable section
open Bundle Manifold Filter Set MeasureTheory
open scoped Manifold ContDiff Topology
namespace RicciFlow.Geometry.Operator
open DifferentialGeometry Geometry.Operator
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

/-- A locally smooth scalar function has continuous squared-distance defect
on its open working domain. -/
theorem continuousOn_squaredDistanceDefect (g : SmoothRiemannianMetric I M)
    {f : M → ℝ} {U : Set M} (hU : IsOpen U) (hf : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ f U) :
    ContinuousOn (squaredDistanceDefect g f) U := by
  intro x hx
  obtain ⟨F, hF, hFf⟩ := exists_smooth_germ hU hx hf
  apply ContinuousAt.continuousWithinAt
  apply (squaredDistanceDefect_smooth g hF).continuous.continuousAt.congr_of_eventuallyEq
  filter_upwards [hFf.eventuallyEq_nhds] with y hy
  have hg : gradFun g F y = gradFun g f y := by
    unfold gradFun
    rw [hy.mfderiv_eq]
    simp [tangentSpaceCast]
    rfl
  unfold squaredDistanceDefect normGradSqFun
  rw [hg, hy.eq_of_nhds]

variable [MeasurableSpace M] [OpensMeasurableSpace M] {μ : Measure M}

/-- A compact buffer inside the smoothness domain supplies integrability of
the squared scalar defect. -/
theorem integrableOn_squaredDistanceDefect_sq [IsFiniteMeasureOnCompacts μ]
    (g : SmoothRiemannianMetric I M) {f : M → ℝ} {U K S : Set M}
    (hU : IsOpen U) (hf : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ f U)
    (hK : IsCompact K) (hKU : K ⊆ U) (hSK : S ⊆ K) :
    IntegrableOn (fun y => squaredDistanceDefect g f y ^ 2) S μ :=
  (((continuousOn_squaredDistanceDefect g hU hf).pow 2).mono hKU).integrableOn_compact hK
    |>.mono_set hSK

end RicciFlow.Geometry.Operator
