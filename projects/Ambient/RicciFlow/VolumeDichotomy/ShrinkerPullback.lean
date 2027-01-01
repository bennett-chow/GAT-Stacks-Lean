/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.VolumeDichotomy.PotentialNormalNorm
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import DifferentialGeometry.Geometry.Operator.Pullback
import DifferentialGeometry.Geometry.Curvature.LocalPullbackRicci
import DifferentialGeometry.Geometry.Curvature.Naturality.Pullback.LocalCross
import DifferentialGeometry.Geometry.Metric.PullbackScaling

/-! # Shrinker equations in unscaled local pullback charts

The source chart metric need not be complete. We pull back the differential
identities, not the completeness clause of `normalizedGradientRicciSoliton`.
-/
noncomputable section
open Bundle Manifold Filter DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy

variable {E F H H' M N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H] [TopologicalSpace H']
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F H'}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N] [T2Space N]

/-- The actual composed smooth potential on a local pullback chart. -/
def localPullPotential (f : C^∞⟮J, N; ℝ⟯) (φ : M → N)
    (hφ : IsLocalDiffeomorph I J ∞ φ) : C^∞⟮I, M; ℝ⟯ :=
  ⟨fun x => f (φ x), f.contMDiff.comp hφ.contMDiff⟩

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [IsManifold I ∞ M]
  [T2Space M] [IsManifold J ∞ N] [T2Space N] in
@[simp] theorem localPullPotential_apply
    (f : C^∞⟮J, N; ℝ⟯) (φ : M → N) (hφ : IsLocalDiffeomorph I J ∞ φ) (x : M) :
    localPullPotential f φ hφ x = f (φ x) := rfl

omit [T2Space N] in
/-- The actual potential unit normal pushes forward to the original potential normal. -/
theorem potentialUnitNormal_localPull_pushforward
    (g : SmoothRiemannianMetric J N) (f : C^∞⟮J, N; ℝ⟯)
    (φ : M → N) (hφ : IsLocalDiffeomorph I J ∞ φ) (x : M) :
    mfderiv I J φ x
      (potentialUnitNormal (localPullMetric g φ hφ) (localPullPotential f φ hφ) x) =
      potentialUnitNormal g f (φ x) := by
  change mfderiv I J φ x
    (potentialUnitNormal (localPullMetric g φ hφ) (f ∘ φ) x) = _
  unfold potentialUnitNormal
  rw [normGradSqFun_localPull g φ hφ f x (f.contMDiff.mdifferentiableAt (by simp)), map_smul]
  have hg := gradientFun_localPull g φ hφ f x (f.contMDiff.mdifferentiableAt (by simp))
  simp only [gradient_eq_gradFun] at hg
  rw [hg, ← hφ.mfderivToContinuousLinearEquiv_coe (by simp)]
  simp

variable [I.Boundaryless] [J.Boundaryless] [SigmaCompactSpace N]

/-- Hamilton normalization survives in an incomplete chart as an actual differential identity. -/
theorem localPullPotential_hamilton
    {g : SmoothRiemannianMetric J N} {f : C^∞⟮J, N; ℝ⟯}
    (hn : normalizedGradientRicciSoliton g f)
    (φ : M → N) (hφ : IsLocalDiffeomorph I J ∞ φ) (x : M) :
    metricScalarAt (localPullMetric g φ hφ) x +
      normGradSqFun (localPullMetric g φ hφ) (localPullPotential f φ hφ) x =
        localPullPotential f φ hφ x := by
  change metricScalarAt (localPullMetric g φ hφ) x +
    normGradSqFun (localPullMetric g φ hφ) (f ∘ φ) x = f (φ x)
  rw [metricScalarAt_localPull,
    normGradSqFun_localPull g φ hφ f x (f.contMDiff.mdifferentiableAt (by simp))]
  exact hn.2.2 (φ x)

variable [SigmaCompactSpace M]

/-- Only the soliton equation is pulled back; completeness of the chart is unnecessary. -/
theorem localPullPotential_soliton
    {g : SmoothRiemannianMetric J N} {f : C^∞⟮J, N; ℝ⟯}
    (hn : normalizedGradientRicciSoliton g f)
    (φ : M → N) (hφ : IsLocalDiffeomorph I J ∞ φ) (x : M)
    (v w : TangentSpace I x) :
    ricciTensor (localPullMetric g φ hφ) x v w +
      hessFun (localPullMetric g φ hφ) (localPullPotential f φ hφ) x v w =
        (1 / 2 : ℝ) * (localPullMetric g φ hφ).inner x v w := by
  change ricciTensor (localPullMetric g φ hφ) x v w +
    hessFun (localPullMetric g φ hφ) (f ∘ φ) x v w = _
  rw [ricciTensor_localPullMetric, hessFun_localPull, localPullMetric_inner]
  exact hn.2.1 (φ x) (mfderiv I J φ x v) (mfderiv I J φ x w)

omit [SigmaCompactSpace M] [SigmaCompactSpace N] in
/-- Both rescaling parameters and potential values at moving centers are the original values. -/
theorem localPullPotential_moving_center_values
    {α : Type*} (g : SmoothRiemannianMetric J N) (f : C^∞⟮J, N; ℝ⟯)
    (φ : α → M → N) (hφ : ∀ i, IsLocalDiffeomorph I J ∞ (φ i)) (z : α → M) (i : α) :
    metricScalarAt (localPullMetric g (φ i) (hφ i)) (z i) =
        metricScalarAt g (φ i (z i)) ∧
      localPullPotential f (φ i) (hφ i) (z i) = f (φ i (z i)) := by
  exact ⟨metricScalarAt_localPull g (φ i) (hφ i) (z i), rfl⟩

omit [SigmaCompactSpace M] [SigmaCompactSpace N] [I.Boundaryless] [J.Boundaryless]
  [FiniteDimensional ℝ F] [T2Space N] in
/-- Rescaling an unscaled chart is exactly pulling back the rescaled original metric. -/
theorem localPullMetric_scaled_chart
    (g : SmoothRiemannianMetric J N) (φ : M → N)
    (hφ : IsLocalDiffeomorph I J ∞ φ) (Q : ℝ) (hQ : 0 < Q) :
    scaleMetric Q hQ (localPullMetric g φ hφ) = localPullMetric (scaleMetric Q hQ g) φ hφ :=
  (localPullMetric_scaleMetric g φ hφ Q hQ).symm

omit [SigmaCompactSpace M] [SigmaCompactSpace N] in
/-- Scalar normalization at a chart center agrees exactly with normalization at its image. -/
theorem localPullMetric_scalar_rescale_at_center
    (g : SmoothRiemannianMetric J N) (φ : M → N)
    (hφ : IsLocalDiffeomorph I J ∞ φ) (x : M)
    (hQ : 0 < metricScalarAt g (φ x)) :
    scaleMetric (metricScalarAt (localPullMetric g φ hφ) x)
      (by rw [metricScalarAt_localPull]; exact hQ) (localPullMetric g φ hφ) =
        localPullMetric (scaleMetric (metricScalarAt g (φ x)) hQ g) φ hφ := by
  apply SmoothRiemannianMetric.ext_inner
  intro y v w
  simp only [scaleMetric_inner, localPullMetric_inner, metricScalarAt_localPull]

omit [SigmaCompactSpace M] [SigmaCompactSpace N] [I.Boundaryless] [J.Boundaryless]
  [T2Space N] in
/-- The unit normal also transports in the scalar-rescaled charts. -/
theorem potentialUnitNormal_scaled_localPull_pushforward
    (g : SmoothRiemannianMetric J N) (f : C^∞⟮J, N; ℝ⟯)
    (φ : M → N) (hφ : IsLocalDiffeomorph I J ∞ φ) (Q : ℝ) (hQ : 0 < Q) (x : M) :
    mfderiv I J φ x
      (potentialUnitNormal (scaleMetric Q hQ (localPullMetric g φ hφ))
        (localPullPotential f φ hφ) x) = potentialUnitNormal (scaleMetric Q hQ g) f (φ x) := by
  rw [← localPullMetric_scaleMetric]
  exact potentialUnitNormal_localPull_pushforward _ f φ hφ x

/-- A globally smooth scalar coefficient with the inverse-square-root germ at a positive value. -/
theorem exists_contDiff_inverse_sqrt_germ {q : ℝ} (hq : 0 < q) :
    ∃ a : ℝ → ℝ, ContDiff ℝ ∞ a ∧
      a =ᶠ[𝓝 q] (fun t => (Real.sqrt t)⁻¹) := by
  let χ : ContDiffBump q :=
    { rIn := q / 4
      rOut := q / 2
      rIn_pos := by positivity
      rIn_lt_rOut := by linarith }
  refine ⟨fun t => χ t * (Real.sqrt t)⁻¹, ?_, ?_⟩
  · rw [contDiff_iff_contDiffAt]
    intro t
    by_cases ht : t ∈ tsupport χ
    · have hd : |t - q| ≤ q / 2 := by
        simpa only [χ.tsupport_eq, Metric.mem_closedBall, Real.dist_eq] using ht
      have htpos : 0 < t := by
        have hh := (abs_le.mp hd).1
        linarith
      exact χ.contDiff.contDiffAt.mul
        ((Real.contDiffAt_sqrt htpos.ne').inv (Real.sqrt_pos.mpr htpos).ne')
    · have he := notMem_tsupport_iff_eventuallyEq.mp ht
      apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
      filter_upwards [he] with y hy
      simp only [hy, zero_mul, Pi.zero_apply]
  · filter_upwards [χ.eventuallyEq_one] with t ht
    simp only [ht, Pi.one_apply, one_mul]

omit [SigmaCompactSpace M] [SigmaCompactSpace N] [J.Boundaryless]
  [FiniteDimensional ℝ F] [IsManifold J ∞ N] [T2Space M] [T2Space N] in
/-- A smooth global section represents the genuine unit normal near a regular center.
The cutoff is scalar in |∇f|²; no tangent-bundle trivialization or completeness is used. -/
theorem potentialUnitNormal_exists_smooth_representative
    (g : SmoothRiemannianMetric I M) (f : C^∞⟮I, M; ℝ⟯) (x : M)
    (hpos : 0 < normGradSqFun g f x) :
    ∃ ν : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯,
      (fun y => ν y) =ᶠ[𝓝 x] potentialUnitNormal g f := by
  obtain ⟨a, ha, he⟩ := exists_contDiff_inverse_sqrt_germ hpos
  let ν : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ :=
    ⟨fun y => a (normGradSqFun g f y) • gradFun g f y,
      (ha.contMDiff.comp (normGradSqFun_contMDiff g f.contMDiff)).smul_section
        (gradFun_contMDiff_total g f.contMDiff)⟩
  refine ⟨ν, ?_⟩
  have he' := he.comp_tendsto (normGradSqFun_continuous g f.contMDiff).continuousAt
  filter_upwards [he'] with y hy
  change a (normGradSqFun g f y) • gradFun g f y = _
  simp only [Function.comp_apply] at hy
  rw [hy]
  rfl

end RicciFlow.VolumeDichotomy
