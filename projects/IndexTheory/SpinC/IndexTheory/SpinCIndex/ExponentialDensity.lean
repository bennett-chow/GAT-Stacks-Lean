import IndexTheory.SpinCIndex.ExponentialFrame
import DifferentialGeometry.Geometry.Comparison.Volume.BranchDensityTransport
import DifferentialGeometry.Analysis.Integration.Measure.ParamDensityComposition

/-!
# Radial density identities in the prescribed exponential frame

The same actual exponential inverse branch and supplied linear tangent frame
are retained. The normalized density ratio cancels the linear frame determinant.
Its radial derivative and inverse-square-root derivative follow on the genuine
open source, at radial time one, from the pinned intrinsic branch identities.
No unit raw density, legacy radius bound, orthonormality, or smooth family of
centers is assumed. The fixed-center phase and gradient identities are provided separately by
`ExponentialPhase`; moving-center families and their uniform estimates remain
separate obligations.
-/

noncomputable section
open Bundle DifferentialGeometry Filter Set
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Exponential
open scoped Manifold ContDiff Topology

namespace IndexTheory.SpinCIndex

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]

-- Scoped to this section: retain the intrinsic metric instances expected by
-- the pinned exponential API; importing this module changes no instance attribute.
section IntrinsicMetricNorm

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

variable [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]


open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Riemannian.VolumeComparison
open DifferentialGeometry.Integral.Measure

/-- The actual normalized metric density in any prescribed frame equals the
same intrinsic branch ratio after the fixed linear frame change. -/
theorem exponentialChartInFrame_density_ratio
    {g : SmoothRiemannianMetric I M} {hEnorm : IsMetricNorm g}
    {p : M} (B : ExponentialInverseBranch g hEnorm p)
    (f : E ≃L[ℝ] TangentSpace I p) (h₀ : (0 : E) ∈ B.hom.source)
    {v : E} (hv : v ∈ (exponentialChartInFrame B f).source) :
    paramDensity g (exponentialChartInFrame B f) v /
      paramDensity g (exponentialChartInFrame B f) 0 =
    paramDensity g B.hom (tangentSpaceModelContinuousLinearEquiv (I := I) p (f v)) /
      paramDensity g B.hom 0 := by
  let L := f.trans (tangentSpaceModelContinuousLinearEquiv (I := I) p)
  have hv' : L v ∈ B.hom.source := by
    simpa only [L, ContinuousLinearEquiv.trans_apply, exponentialChartInFrame_source,
      mem_preimage] using hv
  have hd (x : E) (hx : x ∈ B.hom.source) :
      MDifferentiableAt 𝓘(ℝ, E) I B.hom x :=
    ((B.hom.contMDiffOn _ hx).contMDiffAt (B.hom.open_source.mem_nhds hx)).mdifferentiableAt (by simp)
  exact paramDensity_ratio_comp_continuousLinearEquiv g L (hd _ hv') (hd _ h₀)

/-- The actual density ratio satisfies the radial ODE in the SAME chart.
Only source membership is used locally near radial time one. -/
theorem exponentialChartInFrame_density_radial_derivative
    {g : SmoothRiemannianMetric I M} {hEnorm : IsMetricNorm g}
    {p : M} (B : ExponentialInverseBranch g hEnorm p)
    (f : E ≃L[ℝ] TangentSpace I p) (h₀ : (0 : E) ∈ B.hom.source)
    {v : E} (hv : v ∈ (exponentialChartInFrame B f).source) :
    let Φ := exponentialChartInFrame B f
    let J := fun z => paramDensity g Φ z / paramDensity g Φ 0
    HasDerivAt (fun t : ℝ => J (t • v))
      ((laplacian (LeviCivita g) g (branchEnergy g B) (Φ v) -
        Module.finrank ℝ E) * J v) 1 := by
  let L := f.trans (tangentSpaceModelContinuousLinearEquiv (I := I) p)
  have hv' : L v ∈ B.hom.source := by
    simpa only [L, ContinuousLinearEquiv.trans_apply, exponentialChartInFrame_source,
      mem_preimage] using hv
  have hd := hasDerivAt_paramDensity_ratio_radial_one B hv'
  have he : expMapIntrinsic g hEnorm p (show TangentSpace I p from L v) =
      exponentialChartInFrame B f v := by
    exact (B.hom_eq hv').trans (exponentialChartInFrame_apply B f v).symm
  have hratio : paramDensity g (exponentialChartInFrame B f) v /
      paramDensity g (exponentialChartInFrame B f) 0 =
      paramDensity g B.hom (L v) / paramDensity g B.hom 0 := by
    simpa only [L, ContinuousLinearEquiv.trans_apply] using
      exponentialChartInFrame_density_ratio B f h₀ hv
  rw [he, ← hratio] at hd
  apply hd.congr_of_eventuallyEq
  have hev : ∀ᶠ t : ℝ in 𝓝 1, t • v ∈ (exponentialChartInFrame B f).source :=
    ((exponentialChartInFrame B f).open_source.preimage (by fun_prop)).mem_nhds
      (by simpa using hv)
  filter_upwards [hev] with t ht
  simpa only [L, ContinuousLinearEquiv.trans_apply, map_smul] using
    exponentialChartInFrame_density_ratio B f h₀ ht


/-- The actual inverse square root of the normalized density satisfies the
zero-order scalar transport equation, with the SAME branch energy and chart. -/
theorem exponentialChartInFrame_density_inv_sqrt_radial_derivative
    {g : SmoothRiemannianMetric I M} {hEnorm : IsMetricNorm g}
    {p : M} (B : ExponentialInverseBranch g hEnorm p)
    (f : E ≃L[ℝ] TangentSpace I p) (h₀ : (0 : E) ∈ B.hom.source)
    {v : E} (hv : v ∈ (exponentialChartInFrame B f).source) :
    let Φ := exponentialChartInFrame B f
    let J := fun z => paramDensity g Φ z / paramDensity g Φ 0
    HasDerivAt (fun t : ℝ => (Real.sqrt (J (t • v)))⁻¹)
      ((Module.finrank ℝ E - laplacian (LeviCivita g) g (branchEnergy g B) (Φ v)) / 2 *
        (Real.sqrt (J v))⁻¹) 1 := by
  let L := f.trans (tangentSpaceModelContinuousLinearEquiv (I := I) p)
  have hv' : L v ∈ B.hom.source := by
    simpa only [L, ContinuousLinearEquiv.trans_apply, exponentialChartInFrame_source,
      mem_preimage] using hv
  have hd := hasDerivAt_paramDensity_ratio_inv_sqrt_radial_one B hv' h₀
  have he : expMapIntrinsic g hEnorm p (show TangentSpace I p from L v) =
      exponentialChartInFrame B f v := by
    exact (B.hom_eq hv').trans (exponentialChartInFrame_apply B f v).symm
  have hratio : paramDensity g (exponentialChartInFrame B f) v /
      paramDensity g (exponentialChartInFrame B f) 0 =
      paramDensity g B.hom (L v) / paramDensity g B.hom 0 := by
    simpa only [L, ContinuousLinearEquiv.trans_apply] using
      exponentialChartInFrame_density_ratio B f h₀ hv
  rw [he, ← hratio] at hd
  apply hd.congr_of_eventuallyEq
  have hev : ∀ᶠ t : ℝ in 𝓝 1, t • v ∈ (exponentialChartInFrame B f).source :=
    ((exponentialChartInFrame B f).open_source.preimage (by fun_prop)).mem_nhds
      (by simpa using hv)
  filter_upwards [hev] with t ht
  have h := exponentialChartInFrame_density_ratio B f h₀ ht
  simpa only [L, ContinuousLinearEquiv.trans_apply, map_smul] using
    congrArg (fun j : ℝ => (Real.sqrt j)⁻¹) h

end IntrinsicMetricNorm
end IndexTheory.SpinCIndex
