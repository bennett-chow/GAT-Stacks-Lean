/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.SignedJointDivergenceAtlas
import RicciFlow.VolumeDichotomy.SignedAxialExteriorAtlasData
import RicciFlow.VolumeDichotomy.SignedAxialGlobalOriginal

/-! # Original-shrinker constants for compact signed-ray on a spectral patch -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Filter Set MeasureTheory ProbabilityTheory DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.PDE.RicciFlow.Soliton DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology Matrix BigOperators
namespace RicciFlow.VolumeDichotomy
variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M]
  [T2Space (TangentBundle 𝓘(ℝ, E) M)]
  {g : SmoothRiemannianMetric 𝓘(ℝ, E) M} {f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯}
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Once the compact principal atlas is fixed, its same flux and Ricci scalar
work for every supported smooth multiplier. The geometric error constants
are chosen before the compact set, the coefficient k, and the temperature. -/
theorem original_joint_divergence_ray_bound_of_zero_avr
    (hn : normalizedGradientRicciSoliton g f) (hdim : Module.finrank ℝ E = 4)
    {o : M} (hzero : BallVolumeRatioLimit g o 0)
    (κ : M → Kernel ℝ M) [∀ x, IsMarkovKernel (κ x)]
    (hcompare : PositiveSourceDuhamelComparisonStatement hn (fun x t => κ x t))
    (hreg : ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ LiWangRegularityStatement hn (fun x t => κ x t) ε)
    (hexclude : ZeroAVRCylinderExclusionStatement hn) :
    ∃ F C R : ℝ, 11 ≤ F ∧ 0 < C ∧ 0 < R ∧
      ∀ {K : Set M} {k : ℝ} (D : SignedJointDivergenceData g f K k),
      (∀ x ∈ K, F ≤ f x ∧ metricScalarAt g x ≤ 5) →
      ∀ (m : C^∞⟮𝓘(ℝ, E), M; ℝ⟯), HasCompactSupport (m : M → ℝ) →
        tsupport (m : M → ℝ) ⊆ K → ∀ T > (0:ℝ),
        let ψ := m*D.om
        |∫ x, axialGlobalRayDensity g f D.rayFlux D.rayRic D.b ψ T x
          ∂(riemannianVolumeMeasure 𝓘(ℝ, E) M g)| ≤
        ∫ x, |ψ x| * (C*signedBandError (f x)+T⁻¹*(4*R+1/2))*
          gaussianWeight (f : M → ℝ) T x ∂(riemannianVolumeMeasure 𝓘(ℝ, E) M g) := by
  obtain ⟨Fr, C, hFr, hC, hrad⟩ := original_radial_bounds_on_scalar_band_of_zero_avr
    hn hdim hzero κ hcompare hreg hexclude
  obtain ⟨Fj, R, hFj, hR, hjet⟩ := original_curvature_jet_bound_on_scalar_band_of_zero_avr
    hn hdim hzero κ hcompare hreg hexclude 0
  refine ⟨max Fr Fj, C, R, hFr.trans (le_max_left _ _), hC, hR, ?_⟩
  intro K k D hext m hm hmK T hT ψ
  apply integral_axialGlobalRayDensity_abs_le_principal_support hn hdim D.rayFlux D.rayRic
    D.b ψ hm.mul_right hT
  intro x hx
  have hmx : m x ≠ 0 := fun hz => hx (by change m x*D.om x = 0; rw [hz,zero_mul])
  have hxK := hmK (subset_tsupport (m : M → ℝ) hmx)
  obtain ⟨hfx,hsx⟩ := hext x hxK
  have hp : 0 < normGradSqFun g f x := by
    linarith only [hn.2.2 x,hsx,hFr,hfx,(le_max_left Fr Fj)]
  obtain ⟨ν,n,hg,hX,hr,_,_⟩ := D.local_data x hxK
  obtain ⟨hνx,e,hON,heν,hen,hd,_,_⟩ := hg.self_of_nhds
  have hν := hg.mono fun y hy => hy.1
  have hh : (fun y => g.inner y (n y) (ν y)) =ᶠ[𝓝 x] fun _ => 0 := by
    filter_upwards [hg] with y hy
    obtain ⟨e',ho',h0',h1',_⟩ := hy.2
    rw [← h1',← h0',ho']
    norm_num
  have hv : g.inner x (ν x) (ν x) = 1 := by rw [← heν, hON]; simp
  have hnu : g.inner x (n x) (n x) = 1 := by rw [← hen, hON]; simp
  have hs := (hrad x ((le_max_left _ _).trans hfx) hsx
    (ν x) (n x) (n x) hv hnu hnu).1
  have hrm : Real.sqrt (normSq0S g x 4 (metricRm04 g x)) ≤ R := by
    have hj := hjet x ((le_max_right _ _).trans hfx) hsx
    unfold curvDerivNorm curvDerivNormSq at hj
    rw [curvCovDeriv_normSq_eq] at hj
    exact hj
  refine ⟨ν, n, hp, hν, hh, hX, hr.self_of_nhds, e,
    signedPrincipalSpectrum g x (potentialUnitNormal g f x), hON, heν, hen, hd,
    D.trace_eq.self_of_nhdsSet hxK, ?_, hrm⟩
  simpa only [← hνx] using hs

end RicciFlow.VolumeDichotomy
