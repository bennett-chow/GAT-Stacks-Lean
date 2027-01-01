/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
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

/-- The actual exterior simple-top spectrum supplies every geometric input
of compact signed-ray internally. The only spectral premise is the genuine
strict top gap on an open neighborhood of the compact test support. Lower
ties are allowed; constants and the produced data are uniform in T. -/
theorem original_compact_signed_ray_from_intrinsic_simple_top
    (hn : normalizedGradientRicciSoliton g f) (hdim : Module.finrank ℝ E = 4)
    {o : M} (hzero : BallVolumeRatioLimit g o 0)
    (κ : M → Kernel ℝ M) [∀ x, IsMarkovKernel (κ x)]
    (hcompare : PositiveSourceDuhamelComparisonStatement hn (fun x t => κ x t))
    (hreg : ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ LiWangRegularityStatement hn (fun x t => κ x t) ε)
    (hexclude : ZeroAVRCylinderExclusionStatement hn) :
    ∃ F C R : ℝ, 11 ≤ F ∧ 0 < C ∧ 0 < R ∧
      ∀ (ψ : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) (Ω : Set M), IsOpen Ω →
      HasCompactSupport (ψ : M → ℝ) → tsupport (ψ : M → ℝ) ⊆ Ω →
      (∀ x ∈ Ω, F ≤ f x ∧ metricScalarAt g x ≤ 5) →
      (∀ x ∈ Ω, signedPrincipalSpectrum g x (potentialUnitNormal g f x) 2 <
        signedPrincipalSpectrum g x (potentialUnitNormal g f x) 0) →
      ∃ (b : C^∞⟮𝓘(ℝ, E), M; ℝ⟯)
        (X : SmoothTangentField (I := 𝓘(ℝ, E)) (M := M))
        (r : C^∞⟮𝓘(ℝ, E), M; ℝ⟯),
        ((b : M → ℝ) =ᶠ[𝓝ˢ (tsupport (ψ : M → ℝ))] fun x =>
          signedPrincipalSpectrum g x (potentialUnitNormal g f x) 1 +
            signedPrincipalSpectrum g x (potentialUnitNormal g f x) 2) ∧
        (∀ x ∈ tsupport (ψ : M → ℝ), ExteriorAxialPrincipalDataAt g f X r x) ∧
        ∀ T : ℝ, 0 < T →
        |∫ x, axialGlobalRayDensity g f X r b ψ T x
          ∂(riemannianVolumeMeasure 𝓘(ℝ, E) M g)| ≤
          ∫ x, |ψ x| * (C * signedBandError (f x) + T⁻¹*(4*R+1/2)) *
            gaussianWeight (f : M → ℝ) T x
              ∂(riemannianVolumeMeasure 𝓘(ℝ, E) M g) := by
  obtain ⟨Fr, C, hFr, hC, hrad⟩ := original_radial_bounds_on_scalar_band_of_zero_avr
    hn hdim hzero κ hcompare hreg hexclude
  obtain ⟨Fj, R, hFj, hR, hjet⟩ := original_curvature_jet_bound_on_scalar_band_of_zero_avr
    hn hdim hzero κ hcompare hreg hexclude 0
  refine ⟨max Fr Fj, C, R, hFr.trans (le_max_left _ _), hC, hR, ?_⟩
  intro ψ Ω hΩ hψ hsupp hext hgap
  have hpos : ∀ x ∈ Ω, 0 < normGradSqFun g f x := by
    intro x hx
    have hfx := (le_max_left Fr Fj).trans (hext x hx).1
    have hs := (hext x hx).2
    have hsol := hn.2.2 x
    have h11 : 11 ≤ f x := hFr.trans hfx
    linarith
  obtain ⟨b, X, r, hb, hdata⟩ := exists_exterior_axial_data_near_compact g f hdim hψ
    hΩ hsupp hpos hgap
  refine ⟨b, X, r, hb, hdata, fun T hT => ?_⟩
  apply integral_axialGlobalRayDensity_abs_le_principal_support hn hdim X r b ψ hψ hT
  intro x hx
  have hxK : x ∈ tsupport (ψ : M → ℝ) := subset_tsupport _ hx
  have hxΩ := hsupp hxK
  obtain ⟨ν, n, he⟩ := hdata x hxK
  obtain ⟨hνx, hXx, hrx, e, hON, heν, hen, hd, ho, hg⟩ := he.self_of_nhds
  have hν : (fun y => ν y) =ᶠ[𝓝 x] fun y => potentialUnitNormal g f y :=
    he.mono fun _ hy => hy.1
  have hX : (fun y => X y) =ᶠ[𝓝 x] fun y => axialYanoFlux g n y :=
    he.mono fun _ hy => hy.2.1
  have hh : (fun y => g.inner y (n y) (ν y)) =ᶠ[𝓝 x] fun _ => 0 := by
    filter_upwards [he] with y hy
    obtain ⟨e', ho', h0', h1', _⟩ := hy.2.2.2
    rw [← h1', ← h0', ho']
    norm_num
  have hv : g.inner x (ν x) (ν x) = 1 := by rw [← heν, hON]; simp
  have hnu : g.inner x (n x) (n x) = 1 := by rw [← hen, hON]; simp
  have hs := (hrad x ((le_max_left _ _).trans (hext x hxΩ).1) (hext x hxΩ).2
    (ν x) (n x) (n x) hv hnu hnu).1
  have hrm : Real.sqrt (normSq0S g x 4 (metricRm04 g x)) ≤ R := by
    have hj := hjet x ((le_max_right _ _).trans (hext x hxΩ).1) (hext x hxΩ).2
    unfold curvDerivNorm curvDerivNormSq at hj
    rw [curvCovDeriv_normSq_eq] at hj
    exact hj
  refine ⟨ν, n, hpos x hxΩ, hν, hh, hX, hrx, e,
    signedPrincipalSpectrum g x (potentialUnitNormal g f x), hON, heν, hen, hd,
    hb.self_of_nhdsSet hxK, ?_, hrm⟩
  simpa only [← hνx] using hs

end RicciFlow.VolumeDichotomy
