/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.SignedAxialPatchEstimate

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

/-- Original radial bounds and scalar-band curvature jets supply the compact
signed-ray constants internally. They are chosen before the patch, local
orientation, test function, and Gaussian temperature. -/
theorem original_compact_signed_ray_on_principal_patches
    (hn : normalizedGradientRicciSoliton g f) (hdim : Module.finrank ℝ E = 4)
    {o : M} (hzero : BallVolumeRatioLimit g o 0)
    (κ : M → Kernel ℝ M) [∀ x, IsMarkovKernel (κ x)]
    (hcompare : PositiveSourceDuhamelComparisonStatement hn (fun x t => κ x t))
    (hreg : ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ LiWangRegularityStatement hn (fun x t => κ x t) ε)
    (hexclude : ZeroAVRCylinderExclusionStatement hn) :
    ∃ F C R : ℝ, 11 ≤ F ∧ 0 < C ∧ 0 < R ∧
      ∀ (ν n : SmoothTangentField (I := 𝓘(ℝ, E)) (M := M))
        (b ψ : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) (U : Set M), IsOpen U →
      HasCompactSupport (ψ : M → ℝ) → Function.support (ψ : M → ℝ) ⊆ U →
      (∀ x ∈ U, F ≤ f x ∧ metricScalarAt g x ≤ 5) →
      (∀ x ∈ U, ν x = potentialUnitNormal g f x) →
      (∀ x ∈ U, g.inner x (n x) (ν x) = 0) →
      (∀ x ∈ U, ∃ (e : Module.Basis (Fin 4) ℝ (TangentSpace 𝓘(ℝ, E) x))
        (μ : Fin 3 → ℝ),
        (∀ i j, g.inner x (e i) (e j) = if i = j then 1 else 0) ∧
        e 0 = ν x ∧ e 1 = n x ∧
        pointwiseHorizontalHodgeMatrix g x (fun i => e i.succ) = Matrix.diagonal μ ∧
        b x = μ 1 + μ 2) →
      ∀ T : ℝ, 0 < T →
      |∫ x, axialRayDensity g f n b ψ T x ∂(riemannianVolumeMeasure 𝓘(ℝ, E) M g)| ≤
        ∫ x, |ψ x| * (C * signedBandError (f x) + T⁻¹*(4*R+1/2)) *
          gaussianWeight (f : M → ℝ) T x ∂(riemannianVolumeMeasure 𝓘(ℝ, E) M g) := by
  obtain ⟨Fr,C,hFr,hC,hrad⟩ := original_radial_bounds_on_scalar_band_of_zero_avr
    hn hdim hzero κ hcompare hreg hexclude
  obtain ⟨Fj,R,hFj,hR,hjet⟩ := original_curvature_jet_bound_on_scalar_band_of_zero_avr
    hn hdim hzero κ hcompare hreg hexclude 0
  refine ⟨max Fr Fj,C,R,hFr.trans (le_max_left _ _),hC,hR,?_⟩
  intro ν n b ψ U hU hψ hsupp hext hν hh hprincipal T hT
  have hpos : ∀ x ∈ U, 0 < normGradSqFun g f x := by
    intro x hx
    have hfx := (le_max_left Fr Fj).trans (hext x hx).1
    have hs := (hext x hx).2
    have hh := hn.2.2 x
    have h11 : 11 ≤ f x := hFr.trans hfx
    linarith
  apply integral_axialRayDensity_abs_le_on_patch hn hdim ν n b ψ hU hψ hsupp hν hh hpos hT
  intro x hx
  obtain ⟨e,μ,hON,heν,hen,hd,hb⟩ := hprincipal x hx
  have hv : g.inner x (ν x) (ν x) = 1 := by rw [← heν, hON]; simp
  have hn' : g.inner x (n x) (n x) = 1 := by rw [← hen, hON]; simp
  have hbnd := (hrad x ((le_max_left _ _).trans (hext x hx).1) (hext x hx).2
    (ν x) (n x) (n x) hv hn' hn').1
  have hrm : Real.sqrt (normSq0S g x 4 (metricRm04 g x)) ≤ R := by
    have hj := hjet x ((le_max_right _ _).trans (hext x hx).1) (hext x hx).2
    unfold curvDerivNorm curvDerivNormSq at hj
    rw [curvCovDeriv_normSq_eq] at hj
    exact hj
  refine ⟨e,μ,hON,heν,hen,hd,hb,?_,hrm⟩
  simpa only [← hν x hx] using hbnd

end RicciFlow.VolumeDichotomy
