/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.SignedAxialGlobalEndpoint
import RicciFlow.VolumeDichotomy.SignedAxialPatchOriginal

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

/-- Uniform original-shrinker constants control compact signed-ray on any
compatible principal-line atlas near the test, including nonorientable lines. -/
theorem original_compact_signed_ray_on_principal_atlas {ι : Type*}
    (hn : normalizedGradientRicciSoliton g f) (hdim : Module.finrank ℝ E = 4)
    {o : M} (hzero : BallVolumeRatioLimit g o 0)
    (κ : M → Kernel ℝ M) [∀ x, IsMarkovKernel (κ x)]
    (hcompare : PositiveSourceDuhamelComparisonStatement hn (fun x t => κ x t))
    (hreg : ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ LiWangRegularityStatement hn (fun x t => κ x t) ε)
    (hexclude : ZeroAVRCylinderExclusionStatement hn) :
    ∃ F C R : ℝ, 11 ≤ F ∧ 0 < C ∧ 0 < R ∧
      ∀ (ν n : ι → SmoothTangentField (I := 𝓘(ℝ, E)) (M := M))
        (b ψ : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) (Ω : Set M) (U : ι → Set M),
      IsOpen Ω → (∀ i, IsOpen (U i)) →
      HasCompactSupport (ψ : M → ℝ) → tsupport (ψ : M → ℝ) ⊆ Ω →
      (∀ x ∈ Ω, ∃ i, x ∈ U i) →
      (∀ i j x, x ∈ U i → x ∈ U j →
        bianchiLineTensor g (n i) x = bianchiLineTensor g (n j) x) →
      (∀ i x, x ∈ U i → F ≤ f x ∧ metricScalarAt g x ≤ 5) →
      (∀ i x, x ∈ U i → ν i x = potentialUnitNormal g f x) →
      (∀ i x, x ∈ U i → g.inner x (n i x) (ν i x) = 0) →
      (∀ i x, x ∈ U i → ∃ (e : Module.Basis (Fin 4) ℝ (TangentSpace 𝓘(ℝ, E) x))
        (μ : Fin 3 → ℝ),
        (∀ i j, g.inner x (e i) (e j) = if i = j then 1 else 0) ∧
        e 0 = ν i x ∧ e 1 = n i x ∧
        pointwiseHorizontalHodgeMatrix g x (fun i => e i.succ) = Matrix.diagonal μ ∧
        b x = μ 1 + μ 2) →
      ∃ (X : SmoothTangentField (I := 𝓘(ℝ, E)) (M := M))
        (r : C^∞⟮𝓘(ℝ, E), M; ℝ⟯),
        ∀ T : ℝ, 0 < T →
        (∀ i x, x ∈ tsupport (ψ : M → ℝ) → x ∈ U i →
          axialGlobalRayDensity g f X r b ψ T x = axialRayDensity g f (n i) b ψ T x) ∧
        |∫ x, axialGlobalRayDensity g f X r b ψ T x
          ∂(riemannianVolumeMeasure 𝓘(ℝ, E) M g)| ≤
          ∫ x, |ψ x| * (C * signedBandError (f x) + T⁻¹*(4*R+1/2)) *
            gaussianWeight (f : M → ℝ) T x
              ∂(riemannianVolumeMeasure 𝓘(ℝ, E) M g) := by
  obtain ⟨Fr,C,hFr,hC,hrad⟩ := original_radial_bounds_on_scalar_band_of_zero_avr
    hn hdim hzero κ hcompare hreg hexclude
  obtain ⟨Fj,R,hFj,hR,hjet⟩ := original_curvature_jet_bound_on_scalar_band_of_zero_avr
    hn hdim hzero κ hcompare hreg hexclude 0
  refine ⟨max Fr Fj,C,R,hFr.trans (le_max_left _ _),hC,hR,?_⟩
  intro ν n b ψ Ω U hΩ hU hψ hsupp hcover hcompat hext hν hh hprincipal
  have hpos : ∀ i x, x ∈ U i → 0 < normGradSqFun g f x := by
    intro i x hx
    have hfx := (le_max_left Fr Fj).trans (hext i x hx).1
    have hs := (hext i x hx).2
    have hsol := hn.2.2 x
    have h11 : 11 ≤ f x := hFr.trans hfx
    linarith
  apply exists_compact_principal_signed_ray_bound hn hdim b ψ hψ hΩ hsupp
    U hU hcover ν n hcompat hν hh hpos
  intro i x hx
  obtain ⟨e,μ,hON,heν,hen,hd,hb⟩ := hprincipal i x hx
  have hv : g.inner x (ν i x) (ν i x) = 1 := by rw [← heν,hON]; simp
  have hn' : g.inner x (n i x) (n i x) = 1 := by rw [← hen,hON]; simp
  have hbnd := (hrad x ((le_max_left _ _).trans (hext i x hx).1) (hext i x hx).2
    (ν i x) (n i x) (n i x) hv hn' hn').1
  have hrm : Real.sqrt (normSq0S g x 4 (metricRm04 g x)) ≤ R := by
    have hj := hjet x ((le_max_right _ _).trans (hext i x hx).1) (hext i x hx).2
    unfold curvDerivNorm curvDerivNormSq at hj
    rw [curvCovDeriv_normSq_eq] at hj
    exact hj
  refine ⟨e,μ,hON,heν,hen,hd,hb,?_,hrm⟩
  simpa only [← hν i x hx] using hbnd

end RicciFlow.VolumeDichotomy
