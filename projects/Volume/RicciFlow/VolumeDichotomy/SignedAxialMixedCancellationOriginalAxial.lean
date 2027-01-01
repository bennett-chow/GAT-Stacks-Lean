/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.SignedAxialMixedCancellationPrincipalAxial
import RicciFlow.VolumeDichotomy.SignedAxialEnergyBounds
import RicciFlow.VolumeDichotomy.SignedBianchiExteriorBoundsPrincipal
import RicciFlow.VolumeDichotomy.SignedPlaneDivergenceConclusion

/-! # Original exterior estimate for the genuine axial top derivative -/
noncomputable section
open Bundle Filter Set MeasureTheory ProbabilityTheory DifferentialGeometry
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.PDE.RicciFlow.Soliton
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.CheegerGromovCompactness
open scoped Manifold ContDiff Topology BigOperators Matrix
namespace RicciFlow.VolumeDichotomy
variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]
  [SigmaCompactSpace M] [ConnectedSpace M] [T2Space (TangentBundle 𝓘(ℝ, E) M)]
  {g : SmoothRiemannianMetric 𝓘(ℝ, E) M} {f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯}
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The actual principal derivative n(w) is controlled by the same ambient
energy as the signed core and the original geometric divergence error. -/
theorem original_axial_mixed_top_axial_derivative_of_zero_avr
    (hn : normalizedGradientRicciSoliton g f) (hdim : Module.finrank ℝ E = 4)
    {o : M} (hzero : BallVolumeRatioLimit g o 0)
    (κ : M → Kernel ℝ M) [∀ x, IsMarkovKernel (κ x)]
    (hcompare : PositiveSourceDuhamelComparisonStatement hn (fun x t => κ x t))
    (hreg : ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ LiWangRegularityStatement hn (fun x t => κ x t) ε)
    (hexclude : ZeroAVRCylinderExclusionStatement hn) :
    ∃ F C : ℝ, 11 ≤ F ∧ 0 < C ∧ ∀ x, F ≤ f x → metricScalarAt g x ≤ 5 →
      ∀ (ν n : SmoothTangentField (I := 𝓘(ℝ, E)) (M := M))
        (w : C^∞⟮𝓘(ℝ, E), M; ℝ⟯),
      BianchiActualPrincipalGerm g f x ν n →
      ((w : M → ℝ) =ᶠ[𝓝 x] fun y =>
        signedPrincipalSpectrum g y (potentialUnitNormal g f y) 0) →
      |w x| ≤ 5 →
      let frame := signedDifferentiationFrame g hdim x
      let X := Real.sqrt (∑ i, g.inner x (metricCov g (fun y => n y) x (frame i x))
        (metricCov g (fun y => n y) x (frame i x)))
      |mvfderiv 𝓘(ℝ, E) w x (n x)| ≤ C*(X+signedBandError (f x)) := by
  obtain ⟨Fr,R,hFr,hR,hrm⟩ := original_curvature_jet_bound_on_scalar_band_of_zero_avr
    hn hdim hzero κ hcompare hreg hexclude 0
  obtain ⟨Fd,D,hFd,hD,hdiv⟩ := original_signed_plane_divergence_bound_on_scalar_band_of_zero_avr
    hn hdim hzero κ hcompare hreg hexclude
  refine ⟨max Fr Fd,20+16*R+D,hFr.trans (le_max_left _ _),by positivity,?_⟩
  intro x hf hs ν n w hpr hw hW frame X
  obtain ⟨e,he,hν,hn',_,_,_⟩ := (hpr.self_of_nhds).2
  have hnunit : g.inner x (n x) (n x) = 1 := by rw [← hn',he]; simp
  have hνg : (fun y => ν y) =ᶠ[𝓝 x] potentialUnitNormal g f := hpr.mono fun _ h => h.1
  have hpg : ∀ᶠ y in 𝓝 x, ∃ (e : Module.Basis (Fin 4) ℝ (TangentSpace 𝓘(ℝ, E) y))
      (μ : Fin 3 → ℝ),
      (∀ i j, g.inner y (e i) (e j) = if i=j then 1 else 0) ∧
      e 0 = ν y ∧ e 1 = n y ∧
      pointwiseHorizontalHodgeMatrix g y (fun j => e j.succ) = Matrix.diagonal μ ∧ w y = μ 0 := by
    filter_upwards [hpr,hw] with y hy hwy
    obtain ⟨ey,hey,hyν,hyn,hyd,_,_⟩ := hy.2
    exact ⟨ey,_,hey,hyν,hyn,hyd,hwy⟩
  have ha := axial_mixed_principal_top_axial_derivative_bound g ν n w x hdim hpg
  have hH := (signed_axial_flux_energy_bounds g hdim n x hnunit).1
  have hRm : Real.sqrt (normSq0S g x 4 (metricRm04 g x)) ≤ R := by
    have hj := hrm x ((le_max_left _ _).trans hf) hs
    unfold curvDerivNorm curvDerivNormSq at hj
    rw [curvCovDeriv_normSq_eq] at hj
    exact hj
  have hE := (signedPlaneTensor_norm_le_curvature g ν x e he hν).trans
    (mul_le_mul_of_nonneg_left hRm (by norm_num : (0:ℝ) ≤ 4))
  have hd := hdiv x ((le_max_right _ _).trans hf) hs ν hνg (n x) hnunit
  change |axialDivergence g n x| ≤ 4*X at hH
  change |mvfderiv 𝓘(ℝ, E) w x (n x)| ≤ |w x| *|axialDivergence g n x| +
    4*Real.sqrt (normSq0S g x 2 (signedPlaneTensor g ν x))*X +
      |covDiv0SField g (signedPlaneTensor g ν) x ![n x]| at ha
  have hX : 0 ≤ X := Real.sqrt_nonneg _
  have he0 : 0 ≤ signedBandError (f x) := by unfold signedBandError; positivity
  have h1 := mul_le_mul hW hH (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 5)
  have h2 := mul_le_mul_of_nonneg_right hE hX
  nlinarith only [ha,h1,h2,hd,mul_nonneg hD.le hX,
    mul_nonneg (by positivity : 0 ≤ 20+16*R) he0]

end RicciFlow.VolumeDichotomy
