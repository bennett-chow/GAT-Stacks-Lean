/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.SignedAxialCoercivity
import RicciFlow.VolumeDichotomy.SignedTopProjectionBoundAny
import RicciFlow.VolumeDichotomy.SignedGapFirstOrderExterior

/-! # Uniform four-direction rotation for every principal representative -/
noncomputable section
open Bundle Filter Set MeasureTheory ProbabilityTheory DifferentialGeometry
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.PDE.RicciFlow.Soliton
open DifferentialGeometry.PDE.RicciFlow
open scoped Manifold ContDiff Topology BigOperators Matrix Matrix.Norms.Frobenius
namespace RicciFlow.VolumeDichotomy
variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]
  [SigmaCompactSpace M] [ConnectedSpace M] [T2Space (TangentBundle 𝓘(ℝ, E) M)]
  {g : SmoothRiemannianMetric 𝓘(ℝ, E) M} {f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯}
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The actual rotation pays the ambient Dirichlet energy of every centered top-field
germ on the fixed-gap band. The normal derivative produces an explicit quadratic
radial error and its coefficient is independent of the point and representative. -/
theorem original_signed_rotation_for_every_principal_germ_of_zero_avr
    (hn : normalizedGradientRicciSoliton g f) (hdim : Module.finrank ℝ E = 4)
    {o : M} (hzero : BallVolumeRatioLimit g o 0)
    (κ : M → Kernel ℝ M) [∀ x, IsMarkovKernel (κ x)]
    (hcompare : PositiveSourceDuhamelComparisonStatement hn (fun x t => κ x t))
    (hreg : ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ LiWangRegularityStatement hn (fun x t => κ x t) ε)
    (hexclude : ZeroAVRCylinderExclusionStatement hn) {γ : ℝ} (hγ : 0 < γ) :
    ∃ F C : ℝ, 11 ≤ F ∧ 0 < C ∧ ∀ x, F ≤ f x → metricScalarAt g x ≤ 5 →
      ∀ (b : Fin 3 → TangentSpace 𝓘(ℝ, E) x) (G : PotentialSynchronousFrameAt g f x b)
        (μ : Fin 3 → ℝ) (k : Fin 3),
      horizontalHodgeSectionalMatrix g G.horizontal x = Matrix.diagonal μ →
      (∀ j, j ≠ k → γ ≤ μ k - μ j) →
      horizontalHodgeSectionalMatrix g G.horizontal x ∈ simpleTopProjectionDomain →
      ∀ u : Fin 3 → C^∞⟮𝓘(ℝ, E), M; ℝ⟯,
        (∀ j, u j x = if j = k then 1 else 0) →
        (∀ᶠ y in 𝓝 x,
          g.inner y (topCoefficientsField G.horizontal u y)
            (topCoefficientsField G.horizontal u y) = 1 ∧
          g.inner y (topCoefficientsField G.horizontal u y) (G.normal y) = 0 ∧
          horizontalHodgeSectionalMatrix g G.horizontal y *ᵥ (fun j => u j y) =
            Matrix.trace (horizontalHodgeSectionalMatrix g G.horizontal y *
              topLineProjection (horizontalHodgeSectionalMatrix g G.horizontal y)) •
                (fun j => u j y)) →
        let n := topCoefficientsField G.horizontal u
        let e := signedDifferentiationFrame g hdim x
        let H := horizontalHodgeSectionalMatrix g G.horizontal
        let K := ∑ i, ∑ j ∈ Finset.univ.erase k,
          (mvfderiv 𝓘(ℝ, E) (fun y => H y j k) x (e i x))^2/(μ k-μ j)
        γ * (∑ i, g.inner x (metricCov g (fun y => n y) x (e i x))
          (metricCov g (fun y => n y) x (e i x))) ≤ K+C*(signedBandError (f x))^2 := by
  obtain ⟨F,B,hF,hB,hν⟩ := original_normal_derivative_bound_on_scalar_band_of_zero_avr hn hdim
    hzero κ hcompare hreg hexclude
  refine ⟨F,4*γ*B^2,hF,by positivity,?_⟩
  intro x hx hs b G μ k hd hgap hdom u hu hue n e H K
  have hp : 0 < normGradSqFun g f x := by linarith only [hn.2.2 x,hF,hx,hs]
  have he' : ∀ᶠ y in 𝓝 x, (∑ j, (u j y)^2) = 1 ∧
      H y *ᵥ (fun j => u j y) =
      Matrix.trace (H y * topLineProjection (H y)) • (fun j => u j y) := by
    filter_upwards [hue,G.orthonormal_germ] with y hy ho
    exact ⟨(topCoefficientsField_normSq g G.horizontal u y ho.2.2).symm.trans hy.1,hy.2.2⟩
  have hh : (fun y => g.inner y (n y) (G.normal y)) =ᶠ[𝓝 x] fun _ => 0 :=
    hue.mono fun _ hy => hy.2.1
  have hi (i : Fin 4) :
      γ * g.inner x (metricCov g (fun y => n y) x (e i x)) (metricCov g (fun y => n y) x (e i x)) -
        γ*(B*signedBandError (f x))^2 ≤ ∑ j ∈ Finset.univ.erase k,
          (mvfderiv 𝓘(ℝ, E) (fun y => H y j k) x (e i x))^2/(μ k-μ j) := by
    have hrot := horizontal_unit_top_field_directional_coercive g f hdim x b G μ k hγ hd hgap
      hdom u hu he' (e i x)
    apply horizontal_rotation_coercive_with_radial_bound g G.normal n x (e i x) hγ.le
      G.orthonormal_germ.self_of_nhds.1 hue.self_of_nhds.1 hh _ hrot
    have hcov := congrArg (fun L => L (e i x)) (G.normal_covDerivative hp)
    rw [hcov]
    exact hν x hx hs (e i x) (by
      simpa [e] using signedDifferentiationFrame_orthonormal g hdim x i i)
  have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin 4))) (fun i _ => hi i)
  rw [Finset.sum_sub_distrib,← Finset.mul_sum] at hsum
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hsum
  dsimp only [K]
  linarith only [hsum]

end RicciFlow.VolumeDichotomy
