/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.SignedTopProjectionBoundRepresentative
import RicciFlow.VolumeDichotomy.SignedGapFirstOrderExterior

/-! # Uniform physical lower-plane projection derivatives on a fixed-gap band -/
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

/-- The same uniform actual ∇P bound holds for arbitrary smooth representatives
of the given principal germs. This permits the representative fixed inside a
compact integral, with constants chosen before all points and fields. -/
theorem original_principal_representative_projection_bound_of_zero_avr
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
        ∀ ν n : SmoothTangentField (I := 𝓘(ℝ, E)) (M := M),
        (fun y => ν y) =ᶠ[𝓝 x] (fun y => G.normal y) →
        (fun y => n y) =ᶠ[𝓝 x] (fun y => topCoefficientsField G.horizontal u y) →
        Real.sqrt (normSq0S g x 3 (metricNabla0S g
          (bianchiLowerPlaneTensor g ν n) x)) ≤ C := by
  obtain ⟨FC,J,hFC,hJ,hcoeff⟩ := original_synchronous_hodge_first_derivative_bound_of_zero_avr
    hn hdim hzero κ hcompare hreg hexclude
  obtain ⟨FN,N,_,hN,hnormal⟩ := original_normal_derivative_bound_on_scalar_band_of_zero_avr
    hn hdim hzero κ hcompare hreg hexclude
  refine ⟨max FC FN,16*(2*J/γ+2*N),hFC.trans (le_max_left _ _),by positivity,?_⟩
  intro x hx hS b G μ k hdiag hgap hdom u hu0 hue ν n hνrep hnrep
  have hxC := (le_max_left _ _).trans hx
  have hxN := (le_max_right _ _).trans hx
  have hfx : 11 ≤ f x := hFC.trans hxC
  have hp : 0 < normGradSqFun g f x := by have he := hn.2.2 x; linarith
  have herror : signedBandError (f x) ≤ 1 := by
    apply (inv_le_one₀ (Real.sqrt_pos.mpr (by linarith : 0 < 1+f x))).mpr
    exact Real.one_le_sqrt.mpr (by linarith)
  have hnormal' (V : TangentSpace 𝓘(ℝ, E) x) (hV : g.inner x V V = 1) :
      tangentMetricNorm g x (metricCov g (fun y => G.normal y) x V) ≤ N := by
    have hcov := congrArg (fun L => L V) (G.normal_covDerivative hp)
    rw [hcov]
    exact (hnormal x hxN hS V hV).trans (mul_le_of_le_one_right hN.le herror)
  exact (principal_representative_derivative_and_projection_bound
    g f hdim x b G μ k hγ hJ.le hN.le
    hdiag hgap hdom (hcoeff x hxC hS b G) hnormal' u hu0 hue ν n hνrep hnrep).2

end RicciFlow.VolumeDichotomy
