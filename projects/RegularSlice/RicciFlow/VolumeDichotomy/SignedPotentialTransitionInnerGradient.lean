/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.SignedPotentialTransitionActual
import DifferentialGeometry.Geometry.Operator.CutoffSupport

/-! # Uniform Gaussian cost of the fixed inner potential cutoff gradient -/
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.DivergenceTheorem
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy
variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The fixed inner gradient has O(1) total Gaussian mass for every T≥4.
The constant is independent of temperature and all spectral regularizations. -/
theorem signedPotentialCutoff_gradient_uniform_integral
    {g : SmoothRiemannianMetric 𝓘(ℝ, E) M} {f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯}
    (hn : normalizedGradientRicciSoliton g f) (hdim : Module.finrank ℝ E = 4) (F : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ T : ℝ, 4 ≤ T →
      Integrable (fun x => Real.sqrt (normGradSqFun g (signedPotentialCutoff f F) x) *
        gaussianWeight (f : M → ℝ) T x)
        (riemannianVolumeMeasure (I := 𝓘(ℝ, E)) (M := M) g) ∧
      (∫ x, Real.sqrt (normGradSqFun g (signedPotentialCutoff f F) x) *
        gaussianWeight (f : M → ℝ) T x
        ∂(riemannianVolumeMeasure (I := 𝓘(ℝ, E)) (M := M) g)) ≤ C := by
  let χ := signedPotentialCutoff f F
  let K := {x | F ≤ f x ∧ f x ≤ F + 1}
  have hK : IsCompact K := signedPotentialTransition_isCompact hn hdim F
  let A := fun x => Real.sqrt (normGradSqFun g χ x)
  have hAc : Continuous A := (normGradSqFun_continuous g χ.contMDiff).sqrt
  have hz (x : M) (hx : x ∉ K) : A x = 0 := by
    obtain ⟨c,hc⟩ := signedPotentialCutoff_constant_germ f F x hx
    have hg := (laplacian_gradient_eq_zero_of_eventuallyEq_const (LeviCivita g) g hc).2
    change Real.sqrt (g.inner x (gradientFun g χ x) (gradientFun g χ x)) = 0
    rw [hg]
    simp only [map_zero,Real.sqrt_zero]
  have hAs : HasCompactSupport A :=
    HasCompactSupport.of_support_subset_isCompact hK (fun x hx => by
      by_contra hh
      exact hx (hz x hh))
  obtain ⟨D,hD⟩ := hK.bddAbove_image hAc.continuousOn
  let μ := riemannianVolumeMeasure (I := 𝓘(ℝ, E)) (M := M) g
  let : IsFiniteMeasureOnCompacts μ := riemannianVolumeMeasure_isFiniteMeasureOnCompacts g
  let C := (max 0 D) * μ.real K
  refine ⟨C,by dsimp [C]; positivity,?_⟩
  intro T hT
  have hi : Integrable (fun x => A x * gaussianWeight (f : M → ℝ) T x) μ :=
    Continuous.integrable_of_hasCompactSupport_riemannianVolumeMeasure g
      (hAc.mul (gaussianSmoothWeight f T).contMDiff.continuous) hAs.mul_right
  refine ⟨hi,?_⟩
  have he (x : M) (hx : x ∈ K) : gaussianWeight (f : M → ℝ) T x ≤ 1 := by
    rw [show (1:ℝ) = Real.exp 0 by simp]
    apply Real.exp_le_exp.mpr
    have hf := normalizedGradientRicciSoliton_potential_nonneg hn x
    have hp : 0 < T := by linarith
    have hneg : -f x/T ≤ 0 := div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hf) hp.le
    exact hneg
  have hb := norm_setIntegral_le_of_norm_le_const (μ := μ) hK.measure_lt_top
    (fun x hx => (show ‖A x * gaussianWeight (f : M → ℝ) T x‖ ≤ max 0 D from by
      change ‖Real.sqrt (normGradSqFun g χ x) * gaussianWeight (f : M → ℝ) T x‖ ≤ max 0 D
      rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (Real.sqrt_nonneg _),
        abs_of_pos (show 0 < gaussianWeight (f : M → ℝ) T x from Real.exp_pos _)]
      simpa only [mul_one] using
        mul_le_mul ((hD ⟨x,hx,rfl⟩).trans (le_max_right _ _)) (he x hx)
          (Real.exp_pos _).le (le_max_left _ _)))
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by rw [hz x hx,zero_mul]),
    Real.norm_eq_abs] at hb
  exact (le_abs_self _).trans hb

end RicciFlow.VolumeDichotomy
