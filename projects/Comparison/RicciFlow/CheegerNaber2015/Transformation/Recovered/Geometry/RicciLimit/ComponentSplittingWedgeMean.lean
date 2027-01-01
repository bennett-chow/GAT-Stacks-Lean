/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.Transformation.Recovered.MeasureTheory.ExteriorMeanError
import RicciFlow.CheegerNaber2015.Transformation.Recovered.Geometry.RicciLimit.ComponentSplittingRealErrors
import RicciFlow.CheegerNaber2015.Laplacian.Geometry.Metric.GradientExteriorNorm
import RicciFlow.CheegerNaber2015.Transformation.Recovered.MeasureTheory.PositiveReferenceMean

/-! First moments of the actual differential wedge of a component splitting. -/
noncomputable section
open Bundle Manifold Set MeasureTheory Finset
open scoped Manifold ContDiff ENNReal ProbabilityTheory
namespace DifferentialGeometry
open Geometry.Operator Geometry.Riemannian Integral.Measure
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
universe u
private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- One positive constant, chosen before the manifold and splitting map, bounds
the actual first absolute moment of the differential-wedge error. -/
theorem exists_pos_componentSplitting_wedge_error_bound (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧
    ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
      [T2Space M] [SigmaCompactSpace M]
      (g : SmoothRiemannianMetric I M) (v : Fin k → M → ℝ) (o : M) {r ε : ℝ},
      IsComponentSplittingOnBall g v o r ε → ε ≤ 1 →
      letI : MeasurableSpace M := borel M
      letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
      let ν := (riemannianVolumeMeasure I M g)[|riemannianBallOf g o r]
      let F := fun x : M =>
        letI : NormedSpace ℝ (TangentSpace I x) := inferInstance
        letI : InnerProductSpace ℝ (TangentSpace I x →L[ℝ] ℝ) := inferInstance
        ‖exteriorPower.ιMulti ℝ k (show Fin k → TangentSpace I x →L[ℝ] ℝ from
          fun a => mfderiv I 𝓘(ℝ, ℝ) (v a) x)‖
      Integrable F ν ∧ (∫ x, |F x - 1| ∂ν) ≤ C * ε := by
  obtain ⟨D, hD, hbound⟩ := MeasureTheory.exists_nonneg_integral_exterior_error_bound
    k (B := 2) (by norm_num)
  let C := 1 + D * (k : ℝ) ^ 2
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C, hC, ?_⟩
  intro M _ _ _ _ _ g v o r ε h hε
  let : MeasurableSpace M := borel M
  let : BorelSpace M := ⟨rfl⟩
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  let ν := (riemannianVolumeMeasure I M g)[|riemannianBallOf g o r]
  let : IsProbabilityMeasure ν :=
    ProbabilityTheory.cond_isProbabilityMeasure_of_finite h.mass_ne_zero h.mass_ne_top
  let w (x : M) (a : Fin k) := gradFun g (v a) x
  have hU : IsOpen (riemannianBallOf g o r) :=
    isOpen_lt (continuous_riemannianEDist g o) continuous_const
  have hw : ∀ᵐ x ∂ν, ∀ a, ‖w x a‖ ≤ (2 : ℝ) := by
    apply ProbabilityTheory.ae_cond_of_forall_mem hU.measurableSet
    intro x hx a
    change Real.sqrt (g.inner x (gradFun g (v a) x) (gradFun g (v a) x)) ≤ 2
    exact (h.gradient a x hx).trans (by linarith)
  have hi (a b : Fin k) : Integrable (fun x => inner ℝ (w x a) (w x b) -
      if a = b then 1 else 0) ν := (h.real_error_bounds.1 a b).1
  obtain ⟨hF, herr⟩ := hbound M (fun x : M => TangentSpace I x) ν w hi hw
  have hnorm (x : M) := norm_exterior_gradient_eq_norm_exterior_mfderiv g v x
  dsimp only
  refine ⟨?_, ?_⟩
  · simpa only [w, hnorm] using hF
  · have hs : (∑ a, ∑ b, ∫ x, |inner ℝ (w x a) (w x b) -
        if a = b then 1 else 0| ∂ν) ≤ (k : ℝ) ^ 2 * ε := by
      calc
        _ ≤ ∑ _a : Fin k, ∑ _b : Fin k, ε :=
          Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ =>
            (h.real_error_bounds.1 a b).2.2
        _ = _ := by simp [pow_two, mul_assoc]
    have hfinal := herr.trans (mul_le_mul_of_nonneg_left hs hD)
    have hscalar : D * ((k : ℝ) ^ 2 * ε) ≤ C * ε := by
      dsimp [C]
      nlinarith [h.tolerance_pos]
    have hfinal := hfinal.trans hscalar
    simpa only [w, hnorm] using hfinal
end DifferentialGeometry
