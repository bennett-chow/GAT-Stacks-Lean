/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.IntervalImprovedL2
import RicciFlow.Bamler.Entropy.ZeroDimensionEnergy

/-! # The original improved weighted estimates in every dimension -/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open RicciFlow.Analysis.Calculus
open scoped Manifold ContDiff

namespace RicciFlow.Bamler.Structure

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Both actual improved integrands retain the same continuous coefficient in every dimension. -/
theorem improved_weighted_L2_estimates_on_interval_all_dimensions
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D)
    (hinterval : OrdConnected D.carrier) (hregular : interior D.carrier ⊆ D.regular)
    (hflow : RicciFlow.Geometry.Flow.IsRicciFlowOn S.base.metric D.carrier)
    {K : KernelFunction M} (hK : IsEvolvingHeatKernelOn S.base.metric D.carrier K)
    {T r θ α Y : ℝ} (hr : 0 < r) (hslab : Icc (T - 2 * r ^ 2) T ⊆ D.carrier)
    (hθ : θ ∈ Ioc (0 : ℝ) (1 / 2)) (p : M)
    (hα : α ∈ Icc (0 : ℝ) (1 / (5120 * ((Module.finrank ℝ E : ℝ) + 2))))
    (hN : -Y ≤ pointedNashEntropy S.base.metric K (T - 2 * r ^ 2) T p) :
    let f := fun t => kernelPotential S.base.metric K t T p
    let q := fun t => normGradSqFun (S.base.metric t) (f t)
    let ν := fun t => conjugateKernelMeasure S.base.metric K T p t
    let t₀ := T - r ^ 2
    let τ₀ := T - t₀
    ((∫ t in (T - r ^ 2)..(T - θ * r ^ 2),
      ∫ x, ((T - t) * normSq0S (S.base.metric t) x 2 (metricRicciAt (S.base.metric t) x) +
        (T - t) * normSq0S (S.base.metric t) x 2 (hessTensorAt (S.base.metric t) (f t) x) +
        q t x + (T - t) * (q t x) ^ 2 + (1 / (T - t)) * Real.exp (α * f t x) + 1 / (T - t)) *
        Real.exp (2 * α * f t x) ∂ν t) ≤
      improvedL2Constant (Module.finrank ℝ E) Y * |Real.log θ|) ∧
    ((∫ x, (τ₀ * |metricScalarAt (S.base.metric t₀) x| +
      τ₀ * |laplacian (LeviCivita (S.base.metric t₀)) (S.base.metric t₀) (f t₀) x| +
      τ₀ * q t₀ x + Real.exp (α * f t₀ x) + 1) * Real.exp (2 * α * f t₀ x) ∂ν t₀) ≤
      improvedL2Constant (Module.finrank ℝ E) Y) := by
  by_cases hn : Module.finrank ℝ E = 0
  · have hr2 : 0 < r ^ 2 := sq_pos_of_pos hr
    have haT : T - 2 * r ^ 2 < T := by linarith
    have hk := hK (T - 2 * r ^ 2) T haT hslab
    have hθ1 : θ ≤ 1 := hθ.2.trans (by norm_num)
    have hab : T - r ^ 2 ≤ T - θ * r ^ 2 :=
      sub_le_sub_left (mul_le_of_le_one_left hr2.le hθ1) T
    have hdT : T - θ * r ^ 2 < T := by linarith [mul_pos hθ.1 hr2]
    let f := fun t => kernelPotential S.base.metric K t T p
    let q := fun t => normGradSqFun (S.base.metric t) (f t)
    let ν := fun t => conjugateKernelMeasure S.base.metric K T p t
    let F := fun t => ∫ x,
      ((T - t) * normSq0S (S.base.metric t) x 2 (metricRicciAt (S.base.metric t) x) +
        (T - t) * normSq0S (S.base.metric t) x 2 (hessTensorAt (S.base.metric t) (f t) x) +
        q t x + (T - t) * (q t x) ^ 2 + (1 / (T - t)) * Real.exp (α * f t x) + 1 / (T - t)) *
        Real.exp (2 * α * f t x) ∂ν t
    let G := fun x => ((T - (T - r ^ 2)) * |metricScalarAt (S.base.metric (T - r ^ 2)) x| +
      (T - (T - r ^ 2)) * |laplacian (LeviCivita (S.base.metric (T - r ^ 2)))
        (S.base.metric (T - r ^ 2)) (f (T - r ^ 2)) x| +
      (T - (T - r ^ 2)) * q (T - r ^ 2) x + Real.exp (α * f (T - r ^ 2) x) + 1) *
      Real.exp (2 * α * f (T - r ^ 2) x)
    change (∫ t in (T - r ^ 2)..(T - θ * r ^ 2), F t) ≤
        improvedL2Constant (Module.finrank ℝ E) Y * |Real.log θ| ∧
      (∫ x, G x ∂ν (T - r ^ 2)) ≤ improvedL2Constant (Module.finrank ℝ E) Y
    rw [hn]
    have hf (t : ℝ) (hat : T - 2 * r ^ 2 ≤ t) (htT : t < T) (x : M) : f t x = 0 :=
      kernelPotential_eq_zero_of_finrank_eq_zero hn hk hat htT le_rfl p x
    have hz (t : ℝ) (x : M) (A : Tensor0SSpace 2 I x) : normSq0S (S.base.metric t) x 2 A = 0 := by
      by_contra h
      exact finrank_ne_zero_of_normSq0S_ne_zero (S.base.metric t) x (by decide : 0 < 2) A h hn
    have hF (t : ℝ) (ht : t ∈ Icc (T - r ^ 2) (T - θ * r ^ 2)) : F t = 2 * (1 / (T - t)) := by
      have hat : T - 2 * r ^ 2 ≤ t := by linarith [ht.1]
      have htT : t < T := ht.2.trans_lt hdT
      let : IsProbabilityMeasure (ν t) := hk.isProbabilityMeasure_conjugate hat htT.le le_rfl p
      simp only [F, q, hz, normGradSqFun_eq_zero_of_finrank_eq_zero hn, hf t hat htT,
        mul_zero, zero_add, zero_pow (by decide : 2 ≠ 0), Real.exp_zero, mul_one,
        integral_const, Measure.real, measure_univ, ENNReal.toReal_one, one_smul]
      ring
    have hc : ContinuousOn (fun t : ℝ => 2 * (1 / (T - t)))
        (Icc (T - r ^ 2) (T - θ * r ^ 2)) :=
      continuousOn_const.mul (continuousOn_const.div (continuousOn_const.sub continuousOn_id)
        (fun t ht => (sub_pos.mpr (ht.2.trans_lt hdT)).ne'))
    have hFi : IntervalIntegrable F volume (T - r ^ 2) (T - θ * r ^ 2) :=
      (hc.congr hF).intervalIntegrable_of_Icc hab
    have htime : (∫ t in (T - r ^ 2)..(T - θ * r ^ 2), 2 * (1 / (T - t))) =
        2 * |Real.log θ| := by
      rw [intervalIntegral.integral_const_mul,
        integral_reciprocal_backward_time (mul_pos hθ.1 hr2)
          (mul_le_of_le_one_left hr2.le hθ1),
        Real.log_mul hθ.1.ne' hr2.ne', abs_of_nonpos (Real.log_nonpos hθ.1.le hθ1)]
      ring
    have hC : 2 ≤ improvedL2Constant 0 Y := by
      have hc0 : 0 ≤ weightedCurvatureTimeConstant 0 Y := by
        unfold weightedCurvatureTimeConstant weightedEnergySourceConstant
          weightedEnergyBoundaryConstant
        positivity
      have ht0 : 2 ≤ improvedL2TimeConstant 0 Y := by
        simp only [improvedL2TimeConstant, Nat.cast_zero, mul_zero, zero_add,
          Real.exp_zero, mul_one]
        linarith only [hc0]
      exact ht0.trans ((le_max_left _ _).trans (le_max_right _ _))
    constructor
    · have hb := intervalIntegral.integral_mono_on hab hFi (hc.intervalIntegrable_of_Icc hab)
        (fun t ht => (hF t ht).le)
      rw [htime] at hb
      exact hb.trans (mul_le_mul_of_nonneg_right hC (abs_nonneg _))
    · have hat : T - 2 * r ^ 2 ≤ T - r ^ 2 := by linarith
      have htT : T - r ^ 2 < T := by linarith
      let : IsProbabilityMeasure (ν (T - r ^ 2)) :=
        hk.isProbabilityMeasure_conjugate hat htT.le le_rfl p
      have hf0 : f (T - r ^ 2) = fun _ => 0 := funext (hf _ hat htT)
      have hG (x : M) : G x = 2 := by
        dsimp only [G, q]
        rw [hf0]
        simp only [metricScalarAt_eq_zero_of_finrank_eq_zero _ hn, laplacian_const,
          normGradSqFun_eq_zero_of_finrank_eq_zero hn, abs_zero, mul_zero, zero_add,
          Real.exp_zero, mul_one]
        norm_num
      have hGi : Integrable G (ν (T - r ^ 2)) := by
        have he : G = fun _ => 2 := funext hG
        rw [he]
        exact integrable_const _
      have hb := integral_mono hGi (integrable_const (improvedL2Constant 0 Y))
        (fun x => (hG x).trans_le hC)
      simpa only [integral_const, Measure.real, measure_univ, ENNReal.toReal_one,
        one_smul] using hb
  · let : NeZero (Module.finrank ℝ E) := ⟨hn⟩
    exact improved_weighted_L2_estimates_on_interval
      S hinterval hregular hflow hK hr hslab hθ p hα hN

end RicciFlow.Bamler.Structure
