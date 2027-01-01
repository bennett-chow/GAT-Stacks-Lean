/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Entropy.IntervalHessianEnergy
import RicciFlow.Bamler.Entropy.ZeroDimensionEnergy

/-!
# Original interval dissipation and Hessian energy in every dimension

The positive branches reuse the existing estimates. Zero-dimensional energies
vanish in the actual integrands, and the original entropy/scalar bounds at the
pole supply the signs of the unchanged budgets.
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.PDE.RicciFlow.Entropy
open RicciFlow.Analysis.Heat.Evolving
open scoped Manifold ContDiff

namespace RicciFlow.Bamler.Entropy

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The original zero-endpoint dissipation identity and bound in every dimension.
The W term is evaluated at the genuine positive scale L. -/
theorem pointedDissipation_integrable_and_bound_on_interval_all_dimensions
    {J : RealTimeInterval} (S : SolutionOn (I := I) (M := M) J)
    (hinterval : OrdConnected J.carrier) (hregular : interior J.carrier ⊆ J.regular)
    (hflow : RicciFlow.Geometry.Flow.IsRicciFlowOn S.base.metric J.carrier)
    {K : KernelFunction M} (hK : IsEvolvingHeatKernelOn S.base.metric J.carrier K)
    {T L Y : ℝ} (hL : 0 < L) (hslab : Icc (T - 2 * L) T ⊆ J.carrier) (p : M)
    (hN : -Y ≤ pointedNashEntropy S.base.metric K (T - 2 * L) T p) :
    IntervalIntegrable (pointedDissipation S.base.metric K T p) volume 0 L ∧
      (∫ τ in 0..L, pointedDissipation S.base.metric K T p τ) =
        -densityWEntropy (S.base.metric (T - L)) L (fun y => K p T y (T - L)) ∧
      0 ≤ (∫ τ in 0..L, pointedDissipation S.base.metric K T p τ) ∧
      (∫ τ in 0..L, pointedDissipation S.base.metric K T p τ) ≤ 2 * Y := by
  by_cases hn : Module.finrank ℝ E = 0
  · have haT : T - 2 * L < T := by linarith
    have hk := hK (T - 2 * L) T haT hslab
    have hN0 := pointedNashEntropy_eq_zero_of_finrank_eq_zero hn hk le_rfl haT le_rfl p
    have hY : 0 ≤ Y := by rw [hN0] at hN; linarith only [hN]
    have hw := pointedWEntropy_eq_zero_of_finrank_eq_zero hn hk
      (s := T - L) (t := T) (by linarith) (by linarith) le_rfl p
    simp only [sub_sub_cancel] at hw
    have hf : pointedDissipation S.base.metric K T p = fun _ => 0 :=
      funext (pointedDissipation_eq_zero_of_finrank_eq_zero hn S.base.metric K T p)
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hf]
      exact intervalIntegrable_const
    · simp only [hf, intervalIntegral.integral_zero, hw, neg_zero]
    · simp only [hf, intervalIntegral.integral_zero, le_refl]
    · simp only [hf, intervalIntegral.integral_zero]
      exact mul_nonneg (by norm_num) hY
  · let : NeZero (Module.finrank ℝ E) := ⟨hn⟩
    exact pointedDissipation_integrable_and_bound_on_interval
      S hinterval hregular hflow hK hL hslab p hN

/-- The actual original Hessian energy retains its budget and integrability,
including dimension zero and singleton integration windows. -/
theorem kernelPotential_hessian_energy_integrable_and_le_on_interval_all_dimensions
    {J : RealTimeInterval} (S : SolutionOn (I := I) (M := M) J)
    (hinterval : OrdConnected J.carrier) (hregular : interior J.carrier ⊆ J.regular)
    (hflow : RicciFlow.Geometry.Flow.IsRicciFlowOn S.base.metric J.carrier)
    {K : KernelFunction M} (hK : IsEvolvingHeatKernelOn S.base.metric J.carrier K)
    {T τ₀ τ₁ Y Rmin : ℝ} (hτ₀ : 0 < τ₀) (horder : τ₀ ≤ τ₁)
    (hslab : Icc (T - 2 * τ₁) T ⊆ J.carrier) (p : M)
    (hN : -Y ≤ pointedNashEntropy S.base.metric K (T - 2 * τ₁) T p)
    (hR : ∀ x, Rmin ≤ metricScalarAt (S.base.metric (T - τ₁)) x) :
    let F := fun t => ∫ x, normSq0S (S.base.metric t) x 2
      (hessTensorAt (S.base.metric t) (kernelPotential S.base.metric K t T p) x)
      ∂conjugateKernelMeasure S.base.metric K T p t
    IntegrableOn F (Icc (T - τ₁) (T - τ₀)) ∧
      (∫ t in (T - τ₁)..(T - τ₀), F t) ≤
        (4 * Y + 3 * (Module.finrank ℝ E : ℝ) / 2) / τ₀ - 2 * Rmin := by
  by_cases hn : Module.finrank ℝ E = 0
  · have hτ₁ : 0 < τ₁ := hτ₀.trans_le horder
    have haT : T - 2 * τ₁ < T := by linarith
    have hk := hK (T - 2 * τ₁) T haT hslab
    have hN0 := pointedNashEntropy_eq_zero_of_finrank_eq_zero hn hk le_rfl haT le_rfl p
    have hY : 0 ≤ Y := by rw [hN0] at hN; linarith only [hN]
    have hR0 := hR p
    rw [metricScalarAt_eq_zero_of_finrank_eq_zero _ hn] at hR0
    have hz (t : ℝ) (x : M) : normSq0S (S.base.metric t) x 2
        (hessTensorAt (S.base.metric t) (kernelPotential S.base.metric K t T p) x) = 0 := by
      by_contra h
      exact finrank_ne_zero_of_normSq0S_ne_zero (S.base.metric t) x
        (by decide : 0 < 2) _ h hn
    dsimp only
    simp only [hz, integral_zero, intervalIntegral.integral_zero,
      hn, Nat.cast_zero, mul_zero, zero_div, add_zero]
    refine ⟨integrableOn_zero, ?_⟩
    have hdiv : 0 ≤ 4 * Y / τ₀ := div_nonneg (mul_nonneg (by norm_num) hY) hτ₀.le
    linarith only [hdiv, hR0]
  · let : NeZero (Module.finrank ℝ E) := ⟨hn⟩
    exact kernelPotential_hessian_energy_integrable_and_le_on_interval
      S hinterval hregular hflow hK hτ₀ horder hslab p hN hR

end RicciFlow.Bamler.Entropy
