/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Entropy.IntervalKernelEnergy
import RicciFlow.Bamler.Entropy.ZeroDimensionEnergy

/-!
# Sharp pointed energy bounds in every finite dimension

The positive-dimensional branches reuse the existing sharp energy estimates.
The zero-dimensional branches use the actual energy, scalar and tensor norms;
the original scalar lower bound at the pole supplies the signed Ricci budget.
-/

set_option autoImplicit false
noncomputable section
open Manifold MeasureTheory Set DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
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

/-- The original sharp density energy bound, now including dimension zero. -/
theorem pointedPerelmanEnergy_le_all_dimensions
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn S) {a b T tau : ℝ} {K : KernelFunction M}
    (hK : IsEvolvingHeatKernel S.family.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.family.metric a b) (hTb : T ≤ b)
    (hflow : Ioo a T ⊆ D.regular) (hcarrier : Icc a T ⊆ D.carrier)
    (htau : tau ∈ Ioc 0 (T - a)) (x : M) :
    densityPerelmanEnergy (S.family.metric (T - tau)) tau
      (fun y => K x T y (T - tau)) ≤ (Module.finrank ℝ E : ℝ) / (2 * tau) := by
  by_cases hn : Module.finrank ℝ E = 0
  · rw [densityPerelmanEnergy_eq_zero_of_finrank_eq_zero hn, hn]
    simp only [Nat.cast_zero, zero_div, le_refl]
  · exact pointedPerelmanEnergy_le S hS hK hg hTb hflow hcarrier htau
      (Nat.pos_of_ne_zero hn) x

/-- The original interval scalar mean bound, with unchanged dimension and time coefficient. -/
theorem integral_conjugate_scalar_le_dim_div_backward_time_on_interval_all_dimensions
    {J : RealTimeInterval} (S : SolutionOn (I := I) (M := M) J)
    (hinterval : OrdConnected J.carrier) (hregular : interior J.carrier ⊆ J.regular)
    (hflow : RicciFlow.Geometry.Flow.IsRicciFlowOn S.base.metric J.carrier)
    {K : KernelFunction M} (hK : IsEvolvingHeatKernelOn S.base.metric J.carrier K)
    {s T : ℝ} (hsT : s < T) (hslab : Icc s T ⊆ J.carrier)
    (p : M) :
    (∫ x, metricScalarAt (S.base.metric s) x
      ∂conjugateKernelMeasure S.base.metric K T p s) ≤
        (Module.finrank ℝ E : ℝ) / (2 * (T - s)) := by
  by_cases hn : Module.finrank ℝ E = 0
  · simp only [metricScalarAt_eq_zero_of_finrank_eq_zero _ hn,
      integral_zero, hn, Nat.cast_zero, zero_div, le_refl]
  · exact integral_conjugate_scalar_le_dim_div_backward_time_on_interval
      S hinterval hregular hflow hK hsT hslab (Nat.pos_of_ne_zero hn) p

/-- The original interval Ricci energy is integrable and obeys the same signed budget
in every finite dimension, including singleton integration windows. -/
theorem conjugate_ricci_energy_integrable_and_le_on_interval_all_dimensions
    {J : RealTimeInterval} (S : SolutionOn (I := I) (M := M) J)
    (hinterval : OrdConnected J.carrier) (hregular : interior J.carrier ⊆ J.regular)
    (hflow : RicciFlow.Geometry.Flow.IsRicciFlowOn S.base.metric J.carrier)
    {K : KernelFunction M} (hK : IsEvolvingHeatKernelOn S.base.metric J.carrier K)
    {s d T Rmin : ℝ} (hsd : s ≤ d) (hdT : d < T) (hslab : Icc s T ⊆ J.carrier)
    (p : M)
    (hR : ∀ x, Rmin ≤ metricScalarAt (S.base.metric s) x) :
    let F := fun t => ∫ x, normSq0S (S.base.metric t) x 2 (metricRicciAt (S.base.metric t) x)
      ∂conjugateKernelMeasure S.base.metric K T p t
    IntegrableOn F (Icc s d) ∧ (∫ t in s..d, F t) ≤
      ((Module.finrank ℝ E : ℝ) / (2 * (T - d)) - Rmin) / 2 := by
  by_cases hn : Module.finrank ℝ E = 0
  · have hR0 := hR p
    rw [metricScalarAt_eq_zero_of_finrank_eq_zero _ hn] at hR0
    have hz (t : ℝ) (x : M) :
        normSq0S (S.base.metric t) x 2 (metricRicciAt (S.base.metric t) x) = 0 := by
      by_contra h
      exact finrank_ne_zero_of_normSq0S_ne_zero (S.base.metric t) x
        (by decide : 0 < 2) _ h hn
    dsimp only
    simp only [hz, integral_zero, intervalIntegral.integral_zero,
      hn, Nat.cast_zero, zero_div, zero_sub]
    exact ⟨integrableOn_zero, div_nonneg (neg_nonneg.mpr hR0) (by norm_num)⟩
  · exact conjugate_ricci_energy_integrable_and_le_on_interval
      S hinterval hregular hflow hK hsd hdT hslab (Nat.pos_of_ne_zero hn) p hR

end RicciFlow.Bamler.Entropy
