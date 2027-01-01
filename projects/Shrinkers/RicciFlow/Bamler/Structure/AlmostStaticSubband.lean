/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.AlmostStaticIntegral

/-! # The actual almost-static Ricci budget on subintervals -/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving
open scoped Manifold ContDiff ENNReal

namespace RicciFlow.Bamler.Structure

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Every ordered subinterval inherits the actual scale-normalized Ricci
energy bound from the literal almost-static definition, with integrability. -/
theorem IsAlmostStatic.ricci_energy_on_subband_le
    {J : RealTimeInterval} {S : SolutionOn (I := I) (M := M) J}
    {K : KernelFunction M} {a b s d T ε r : ℝ} {p : M}
    (h : IsAlmostStatic S K T ε r p) (hS : IsSolutionOn S)
    (hK : IsEvolvingHeatKernel S.base.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.base.metric a b)
    (ha : a ≤ splittingStart T ε r) (hTb : T ≤ b)
    (hflow : Ioo a T ⊆ J.regular) (hsd : s ≤ d)
    (hband : Icc s d ⊆ Icc (splittingStart T ε r) (splittingEnd T ε r)) :
    let F := fun t => ∫ x, normSq0S (S.base.metric t) x 2 (metricRicciAt (S.base.metric t) x)
      ∂conjugateKernelMeasure S.base.metric K T p t
    IntegrableOn F (Icc s d) ∧ r ^ 2 * (∫ t in s..d, F t) ≤ ε := by
  dsimp only
  let u := splittingStart T ε r
  let v := splittingEnd T ε r
  let F := fun t => ∫ x, normSq0S (S.base.metric t) x 2 (metricRicciAt (S.base.metric t) x)
    ∂conjugateKernelMeasure S.base.metric K T p t
  obtain ⟨huv, hvT⟩ := splitting_time_order (T := T) h.epsilon_pos h.epsilon_lt_one h.radius_pos
  have hcarrier : Icc u v ⊆ J.carrier :=
    (Icc_subset_Icc le_rfl hvT.le).trans h.time_domain
  have hi := (integral_conjugate_ricciSq_integrable_and_eq S hS hflow hg hK ha huv.le
    hvT.le hTb hcarrier p).1
  have hi' : IntegrableOn F (Icc u v) :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le huv.le).mp hi
  have hb := h.ricci_energy
  rw [staticRicciEnergy_eq_ofReal_integral S hS hK hg hflow ha hTb hcarrier
    h.epsilon_pos h.epsilon_lt_one h.radius_pos p] at hb
  have hreal := (ENNReal.ofReal_le_ofReal_iff h.epsilon_pos.le).mp hb
  have hsub := intervalIntegral.integral_mono_interval
    (hband (left_mem_Icc.mpr hsd)).1 hsd (hband (right_mem_Icc.mpr hsd)).2
    (Eventually.of_forall (fun t => integral_nonneg (fun x => normSq0S_nonneg _ _ _ _))) hi
  exact ⟨hi'.mono_set hband,
    (mul_le_mul_of_nonneg_left hsub (sq_nonneg r)).trans hreal⟩

end RicciFlow.Bamler.Structure
