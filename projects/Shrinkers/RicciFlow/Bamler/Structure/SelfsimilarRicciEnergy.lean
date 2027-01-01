/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.AlmostSelfsimilar
import RicciFlow.Bamler.Entropy.PointedRicciEnergyBound

/-! # Uniform Ricci energy on a selfsimilar subband -/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff

namespace RicciFlow.Bamler.Structure

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Selfsimilarity supplies the initial scalar lower bound in the uniform
Ricci-energy estimate. No Nash anchor or connectedness is required. -/
theorem IsAlmostSelfsimilar.ricci_energy_on_subband_le
    {J : RealTimeInterval} {S : SolutionOn (I := I) (M := M) J}
    {K : KernelFunction M} {a b s d T δ r : ℝ} {p : M}
    (h : IsAlmostSelfsimilar S K T δ r p) (hS : IsSolutionOn S)
    (hK : IsEvolvingHeatKernel S.base.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.base.metric a b)
    (ha : a ≤ splittingStart T δ r) (hTb : T ≤ b)
    (hflow : Ioo a T ⊆ J.regular) (hcarrier : Icc a T ⊆ J.carrier)
    (hn : 0 < Module.finrank ℝ E) (hsd : s ≤ d)
    (hband : Icc s d ⊆ Icc (splittingStart T δ r) (splittingEnd T δ r)) :
    let F := fun t => ∫ x, normSq0S (S.base.metric t) x 2 (metricRicciAt (S.base.metric t) x)
      ∂conjugateKernelMeasure S.base.metric K T p t
    IntegrableOn F (Icc s d) ∧ (∫ t in s..d, F t) ≤
      ((Module.finrank ℝ E : ℝ) / (2 * (T - d)) + δ * r⁻¹ ^ 2) / 2 := by
  have hs := hband (left_mem_Icc.mpr hsd)
  have hd := hband (right_mem_Icc.mpr hsd)
  have hdT := hd.2.trans_lt
    (splitting_time_order (T := T) h.epsilon_pos h.epsilon_lt_one h.radius_pos).2
  have hh := conjugate_ricci_energy_integrable_and_le_of_initial_scalar_lower S hS hK hg
    hflow hcarrier (ha.trans hs.1) hsd hdT hTb hn p
    (fun x => by simpa only [SolutionOn.family_metric] using h.scalar_lower s hs x)
  simpa only [neg_mul, sub_neg_eq_add] using hh

end RicciFlow.Bamler.Structure
