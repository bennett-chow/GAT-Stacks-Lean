/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.AdjointTerminalProbability
import RicciFlow.Analysis.Heat.Evolving.KernelRicciEquation
import RicciFlow.Analysis.Heat.Evolving.RicciConjugate

/-!
# Actual terminal data under reversed Ricci conjugate evolution

Smooth terminal data for the supplied kernel produce the genuine reversed
conjugate equation on a closed scale interval. The affine reference time
is independent of the physical terminal time and may lie outside the
flow. Both closed faces are retained, including exact terminal data.

Positivity, mass and closed joint smoothness are the separate natural APIs
in `AdjointTerminalProbability`; no derived analytic premise is required.
-/

set_option autoImplicit false
noncomputable section

open Bundle Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Analysis.Parabolic DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.PDE.RicciFlow.Entropy
open scoped Topology Manifold ContDiff

namespace RicciFlow.Analysis.Heat.Evolving

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [I.Boundaryless]

/-- The same actual adjoint evolution of smooth terminal data solves the
reverse Ricci conjugate equation on `[δ,L]`. The physical image is inside
`[a,t]`; the reference `T` need not lie in the Ricci-flow time interval.
No positivity of `δ` is needed for this equation producer. -/
theorem IsEvolvingHeatKernel.adjointEvolution_isHeatPotOn_reverse
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {a b t T δ L : ℝ} {K : KernelFunction M}
    (hK : IsEvolvingHeatKernel S.family.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.family.metric a b)
    (hflow : Ioo a b ⊆ D.regular) (hcarrier : Icc a b ⊆ D.carrier)
    (ht : t ∈ Ioc a b) {v : M → ℝ} (hv : ContMDiff I 𝓘(ℝ, ℝ) ∞ v)
    (hδL : δ < L) (ha : a ≤ T - L) (hterminal : T - δ ≤ t) :
    IsHeatPotOn (RealTimeInterval.closed δ L hδL.le) (reverseFamily (flowG S) T)
      (fun r y => -S.scalar (T - r) y)
      (fun r y => Pseudolocality.adjointEvolution S.family.metric K t v (T - r) y) := by
  have hab : a < b := ht.1.trans_le ht.2
  have hj := hK.contMDiffOn_adjointEvolution_reverse hg ht hv ha hterminal
  have hd := (Pseudolocality.analyticOutputs_of_full_kernel hK hab hg).adjointData
    t ht v hv.continuous
  refine ⟨hj.mono (Set.prod_mono_left Ioo_subset_Icc_self), hj.continuousOn, ?_, ?_⟩
  · intro r hr
    exact hj.comp_contMDiff ((contMDiff_const (c := r)).prodMk contMDiff_id)
      (fun y => ⟨hr, mem_univ y⟩)
  · intro r hr y
    have hq : T - r ∈ Ioo a t := ⟨by linarith [hr.2], by linarith [hr.1]⟩
    have hqslab : T - r ∈ Icc a b := ⟨hq.1.le, hq.2.le.trans ht.2⟩
    have hvol : volumeRateWithin S.family.metric a b (T - r) y =
        -S.scalar (T - r) y := by
      change volumeRateWithin S.base.metric a b (T - r) y = -S.scalar (T - r) y
      exact Pseudolocality.ricci_volumeRateWithin_eq_neg_scalar S hS hab
        hcarrier hflow hg hqslab y
    have hh := ((hd.2.2.1 (T - r) ⟨hq.1.le, hq.2⟩ y).hasDerivAt
      (Icc_mem_nhds hq.1 hq.2)).comp r ((hasDerivAt_id r).const_sub T)
    refine hh.congr_deriv ?_
    rw [hvol]
    simp only [sliceLaplacian, laplacianAt, reverseFamily, flowG,
      SolutionOn.family, SolutionFamily.connection, LeviCivita]
    ring

end RicciFlow.Analysis.Heat.Evolving
