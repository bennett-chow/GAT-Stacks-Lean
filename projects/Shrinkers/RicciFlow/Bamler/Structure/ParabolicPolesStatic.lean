/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.TwoPoleAlmostStatic
import RicciFlow.Analysis.Heat.Evolving.ParabolicTransport

/-! # Almost staticity of temporally separated poles in one actual P-star ball -/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.PDE.RicciFlow.Entropy
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff ENNReal NNReal

namespace RicciFlow.Bamler.Structure

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [ConnectedSpace M]

/-- The earlier of two sufficiently selfsimilar poles in one actual unit
P-star ball is almost static if their time separation is at least beta.
Ball membership supplies both transport and the upper time separation;
no independent cross-pole analytic estimate is assumed. -/
theorem IsAlmostSelfsimilar.isAlmostStatic_unit_of_parabolic_poles
    {J : RealTimeInterval} {S : SolutionOn (I := I) (M := M) J}
    {K : KernelFunction M} {a b T U δ ε Y β : ℝ} {p q : M} (o : M × ℝ)
    (h : IsAlmostSelfsimilar S K T δ 1 p) (hsecond : IsAlmostSelfsimilar S K U δ 1 q)
    (hS : IsSolutionOn S) (hK : IsEvolvingHeatKernel S.base.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.base.metric a b)
    (hflow : Ioo a b ⊆ J.regular) (hcarrier : Icc a b ⊆ J.carrier)
    (ha : a ≤ splittingStart T δ 1) (hβ : β ∈ Ioc (0 : ℝ) (1 / 2))
    (hε : ε ∈ Ioo (0 : ℝ) 1) (hsep : β ≤ U - T)
    (hsmall : δ ≤ twoPoleAlmostStaticThreshold (Module.finrank ℝ E) Y 2 β ε)
    (hanchor : -Y ≤ pointedNashEntropy S.base.metric K (T - 1) T p)
    (hmemT : (p, T) ∈ kernelParabolicBall hK o 1)
    (hmemU : (q, U) ∈ kernelParabolicBall hK o 1) :
    IsAlmostStatic S K T ε 1 p := by
  have hdomT := kernelParabolicNeighborhood_time_bounds hK hmemT
  have hdomU := kernelParabolicNeighborhood_time_bounds hK hmemU
  have hTlow : o.2 - 1 ≤ T := by
    simpa only [one_pow, NNReal.coe_one] using hdomT.2.2.1
  have hThigh : T ≤ o.2 + 1 := by
    simpa only [one_pow, NNReal.coe_one] using hdomT.2.2.2.2
  have hUhigh : U ≤ o.2 + 1 := by
    simpa only [one_pow, NNReal.coe_one] using hdomU.2.2.2.2
  have hinv : 2 ≤ β⁻¹ := by
    have hh := inv_anti₀ hβ.1 hβ.2
    norm_num at hh
    exact hh
  have hgap : U - T ≤ β⁻¹ := by linarith only [hTlow, hUhigh, hinv]
  have hw : o.2 - 1 ∈ Icc (T - β⁻¹) T := by
    exact ⟨by linarith only [hThigh, hinv], hTlow⟩
  have hSR : ∀ t ∈ Ioo a b, ∀ (x : M) (v : TangentSpace I x),
      -2 * ricciTensor (S.base.metric t) x v v ≤
        deriv (fun s => (S.base.metric s).inner x v v) t := by
    intro t ht x v
    have hh := metricDerivAt S hS ⟨t, hflow ht⟩ x v v
    change HasDerivAt _ (-2 * metricRicciAt (S.base.metric t) x (vec2 v v)) t at hh
    simpa only [SolutionOn.family_metric,
      DifferentialGeometry.metricRicciAt_apply_eq_ricciTensor] using hh.deriv.ge
  apply h.isAlmostStatic_unit_of_two_poles hsecond hS hK hg hflow hcarrier ha
    hdomT.2.2.2.1 hdomU.2.2.2.1 hβ.1 hε hsep hgap hsmall hanchor hw
  have hwbase : o.2 - 1 ∈ Icc a (o.2 - (1 ^ 2 : ℝ≥0)) := by
    refine ⟨?_, ?_⟩
    · simpa only [one_pow, NNReal.coe_one] using hdomT.1
    · simp only [one_pow, NNReal.coe_one, le_refl]
  have hh := wassersteinOne_lt_two_mul_of_mem_kernelParabolicNeighborhood
    hK hg hSR hmemT hmemU hwbase
  simpa only [NNReal.coe_one, mul_one] using hh.le

end RicciFlow.Bamler.Structure
