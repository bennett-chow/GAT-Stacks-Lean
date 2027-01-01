/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Analysis.Heat.EvolvingHeatPDE

/-!
# Uniqueness of the evolving heat kernel

The evolving heat-kernel contract `RicciFlow.Analysis.Heat.Evolving.IsEvolvingHeatKernel g a b K`
determines `K` on its domain `a ≤ s < t ≤ b`. Main results:

- `IsEvolvingHeatKernel.eqOn_kernelDomain`: if `K` and `K'` both satisfy the contract for the
  same family `g` on `[a, b]`, then `K'(x,t;y,s) = K(x,t;y,s)` whenever `a ≤ s < t ≤ b`.
  The continuous datum `f = K'(x,t;·,s) - K(x,t;·,s)` at time `s` is evolved by `K`; by the
  existence field of `K` this is a solution in the uniqueness class, so by the uniqueness field
  of `K'` it is also the evolution by `K'`. At time `t` this gives `∫ f² dg_s = 0`. Hence `f = 0`,
  since the Riemannian volume charges every nonempty open set.
- `compactEvolvingHeatKernelConclusion_iff`: the uniqueness clause of
  `CompactEvolvingHeatKernelConclusion g a b` is automatic. The conclusion is equivalent to the
  existence of one kernel satisfying the contract.

No kernel existence is asserted here.
-/

open MeasureTheory Set Function
open RicciFlow.Analysis.Heat.SmoothKernel
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology

noncomputable section

namespace RicciFlow.Analysis.Heat.Evolving

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [T2Space M] [CompactSpace M]
  {g : ℝ → SmoothRiemannianMetric I M} {a b : ℝ} {K K' : KernelFunction M}

attribute [local instance] borelOf

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
/-- **Uniqueness of the evolving heat kernel.** Two kernels satisfying the evolving heat-kernel
contract for the same family `g` on `[a, b]` agree on the kernel domain `a ≤ s < t ≤ b`. Values
off that domain are not constrained by the contract and are not compared. -/
theorem IsEvolvingHeatKernel.eqOn_kernelDomain (hK : IsEvolvingHeatKernel g a b K)
    (hK' : IsEvolvingHeatKernel g a b K') :
    EqOn (kernelUncurry K') (kernelUncurry K) (kernelDomain M a b) := by
  intro p hp
  obtain ⟨⟨t, x⟩, ⟨s, y⟩⟩ := p
  have hp' : a ≤ s ∧ s < t ∧ t ≤ b := hp
  obtain ⟨has, hst, htb⟩ := hp'
  have := borelSpace_borelOf M
  have : (sliceVolume g s).IsOpenPosMeasure := riemannianVolumeMeasure_isOpenPosMeasure (g s)
  have hint : ∀ {k : M → ℝ}, Continuous k → Integrable k (sliceVolume g s) := fun hk =>
    hk.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hK'c : Continuous fun z => K' x t z s :=
    (continuous_of_kernelSmoothOn hK'.smooth has hst htb).comp
      (continuous_const.prodMk continuous_id)
  have hKc : Continuous fun z => K x t z s :=
    (continuous_of_kernelSmoothOn hK.smooth has hst htb).comp
      (continuous_const.prodMk continuous_id)
  set f : M → ℝ := fun z => K' x t z s - K x t z s with hfdef
  have hfc : Continuous f := hK'c.sub hKc
  have hs : s ∈ Ico a b := ⟨has, hst.trans_le htb⟩
  have heq := hK'.uniqueContinuousData s hs f hfc (kernelEvolution g K s f)
    (hK.solvesContinuousData s hs f hfc) t ⟨hst.le, htb⟩ x
  simp only [kernelEvolution, hst.ne', ↓reduceIte] at heq
  have hI' : Integrable (fun z => K' x t z s * f z) (sliceVolume g s) := hint (hK'c.mul hfc)
  have hI : Integrable (fun z => K x t z s * f z) (sliceVolume g s) := hint (hKc.mul hfc)
  have hsub : ∫ z, f z * f z ∂sliceVolume g s =
      ∫ z, K' x t z s * f z ∂sliceVolume g s - ∫ z, K x t z s * f z ∂sliceVolume g s := by
    rw [← integral_sub hI' hI]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    simp only [hfdef]
    ring
  have hzero : ∫ z, f z * f z ∂sliceVolume g s = 0 := by
    rw [hsub, heq, sub_self]
  have hnn : (0 : M → ℝ) ≤ fun z => f z * f z := fun z => mul_self_nonneg (f z)
  have hff : Integrable (fun z => f z * f z) (sliceVolume g s) := hint (hfc.mul hfc)
  have hae := (integral_eq_zero_iff_of_nonneg hnn hff).mp hzero
  have hall := (Continuous.ae_eq_iff_eq (sliceVolume g s) (hfc.mul hfc) continuous_zero).mp hae
  have hy : K' x t y s - K x t y s = 0 := mul_self_eq_zero.mp (congrFun hall y)
  change K' x t y s = K x t y s
  exact sub_eq_zero.mp hy

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
/-- **Existence alone gives the full contract conclusion.** The uniqueness clause of
`CompactEvolvingHeatKernelConclusion` follows from `IsEvolvingHeatKernel.eqOn_kernelDomain`. -/
theorem compactEvolvingHeatKernelConclusion_iff :
    CompactEvolvingHeatKernelConclusion g a b ↔
      ∃ K : KernelFunction M, IsEvolvingHeatKernel g a b K :=
  ⟨fun ⟨K, hK, _⟩ => ⟨K, hK⟩, fun ⟨K, hK⟩ => ⟨K, hK, fun _ hK' => hK.eqOn_kernelDomain hK'⟩⟩

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
/-- One kernel satisfying the evolving heat-kernel contract gives
`CompactEvolvingHeatKernelConclusion`. -/
theorem IsEvolvingHeatKernel.compactEvolvingHeatKernelConclusion
    (hK : IsEvolvingHeatKernel g a b K) : CompactEvolvingHeatKernelConclusion g a b :=
  compactEvolvingHeatKernelConclusion_iff.mpr ⟨K, hK⟩

end RicciFlow.Analysis.Heat.Evolving

end
