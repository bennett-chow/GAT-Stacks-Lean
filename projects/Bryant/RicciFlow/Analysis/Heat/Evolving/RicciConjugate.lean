/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.KernelRegularity
import DifferentialGeometry.Geometry.Flow.RicciFlow.Entropy.W.Variation.Flow
import DifferentialGeometry.Geometry.Flow.RicciFlow.Equations.VolumeDensity

/-! # The same supplied kernel as a reverse Ricci conjugate solution

The actual adjoint equation and Ricci volume variation produce IsHeatPotOn.
Existence remains an explicit external input; no entropy law is assumed.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Bundle Set Filter MeasureTheory Manifold
open scoped Topology Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Analysis.Parabolic DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.PDE.RicciFlow.Entropy
namespace RicciFlow.Analysis.Heat.Evolving
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [I.Boundaryless]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
/-- A row of the supplied kernel is an actual reverse conjugate solution.
Carrier times may include the earliest slab endpoint; PDE times are interior. -/
theorem IsEvolvingHeatKernel.isHeatPotOn_reverse
    {D Dr : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn S) {a b T : ℝ} {K : KernelFunction M}
    (hK : IsEvolvingHeatKernel S.family.metric a b K) (hTb : T ≤ b) (x : M)
    (hcarrier : Dr.carrier ⊆ Ioc 0 (T - a))
    (hregular : Dr.regular ⊆ Ioo 0 (T - a))
    (hflow : ∀ r ∈ Dr.regular, T - r ∈ D.regular) :
    IsHeatPotOn Dr (reverseFamily (flowG S) T)
      (fun r y => -S.scalar (T - r) y) (fun r y => K x T y (T - r)) := by
  have hj : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞
      (fun p : ℝ × M => K x T p.2 (T - p.1)) (Dr.carrier ×ˢ univ) := by
    apply (hK.smooth.contMDiff_earlier hTb x).comp
      ((contMDiffOn_const.sub contMDiffOn_fst).prodMk contMDiffOn_snd)
    intro p hp
    have ht := hcarrier hp.1
    exact ⟨⟨by linarith [ht.2], by linarith [ht.1]⟩, mem_univ _⟩
  refine ⟨hj.mono (prod_mono Dr.regular_subset Subset.rfl), hj.continuousOn, ?_, ?_⟩
  · intro r hr
    have ht := hcarrier hr
    exact (hK.smooth.contMDiff_spatial (by linarith [ht.2])
      (by linarith [ht.1]) hTb).comp (contMDiff_const.prodMk contMDiff_id)
  · intro r hr y
    have ht := hregular hr
    have hpde (z : M) (v w : TangentSpace I z) :
        HasDerivAt (fun s => (S.family.metric s).inner z v w)
          (-2 * ricciTensor (I := I) (S.family.metric (T - r)) z v w) (T - r) := by
      have h := metricDerivAt S hS ⟨T - r, hflow r hr⟩ z v w
      change HasDerivAt _
        (-2 * metricRicciAt (I := I) (S.family.metric (T - r)) z (vec2 v w)) (T - r) at h
      simpa only [DifferentialGeometry.metricRicciAt_apply_eq_ricciTensor] using h
    have htrace := traceTimeDerivMetric_eq_neg_two_scalar_of_ricciFlow
      S.family.metric hpde y
    have hk := hK.adjoint_hasDerivAt
      (show T - r ∈ Ioo a T from ⟨by linarith [ht.2], by linarith [ht.1]⟩) hTb x y
    have hd := hk.comp r ((hasDerivAt_id r).const_sub T)
    refine hd.congr_deriv ?_
    rw [htrace]
    simp only [laplacianAt, reverseFamily, flowG, SolutionOn.scalar,
      SolutionFamily.scalar, SolutionOn.family, metricScalarAt, SolutionFamily.connection,
      LeviCivita]
    ring
end RicciFlow.Analysis.Heat.Evolving
