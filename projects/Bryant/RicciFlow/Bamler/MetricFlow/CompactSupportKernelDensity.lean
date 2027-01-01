/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.SupportAmbientRegularChart
import RicciFlow.Bamler.MetricFlow.ConvergenceChartDensity

/-! # The nonterminal density of a compact smooth Ricci flow with a terminal pole -/
noncomputable section
open Set Filter MeasureTheory Topology DifferentialGeometry
open DifferentialGeometry.Integral.Measure RicciFlow.Analysis.Heat.Evolving
open RicciFlow.Analysis.Heat.SmoothKernel
open Bamler.MetricFlow Bamler.MetricFlowPair Bamler.MetricFlow.SmoothConvergence
open scoped Topology ENNReal Manifold ContDiff
namespace Bamler.SmoothFlow
universe u
attribute [local instance] borelOf borelSpace_borelOf
variable {n : ℕ} [NeZero n] {M : Type u} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
  [T2Space M] [CompactSpace M] [ConnectedSpace M]
  {g : ℝ → SmoothRiemannianMetric (𝓡 n) M} {K : KernelFunction M} {J : Set ℝ}
private local instance : NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) :=
  ⟨by rw [finrank_euclideanSpace_fin]; exact NeZero.ne n⟩
variable (hJ : OrdConnected J) (hl : ∀ t ∈ J, ∃ s ∈ J, s < t)
  (hg : RicciFlow.Geometry.Flow.IsRicciFlowOn g J) (hk : IsEvolvingHeatKernelOn g J K)
  {T : ℝ} (hT : IsGreatest J T) (p : M)
local notation "F" => metricFlowOfRicciFlowOn hJ hg hk
local notation "μ₀" => MetricFlow.conjugateHeatKernelOfGreatest
  (metricFlowOfRicciFlowOn hJ hg hk) hT p
local notation "Q" => ofConjugateHeatFlowSupport (μ₀)
local notation "φ₀" => ricciFlowHeatKernelSupportRegularChart hJ hl hg hk hT p

/-- The volume density of the conjugate measure in the actual physical coordinate. -/
theorem comap_support_identityChart_probability {t : ℝ} (ht : t ∈ J) (hlt : t < T) :
    (((Q).conjugate.probability ⟨t, ht⟩).toMeasure.comap ((φ₀).slice ⟨t,ht,hlt⟩)) =
      (sliceVolume g t).withDensity (fun y => ENNReal.ofReal (K p T y t)) := by
  let ρ := ((Q).conjugate.probability ⟨t, ht⟩).toMeasure
  let e : M ≃ᵐ (Q).flow.Slice ⟨t, ht⟩ :=
    { toFun := (φ₀).slice ⟨t,ht,hlt⟩
      invFun := Subtype.val
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      measurable_toFun := by
        apply ((μ₀).restrictSupport_measurableEmbedding ⟨t, ht⟩).measurable_comp_iff.mp
        exact measurable_id
      measurable_invFun := ((μ₀).restrictSupport_measurableEmbedding ⟨t, ht⟩).measurable }
  refine (e.map_symm (μ := ρ)).symm.trans ?_
  refine (ofConjugateHeatFlowSupport_map_probability (μ₀) ⟨t, ht⟩).trans ?_
  refine ((F).conjugateHeatKernelOfGreatest_probability hT p ⟨t, ht⟩).trans ?_
  exact (metricFlowOfRicciFlowOn_kernel hJ hg hk (s := ⟨t, ht⟩) (t := ⟨T,hT.1⟩) hlt.le p).trans
    (conjugateKernelMeasure_of_lt _ _ hlt p)

include hl in
/-- Outside the greatest time, the intrinsic nonterminal density at every support point
coincides pointwise with the smooth normalized conjugate heat kernel. -/
theorem nonterminalDensity_compact_heatSupport {t : ℝ} (ht : t ∈ J) (hlt : t < T)
    (x : (Q).flow.Slice ⟨t, ht⟩) :
    nonterminalDensity hJ (Q).conjugate ⟨⟨t, ht⟩,x⟩ = K p T x.val t := by
  let ψ := φ₀
  have ho : t ∈ ψ.openTimes :=
    ⟨⟨ht,hlt⟩,inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds
      (isOpen_Iio.mem_nhds hlt))⟩
  have hm : ¬ IsGreatest J t := fun h => hlt.not_ge (h.2 hT.1)
  have hK := hk t T hlt (hJ.out ht hT.1)
  have hc := (hK.smooth.contMDiff_spatial le_rfl hlt le_rfl).continuous
  exact RegularChart.density_eq_of_slice_eq_of_sigmaCompact ψ ψ ho.1 ho.1 _
    (continuous_nonterminalDensity hJ (Q).conjugate ψ ho hm)
    (hc.comp (continuous_const.prodMk continuous_id))
    (fun _ => nonterminalDensity_nonneg hJ (Q).conjugate _)
    (fun y => (hK.positive t T le_rfl hlt le_rfl p y).le)
    (comap_eq_withDensity_nonterminalDensity hJ (Q).conjugate ψ ho hm)
    (comap_support_identityChart_probability hJ hl hg hk hT p ht hlt) (p := x.val) (q := x.val) rfl

end Bamler.SmoothFlow
