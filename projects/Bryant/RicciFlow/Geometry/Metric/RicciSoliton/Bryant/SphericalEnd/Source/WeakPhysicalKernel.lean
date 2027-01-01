/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.ClosedHeat
import RicciFlow.Analysis.Heat.Evolving.KernelMeasure

/-! # Identification of the heat measures of the closed blow-up source

The positive evolving fundamental solution has uniqueness for classical
solutions with continuous initial data. Testing the geometric presentation
of the finite-time source against nonnegative smooth functions therefore
identifies its transition probability in physical coordinates with the
canonical density times the earlier Riemannian volume. -/

open Set Filter MeasureTheory Bamler DifferentialGeometry TopologicalSpace
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open RicciFlow.Analysis.Heat.Evolving
open scoped Topology ContDiff Manifold ENNReal

noncomputable section
namespace BryantBlueprint
universe u
attribute [local instance] ClosedFlowSource.topology ClosedFlowSource.charts
  ClosedFlowSource.manifold ClosedFlowSource.hausdorff ClosedFlowSource.compact
local notation "I₄" => 𝓘(ℝ, Euc 4)
private local instance (S : ClosedFlowSource) : MeasurableSpace S.Space := borel S.Space
private local instance (S : ClosedFlowSource) : BorelSpace S.Space := ⟨rfl⟩

/-- Every row of a physical closed-source slab is the canonical positive
kernel row at the same physical times and pole. -/
theorem ClosedFlowSource.transitionProbabilityIn_eq_conjugateKernelProbability
    (S : ClosedFlowSource.{u}) (a b : Ico 0 S.endTime)
    {K : KernelFunction S.Space} (hK : IsEvolvingHeatKernel S.solution.family.metric a b K)
    (s t : Ico 0 S.endTime) (has : a ≤ s) (hst : s < t) (htb : t ≤ b) (x : S.Space) :
    transitionProbabilityIn S.coords s t hst.le x =
    conjugateKernelProbability S.solution.family.metric K hK has hst.le htb x := by
  let : MetrizableSpace S.Space := (S.coords t).isEmbedding.metrizableSpace
  let μ := transitionProbabilityIn S.coords s t hst.le x
  let ν := conjugateKernelProbability S.solution.family.metric K hK has hst.le htb x
  have hslt : s < b := hst.trans_le htb
  have hlim : Tendsto (fun _ : ℕ => μ) atTop (𝓝 ν) := by
    apply SphericalEnd.tendsto_probabilityMeasure_of_contMDiff_tests I₄
    intro φ hφ _ hpos
    have hw := S.presentation.solves s b hslt
      (fun _ hr => ⟨s.property.1.trans hr.1, hr.2.trans_lt b.property.2⟩)
      φ hφ (HasCompactSupport.of_compactSpace _) hpos
    have hw' : IsHeatSolution S.solution.family.metric s b φ (kernelEvolutionIn S.coords s φ) := by
      refine ⟨hw.1, fun v hv => (hw.2.2 v ⟨hv.1,hv.2.le⟩).1.of_le (by simp), ?_, hw.2.1⟩
      intro v hv y
      exact ((hw.2.2 v ⟨hv.1,hv.2.le⟩).2 y).hasDerivAt (Icc_mem_nhds hv.1 hv.2)
    have heq := hK.uniqueContinuousData s ⟨has,hslt⟩ φ hφ.continuous _ hw' t ⟨hst.le,htb⟩ x
    have htest : ∫ y, φ y ∂(μ : Measure S.Space) = ∫ y, φ y ∂(ν : Measure S.Space) := by
      rw [show (μ : Measure S.Space) = (transitionProbabilityIn S.coords s t hst.le x).toMeasure
        from rfl, integral_transitionProbabilityIn _ _ _ _ _ hφ.continuous, heq]
      exact hK.kernelEvolution_eq_integral has hst.le htb x φ
    rw [← htest]
    exact tendsto_const_nhds
  exact tendsto_nhds_unique tendsto_const_nhds hlim

end BryantBlueprint
