/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.TangentSpinorH1LowerEstimate
public import Mathlib.Topology.UniformSpace.UniformEmbedding

/-! # Original H1 Cauchy convergence from both actual graph images -/
public section
noncomputable section
open Bundle Filter
open scoped Manifold ContDiff Topology NNReal
namespace Smoothability.TangentSpinLift
variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ F H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  [BoundarylessManifold I M] (s : TangentSpinLift I M)

/-- The accepted ORIGINAL lower estimate forces original H1 convergence from
Cauchy convergence of BOTH original J and D images. No weak gradient, completed
preimage, or closed graph premise is supplied. -/
theorem cauchySeq_spinorH1_of_images (u : ℕ → s.SpinorH1)
    (hd : CauchySeq (fun n => s.spinorH1Dirac (u n)))
    (hj : CauchySeq (fun n => s.spinorH1ToL2 (u n))) : CauchySeq u := by
  obtain ⟨C, hC⟩ := s.exists_norm_spinorH1_le_dirac_add_L2
  let p := s.spinorH1Dirac.prod s.spinorH1ToL2
  have hp : AntilipschitzWith (2 * C) p := p.antilipschitz_of_bound (by
    intro v
    have hdle : ‖s.spinorH1Dirac v‖ ≤ ‖p v‖ := le_max_left _ _
    have hjle : ‖s.spinorH1ToL2 v‖ ≤ ‖p v‖ := le_max_right _ _
    have hb := hC v
    change ‖v‖ ≤ (2 * (C : ℝ)) * ‖p v‖
    nlinarith [mul_le_mul_of_nonneg_left hdle C.coe_nonneg,
      mul_le_mul_of_nonneg_left hjle C.coe_nonneg])
  have hpair : Cauchy (Filter.map p (Filter.map u atTop)) := by
    rw [cauchy_prod_iff]
    constructor
    · simpa only [CauchySeq, Filter.map_map, Function.comp_def, p,
        ContinuousLinearMap.prod_apply] using hd
    · simpa only [CauchySeq, Filter.map_map, Function.comp_def, p,
        ContinuousLinearMap.prod_apply] using hj
  exact (hp.isUniformInducing p.uniformContinuous).cauchy_map_iff.mp hpair

end Smoothability.TangentSpinLift
