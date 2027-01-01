/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.KernelWeightedCovectorL2
import RicciFlow.Analysis.InnerProductSpace.DenseDualEnergy

/-! The sharp directional coefficient for the actual Hodge propagator,
with the supremum taken over actual smooth initial one-forms. Attainment
by a smooth maximizing form requires the separate row-regularity result. -/

noncomputable section
open Set Bundle MeasureTheory DifferentialGeometry DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Integral.L2
open RicciFlow.Analysis RicciFlow.Analysis.Heat.Evolving RicciFlow.Geometry.Operator
open scoped Manifold ContDiff InnerProductSpace

namespace RicciFlow.HeatTensors

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [CompactSpace M]
  [BoundarylessManifold I M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

variable (g : ℝ → SmoothRiemannianMetric I M) {s t : ℝ} (hst : s < t)
  (hg : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
    (fun z : M × ℝ => (⟨z.1, (g z.2).inner z.1⟩ :
      TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)))
    (univ ×ˢ Icc s t))
  (hflow : ∀ r ∈ Icc s t, ∀ x (v w : TangentSpace I x),
    HasDerivWithinAt (fun a => (g a).inner x v w)
      (-2 * ricciTensor (g r) x v w) (Icc s t) r)
  {K : KernelFunction M} (hK : IsEvolvingHeatKernel g s t K)

/-- The actual Hodge energy is the least upper bound of squared terminal
evaluations on smooth one-forms of heat-weighted energy at most one. -/
theorem hodgeHeatEnergyForm_isLUB_smooth_unit_energy (x : M) (v : TangentSpace I x) :
    IsLUB {r : ℝ | ∃ η : Tensor0SField (I := I) (M := M) ∞ 1,
      (∫ y, normSq0S (g s) y 1 (η y) ∂conjugateKernelMeasure g K t x s) ≤ 1 ∧
        r = (oneFormHeatMap g hst hg hflow η x (fun _ => v)) ^ 2}
      (hodgeHeatEnergyForm g hst hg hflow hK x v v) := by
  have hp (η : Tensor0SField (I := I) (M := M) ∞ 1) :
      ⟪oneFormHeatNormalizedL2Row g hst hg hflow hK x v,
        kernelWeightedCovectorToL2 hK le_rfl hst le_rfl x η⟫_ℝ =
        oneFormHeatMap g hst hg hflow η x (fun _ => v) := by
    rw [kernelWeightedCovectorToL2_apply, oneFormHeatNormalizedL2Row_weighted_pairing,
      compactTensorToCovariant_compactCovariantTensor]
  have h := isLUB_sq_inner_dense_unit_energy
    (kernelWeightedCovectorToL2 hK le_rfl hst le_rfl x)
    (kernelWeightedCovectorToL2_denseRange hK le_rfl hst le_rfl x)
    (oneFormHeatNormalizedL2Row g hst hg hflow hK x v)
  simp_rw [kernelWeightedCovectorToL2_norm_sq, hp] at h
  simpa only [hodgeHeatEnergyForm_apply, real_inner_self_eq_norm_sq] using h

/-- The sharp coefficient uses a supremum over actual smooth data, with
no replacement of that class by arbitrary elements of a completion. -/
theorem hodgeHeatEnergyForm_sSup_smooth_unit_energy (x : M) (v : TangentSpace I x) :
    sSup {r : ℝ | ∃ η : Tensor0SField (I := I) (M := M) ∞ 1,
      (∫ y, normSq0S (g s) y 1 (η y) ∂conjugateKernelMeasure g K t x s) ≤ 1 ∧
        r = (oneFormHeatMap g hst hg hflow η x (fun _ => v)) ^ 2} =
      hodgeHeatEnergyForm g hst hg hflow hK x v v := by
  apply (hodgeHeatEnergyForm_isLUB_smooth_unit_energy g hst hg hflow hK x v).csSup_eq
  refine ⟨0, 0, ?_, ?_⟩
  · rw [← kernelWeightedCovectorToL2_norm_sq hK le_rfl hst le_rfl x, map_zero, norm_zero]
    norm_num
  · simp

end RicciFlow.HeatTensors
