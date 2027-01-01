/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.HodgeEvolutionSpacetimeEvaluation
import RicciFlow.Analysis.Heat.Evolving.HodgeL2Row
import RicciFlow.Analysis.Heat.Evolving.OneFormSlice

/-! The actual L² directional evaluation functional with varying terminal
time and spatial point, on one original Ricci-flow slab. -/

noncomputable section
open Set Filter MeasureTheory Bundle DifferentialGeometry DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Integral.L2
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.MaximalRegularity
open RicciFlow.Geometry.Operator RicciFlow.Analysis.Sobolev
open RicciFlow.Analysis.Parabolic RicciFlow.Analysis.Heat.Evolving
open scoped Manifold ContDiff Topology

namespace RicciFlow.Analysis.Heat.Evolving

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

variable (g : ℝ → SmoothRiemannianMetric I M) {s b : ℝ} (hsb : s < b)
  (hg : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
    (fun z : M × ℝ => (⟨z.1, (g z.2).inner z.1⟩ :
      TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)))
    (univ ×ˢ Icc s b))
  (hflow : ∀ r ∈ Icc s b, ∀ x (v w : TangentSpace I x),
    HasDerivWithinAt (fun a => (g a).inner x v w)
      (-2 * ricciTensor (g r) x v w) (Icc s b) r)

/-- The existing L² heat evaluation on each original initial-to-current
subslab. Outside positive times of the slab this raw family is set to zero. -/
def oneFormHeatEvolutionEvaluationL2
    (X : ContMDiffSection I E ∞ (TangentSpace I : M → Type _)) (z : ℝ × M) :
    TensorL2 0 1 (g s) →L[ℝ] ℝ :=
  if hz : z.1 ∈ Ioc s b then
    oneFormHeatEvaluationL2 g hz.1
      (hg.mono (prod_mono Subset.rfl (Icc_subset_Icc le_rfl hz.2)))
      (fun r hr x v w => (hflow r ⟨hr.1, hr.2.trans hz.2⟩ x v w).mono
        (Icc_subset_Icc le_rfl hz.2)) z.2 (X z.2)
  else 0

/-- On every smooth initial datum, the functional is the point value of
the original long-slab evolution, not an unrelated selected solution. -/
theorem oneFormHeatEvolutionEvaluationL2_toL2
    (X : ContMDiffSection I E ∞ (TangentSpace I : M → Type _))
    (S : SmoothCcTensor (g s) 0 1) {r : ℝ} (hr : r ∈ Ioc s b) (x : M) :
    oneFormHeatEvolutionEvaluationL2 g hg hflow X (r, x) (SmoothCcTensor.toL2 S) =
      oneFormHeatEvolution g hsb hg hflow (compactTensorToCovariant (g s) S) r x
        (fun _ => X x) := by
  rw [oneFormHeatEvolutionEvaluationL2, dite_eq_left hr, oneFormHeatEvaluationL2_toL2]
  have hsub : Icc s r ⊆ Icc s b := Icc_subset_Icc le_rfl hr.2
  have he := oneFormHeatEvolution_unique g hr.1 (hg.mono (prod_mono Subset.rfl hsub))
    (fun a ha x v w => (hflow a (hsub ha) x v w).mono hsub)
    (compactTensorToCovariant (g s) S)
    ((oneFormHeatEvolution_isSolution g hsb hg hflow _).restrict le_rfl hr.2)
    (oneFormHeatEvolution_initial g hsb hg hflow _)
  exact congrArg (fun η : Tensor0SField (I := I) (M := M) ∞ 1 => η x (fun _ => X x))
    (he ⟨hr.1.le, le_rfl⟩).symm

end RicciFlow.Analysis.Heat.Evolving
