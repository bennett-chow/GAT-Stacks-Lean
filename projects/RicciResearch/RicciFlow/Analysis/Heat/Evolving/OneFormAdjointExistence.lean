/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.ClassicalOneFormPotentialEvolution
import RicciFlow.Analysis.Heat.Evolving.OneFormAdjointPairing
import RicciFlow.Geometry.Hodge.AdjointPotential
import RicciFlow.Geometry.Manifold.ZeroDimensionalCovectors

/-! Construction of the true backward adjoint of one-form Hodge heat.
Time reversal uses an arbitrary smooth metric path with the actual
potential Ric# - R Id, so no forward Ricci-flow equation is imposed
on the reversed metric. -/

noncomputable section
open Set Bundle DifferentialGeometry DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Geometry.Hodge RicciFlow.Geometry.Manifold
open scoped Manifold ContDiff

namespace RicciFlow.Analysis.Heat.Evolving

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M]

private theorem zero_dimensional_adjoint_existence
    (h : Module.finrank ℝ E = 0) (g : ℝ → SmoothRiemannianMetric I M)
    (s t : ℝ) (η : Tensor0SField (I := I) (M := M) ∞ 1) :
    ∃ beta : ℝ → Tensor0SField (I := I) (M := M) ∞ 1,
      beta t = η ∧ IsOneFormAdjointHeatSolution g s t beta := by
  refine ⟨fun _ => 0, (covectorField_eq_zero_of_finrank_eq_zero h η).symm, ?_, ?_⟩
  · exact ((0 : Tensor0SField (I := I) (M := M) ∞ 1).contMDiff.comp
      contMDiff_snd).contMDiffOn
  · intro r _ x v
    have hz := covector_eq_zero_of_finrank_eq_zero h
      (-roughLap0SField (g r) 0 x -
        covariantEndomorphismAction0S 0 (ricciSharp (g r) x) + metricScalarAt (g r) x • 0)
    simp only [ContMDiffSection.coe_zero, Pi.zero_apply]
    rw [hz]
    simpa only [ContMDiffSection.coe_zero, Pi.zero_apply, Tensor0SSpace.zero_apply] using!
      hasDerivAt_const r (0 : ℝ)

/-- Reversing the actual connection heat equation with potential Ric# - R Id
gives the backward adjoint equation with its correct metric and volume terms. -/
theorem IsOneFormPotentialHeatSolution.reverse_adjoint
    {g : ℝ → SmoothRiemannianMetric I M} {s t : ℝ}
    {alpha : ℝ → Tensor0SField (I := I) (M := M) ∞ 1}
    (ha : IsOneFormPotentialHeatSolution (fun r => g (t - r))
      (fun r => adjointOneFormPotential (g (t - r))) 0 (t - s) alpha) :
    IsOneFormAdjointHeatSolution g s t (fun r => alpha (t - r)) := by
  constructor
  · exact ha.smooth.comp
      ((contMDiffOn_const.sub contMDiffOn_fst).prodMk contMDiffOn_snd)
      (fun z hz => ⟨⟨by linarith [hz.1.1, hz.1.2], by linarith [hz.1.1]⟩, hz.2⟩)
  · intro r hr x v
    have hd := (ha.equation (t - r)
      ⟨by linarith [hr.2], by linarith [hr.1]⟩ x v).comp r
      ((hasDerivAt_id r).const_sub t)
    convert hd using 1
    · rfl
    · simp only [sub_sub_cancel, adjointOneFormPotential_apply,
        Tensor0SSpace.add_apply, Tensor0SSpace.sub_apply, Tensor0SSpace.neg_apply,
        Tensor0SSpace.smul_apply, mul_neg_one]
      ring


variable [CompactSpace M] [BoundarylessManifold I M] [SigmaCompactSpace M]

/-- Every smooth terminal one-form has a jointly smooth solution of the
true backward adjoint Hodge equation on the entire compact Ricci-flow slab.
The result includes dimension zero and assumes no adjoint evolution or kernel. -/
theorem exists_oneForm_adjoint_heat_solution
    (g : ℝ → SmoothRiemannianMetric I M) {s t : ℝ} (hst : s < t)
    (hg : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun z : M × ℝ => (⟨z.1, (g z.2).inner z.1⟩ :
        TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
          (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)))
      (univ ×ˢ Icc s t))
    (hflow : ∀ r ∈ Icc s t, ∀ x (v w : TangentSpace I x),
      HasDerivWithinAt (fun a => (g a).inner x v w)
        (-2 * ricciTensor (g r) x v w) (Icc s t) r)
    (η : Tensor0SField (I := I) (M := M) ∞ 1) :
    ∃ beta : ℝ → Tensor0SField (I := I) (M := M) ∞ 1,
      beta t = η ∧ IsOneFormAdjointHeatSolution g s t beta := by
  by_cases hz : Module.finrank ℝ E = 0
  · exact zero_dimensional_adjoint_existence hz g s t η
  let : NeZero (Module.finrank ℝ E) := ⟨hz⟩
  let g' := fun r => g (t - r)
  let V' := fun r => adjointOneFormPotential (g' r)
  have hmap : MapsTo (fun r => t - r) (Icc 0 (t - s)) (Icc s t) := by
    intro r hr
    exact ⟨by linarith [hr.2], by linarith [hr.1]⟩
  have hg' : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun z : M × ℝ => (⟨z.1, (g' z.2).inner z.1⟩ :
        TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
          (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)))
      (univ ×ˢ Icc 0 (t - s)) :=
    hg.comp (contMDiffOn_fst.prodMk (contMDiffOn_const.sub contMDiffOn_snd))
      (fun _ hz => ⟨hz.1, hmap hz.2⟩)
  have hV' : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, TensorRSModel 1 1 ℝ E)) ∞
      (fun z : M × ℝ => (⟨z.1, V' z.2 z.1⟩ : TotalSpace (TensorRSModel 1 1 ℝ E)
        (fun x => TensorRSSpace 1 1 I x))) (univ ×ˢ Icc 0 (t - s)) :=
    adjointOneFormPotential_timeReverse_contMDiffOn g hst hg hflow
  obtain ⟨alpha, ha0, ha⟩ := exists_oneForm_potential_heat_solution_from_zero g' V'
    (sub_pos.mpr hst) hg' hV' η
  exact ⟨fun r => alpha (t - r), by simpa only [sub_self] using ha0, ha.reverse_adjoint⟩

end RicciFlow.Analysis.Heat.Evolving
