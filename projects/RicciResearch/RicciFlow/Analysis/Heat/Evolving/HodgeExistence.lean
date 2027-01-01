/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.ClassicalHodgeEvolution
import RicciFlow.Analysis.Heat.Evolving.OneFormTimeShift
import RicciFlow.Geometry.Manifold.ZeroDimensionalCovectors

/-! Existence of the actual classical one-form heat solution on an
arbitrary compact Ricci-flow time interval, including dimension zero. -/

noncomputable section
open Set Filter MeasureTheory Bundle DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Geometry.Manifold DifferentialGeometry.Tensor0SBundle
open scoped Manifold ContDiff

namespace RicciFlow.Analysis.Heat.Evolving

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M]

private theorem zero_dimensional_existence
    (h : Module.finrank ℝ E = 0) (g : ℝ → SmoothRiemannianMetric I M)
    (s t : ℝ) (η : Tensor0SField (I := I) (M := M) ∞ 1) :
    ∃ alpha : ℝ → Tensor0SField (I := I) (M := M) ∞ 1,
      alpha s = η ∧ IsOneFormHeatSolution g s t alpha := by
  refine ⟨fun _ => 0, (covectorField_eq_zero_of_finrank_eq_zero h η).symm, ?_, ?_⟩
  · exact ((0 : Tensor0SField (I := I) (M := M) ∞ 1).contMDiff.comp
      contMDiff_snd).contMDiffOn
  · intro r _ x v
    have hz := covector_eq_zero_of_finrank_eq_zero h
      (roughLap0SField (g r) 0 x - covariantEndomorphismAction0S 0 (ricciSharp (g r) x))
    simp only [ContMDiffSection.coe_zero, Pi.zero_apply]
    rw [hz]
    simpa only [ContMDiffSection.coe_zero, Pi.zero_apply, Tensor0SSpace.zero_apply] using!
      hasDerivAt_const r (0 : ℝ)

variable [CompactSpace M] [BoundarylessManifold I M] [SigmaCompactSpace M]

/-- For every smooth one-form datum on a compact smooth Ricci flow there
exists an actual classical Hodge heat solution on the given closed time
interval. This construction includes dimension zero, assumes no propagator
or bundle kernel, and imposes no sign condition on Ricci curvature. -/
theorem exists_oneForm_heat_solution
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
    ∃ alpha : ℝ → Tensor0SField (I := I) (M := M) ∞ 1,
      alpha s = η ∧ IsOneFormHeatSolution g s t alpha := by
  by_cases hz : Module.finrank ℝ E = 0
  · exact zero_dimensional_existence hz g s t η
  let : NeZero (Module.finrank ℝ E) := ⟨hz⟩
  let g' := fun r => g (s + r)
  have hmap : MapsTo (fun r => s + r) (Icc 0 (t - s)) (Icc s t) := by
    intro r hr
    exact ⟨by linarith [hr.1], by linarith [hr.2]⟩
  have hg' : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun z : M × ℝ => (⟨z.1, (g' z.2).inner z.1⟩ :
        TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
          (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)))
      (univ ×ˢ Icc 0 (t - s)) := by
    exact hg.comp (contMDiffOn_fst.prodMk (contMDiffOn_const.add contMDiffOn_snd))
      (fun _ hz => ⟨hz.1, hmap hz.2⟩)
  have hf' : ∀ r ∈ Icc 0 (t - s), ∀ x (v w : TangentSpace I x),
      HasDerivWithinAt (fun a => (g' a).inner x v w)
        (-2 * ricciTensor (g' r) x v w) (Icc 0 (t - s)) r := by
    intro r hr x v w
    have hd := (hflow (s + r) (hmap hr) x v w).comp r
      ((hasDerivWithinAt_id r (Icc 0 (t - s))).const_add s) hmap
    simpa only [g', Function.comp_def, id_eq, mul_one] using! hd
  obtain ⟨alpha, ha0, ha⟩ := exists_oneForm_heat_solution_from_zero g'
    (sub_pos.mpr hst) hg' hf' η
  refine ⟨fun r => alpha (r - s), ?_, ?_⟩
  · simpa only [sub_self] using ha0
  · simpa only [g', zero_add, sub_add_cancel, add_sub_cancel] using ha.translate s

end RicciFlow.Analysis.Heat.Evolving
