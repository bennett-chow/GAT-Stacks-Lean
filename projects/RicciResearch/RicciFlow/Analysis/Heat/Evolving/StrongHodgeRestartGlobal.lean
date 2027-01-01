/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.GlobalStrongHodgeSolution

/-! Strong Hodge evolution on every closed subinterval of the original
Ricci flow, written in the local time coordinate at its left endpoint. -/

noncomputable section
open Set Bundle DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation
open scoped Manifold ContDiff

namespace RicciFlow.Analysis.Heat

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

/-- Restart at any time and continue to any later time in the original
slab, with arbitrary natural Sobolev data and arbitrary reference metric. -/
theorem exists_unique_strong_hodge_solution_on_subinterval
    (g : ℝ → SmoothRiemannianMetric I M) {b c d : ℝ}
    (hg : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun z : M × ℝ => (⟨z.1, (g z.2).inner z.1⟩ :
        TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
          (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)))
      (univ ×ˢ Icc 0 b))
    (hflow : ∀ r ∈ Icc 0 b, ∀ x (v w : TangentSpace I x),
      HasDerivWithinAt (fun a => (g a).inner x v w)
        (-2 * ricciTensor (g r) x v w) (Icc 0 b) r)
    (hc : 0 ≤ c) (hcd : c < d) (hdb : d ≤ b) (n : ℕ)
    (q : SmoothRiemannianMetric I M) (u0 : TensorHs q 0 1 ((n + 1 : ℕ) : ℝ)) :
    ∃! p, IsStrongHodgeSolution q (fun r => g (c + r)) n (d - c) u0 p := by
  have hmap : MapsTo (fun r => c + r) (Icc 0 (d - c)) (Icc 0 b) := by
    intro r hr
    constructor <;> linarith [hr.1, hr.2]
  apply exists_unique_strong_hodge_solution (fun r => g (c + r)) (sub_pos.mpr hcd) ?_ ?_ n q u0
  · exact hg.comp (contMDiffOn_fst.prodMk (contMDiffOn_const.add contMDiffOn_snd))
      (fun _ hz => ⟨hz.1, hmap hz.2⟩)
  · intro r hr x v w
    have hd := (hflow (c + r) (hmap hr) x v w).comp r
      ((hasDerivWithinAt_id r (Icc 0 (d - c))).const_add c) hmap
    simpa only [Function.comp_def, id_eq, mul_one] using! hd

end RicciFlow.Analysis.Heat
