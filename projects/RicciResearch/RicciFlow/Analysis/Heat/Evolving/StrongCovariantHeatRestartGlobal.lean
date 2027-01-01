/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.GlobalStrongCovariantHeatSolution

/-! Restarting geometric connection heat with potential on any closed subinterval. -/

noncomputable section
open Set Bundle DifferentialGeometry DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation
open scoped Manifold ContDiff

namespace RicciFlow.Analysis.Heat

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

/-- The same geometric equation can be restarted at any time with arbitrary
natural Sobolev data. Both metric and potential follow the translated time. -/
theorem exists_unique_strong_covariant_heat_solution_on_subinterval
    (g : ℝ → SmoothRiemannianMetric I M) (rank : ℕ)
    (V : ℝ → TensorRSField (I := I) (M := M) ∞ rank rank) {b c d : ℝ}
    (hg : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun z : M × ℝ => (⟨z.1, (g z.2).inner z.1⟩ :
        TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
          (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)))
      (univ ×ˢ Icc 0 b))
    (hV : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, TensorRSModel rank rank ℝ E)) ∞
      (fun z : M × ℝ => (⟨z.1, V z.2 z.1⟩ : TotalSpace (TensorRSModel rank rank ℝ E)
        (fun x => TensorRSSpace rank rank I x))) (univ ×ˢ Icc 0 b))
    (hc : 0 ≤ c) (hcd : c < d) (hdb : d ≤ b) (n : ℕ)
    (q : SmoothRiemannianMetric I M) (u0 : TensorHs q 0 rank ((n + 1 : ℕ) : ℝ)) :
    ∃! p, IsStrongCovariantHeatSolution q (fun r => g (c + r)) rank
      (fun r => V (c + r)) n (d - c) u0 p := by
  have hmap : MapsTo (fun r => c + r) (Icc 0 (d - c)) (Icc 0 b) := by
    intro r hr
    constructor <;> linarith [hr.1, hr.2]
  apply exists_unique_strong_covariant_heat_solution (fun r => g (c + r)) rank
    (fun r => V (c + r)) (sub_pos.mpr hcd) ?_ ?_ n q u0
  · exact hg.comp (contMDiffOn_fst.prodMk (contMDiffOn_const.add contMDiffOn_snd))
      (fun _ hz => ⟨hz.1, hmap hz.2⟩)
  · exact hV.comp (contMDiffOn_fst.prodMk (contMDiffOn_const.add contMDiffOn_snd))
      (fun _ hz => ⟨hz.1, hmap hz.2⟩)

end RicciFlow.Analysis.Heat
