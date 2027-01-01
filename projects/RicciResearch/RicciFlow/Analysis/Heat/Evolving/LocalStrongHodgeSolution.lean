/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.LocalStrongHodgeRestart

/-! Local geometric existence and uniqueness in the reference-independent
strong-solution API, with the same actual Hodge PDE and initial datum. -/

noncomputable section
open Set Filter MeasureTheory Bundle DifferentialGeometry
open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.MaximalRegularity
open DifferentialGeometry.Geometry.Curvature
open RicciFlow.Analysis.Parabolic RicciFlow.Analysis.Sobolev
open scoped Manifold ContDiff

namespace RicciFlow.Analysis.Heat

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

/-- A smooth Ricci flow constructs a unique strong solution of its actual
Hodge equation from every datum in the natural trace space, on an interval
independent of that datum. No representation or analytic estimates are inputs. -/
theorem exists_unique_local_strong_hodge_solution
    (g : ℝ → SmoothRiemannianMetric I M) {b : ℝ} (hb : 0 < b)
    (hg : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun q : M × ℝ => (⟨q.1, (g q.2).inner q.1⟩ :
        TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
          (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)))
      (univ ×ˢ Icc 0 b))
    (hflow : ∀ r ∈ Icc 0 b, ∀ x (v w : TangentSpace I x),
      HasDerivWithinAt (fun q => (g q).inner x v w)
        (-2 * ricciTensor (g r) x v w) (Icc 0 b) r) (n : ℕ) :
    ∃ T : ℝ, 0 < T ∧ T ≤ b ∧ T ≤ 1 ∧
      ∀ u0 : TensorHs (g 0) 0 1 ((n + 1 : ℕ) : ℝ),
      ∃! p, IsStrongHodgeSolution (g 0) g n T u0 p := by
  obtain ⟨δ, hδ, hδ1, hex⟩ := exists_local_strong_hodge_restart_radius g hb hg hflow n
    (c := 0) ⟨le_rfl, hb.le⟩
  let T := min δ b
  have hT : 0 < T := lt_min hδ hb
  have hTδ : T ≤ δ := min_le_left _ _
  have hTb : T ≤ b := min_le_right _ _
  refine ⟨T, hT, hTb, hTδ.trans hδ1, ?_⟩
  intro u0
  simpa only [zero_add] using hex 0 T ⟨le_rfl, hb.le⟩
    (by simpa only [dist_self] using hδ) hT hTδ (by simpa only [zero_add] using hTb) u0

end RicciFlow.Analysis.Heat
