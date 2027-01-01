/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.LocalStrongHodgeRestart
import RicciFlow.Analysis.Heat.Evolving.StrongHodgeReference
import RicciFlow.Topology.CompactLocalRadius

/-! A compact time interval gives one positive restart length for the
actual Hodge equation at a fixed Sobolev order. The length works for every
starting time, reference metric, and initial datum. -/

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

/-- A smooth Ricci flow on a compact time interval has a uniform positive
strong-solution step at each Sobolev order. The same step works for every
starting time and every natural trace datum, in any smooth reference metric. -/
theorem exists_uniform_strong_hodge_restart_time
    (g : ℝ → SmoothRiemannianMetric I M) {b : ℝ} (hb : 0 < b)
    (hg : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun q : M × ℝ => (⟨q.1, (g q.2).inner q.1⟩ :
        TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
          (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)))
      (univ ×ˢ Icc 0 b))
    (hflow : ∀ r ∈ Icc 0 b, ∀ x (v w : TangentSpace I x),
      HasDerivWithinAt (fun q => (g q).inner x v w)
        (-2 * ricciTensor (g r) x v w) (Icc 0 b) r) (n : ℕ) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧
      ∀ z T : ℝ, z ∈ Icc 0 b → 0 < T → T ≤ δ → z + T ≤ b →
      ∀ (q : SmoothRiemannianMetric I M) (u0 : TensorHs q 0 1 ((n + 1 : ℕ) : ℝ)),
      ∃! p, IsStrongHodgeSolution q (fun t => g (z + t)) n T u0 p := by
  classical
  have hlocal (c : Icc (0 : ℝ) b) :=
    exists_local_strong_hodge_restart_radius g hb hg hflow n c.property
  choose radius hpos hle1 hsolve using hlocal
  obtain ⟨ε, hε, hcover⟩ := RicciFlow.Topology.exists_uniform_local_radius
    (K := Icc (0 : ℝ) b) isCompact_Icc radius hpos
  refine ⟨min ε 1, lt_min hε zero_lt_one, min_le_right _ _, ?_⟩
  intro z T hz hT hTδ hzT q u0
  obtain ⟨c, hzc, hεc⟩ := hcover z hz
  let v0 := covariantHsMetricEquiv q (g c) 1 (n + 1) u0
  have hex := hsolve c z T hz hzc hT
    ((hTδ.trans (min_le_left _ _)).trans hεc) hzT v0
  have h := (existsUnique_strongHodgeSolution_changeReference_iff
    (g c) q (fun t => g (z + t)) n T v0).mp hex
  dsimp only [v0] at h
  rw [← covariantHsMetricEquiv_symm q (g c), ContinuousLinearEquiv.symm_apply_apply] at h
  exact h

end RicciFlow.Analysis.Heat
