/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.GlobalStrongHodgeSolution
import RicciFlow.Analysis.Heat.Evolving.StrongHodgeInclusion

/-! Smooth initial one-form data produce compatible strong Hodge solutions
at every integer Sobolev order on the same full time interval. -/

noncomputable section
open Set Filter MeasureTheory Bundle DifferentialGeometry
open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.MaximalRegularity
open DifferentialGeometry.Geometry.Curvature
open RicciFlow.Analysis.Parabolic RicciFlow.Analysis.Sobolev
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Integral.L2
open scoped Manifold ContDiff

namespace RicciFlow.Analysis.Heat

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

/-- For smooth initial one-forms, all Sobolev-order solutions exist on the
same prescribed interval and agree under the canonical inclusions. -/
theorem exists_compatible_strong_hodge_solutions
    (g : ℝ → SmoothRiemannianMetric I M) {b : ℝ} (hb : 0 < b)
    (hg : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun q : M × ℝ => (⟨q.1, (g q.2).inner q.1⟩ :
        TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
          (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)))
      (univ ×ˢ Icc 0 b))
    (hflow : ∀ r ∈ Icc 0 b, ∀ x (v w : TangentSpace I x),
      HasDerivWithinAt (fun q => (g q).inner x v w)
        (-2 * ricciTensor (g r) x v w) (Icc 0 b) r)
    (q : SmoothRiemannianMetric I M) (η : SmoothCcTensor q 0 1) :
    ∃ p : ∀ n : ℕ, timeH1 (TensorHs q 0 1 (n : ℝ)) b ×
        timeL2 (TensorHs q 0 1 ((n + 2 : ℕ) : ℝ)) b,
      (∀ n, IsStrongHodgeSolution q g n b
        (ccTensorToHs q 1 ((n + 1 : ℕ) : ℝ) η) (p n)) ∧
      ∀ n m (hnm : n ≤ m), strongHodgeInclusion q hnm b (p m) = p n := by
  classical
  have hex (n : ℕ) := exists_unique_strong_hodge_solution g hb hg hflow n q
    (ccTensorToHs q 1 ((n + 1 : ℕ) : ℝ) η)
  choose p hp huniq using hex
  refine ⟨p, hp, ?_⟩
  intro n m hnm
  apply huniq n
  have h := (hp m).inclusion hnm
  rw [tensorHsInclusion_ccTensorToHs] at h
  exact h

end RicciFlow.Analysis.Heat
