/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.TimeSmoothSobolevHodgeEvolution
import RicciFlow.Analysis.Sobolev.CovectorJointRegularity

/-! The constructed Hodge evolution has genuine joint space-time smoothness
on the interior, in the actual cotangent bundle. Sobolev continuity and the
pointwise Sobolev equation retain the original closed time interval. -/

noncomputable section
open Set Filter MeasureTheory Bundle DifferentialGeometry
open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.MaximalRegularity
open DifferentialGeometry.Geometry.Curvature
open RicciFlow.Analysis.Parabolic RicciFlow.Analysis.Sobolev
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Connection
open scoped Manifold ContDiff

namespace RicciFlow.Analysis.Heat

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

/-- Smooth initial covectors produce a full-interval Sobolev Hodge
evolution represented by actual covectors jointly smooth on the interior.
The prescribed initial value and closed-time Sobolev equation are retained;
no joint regularity at the endpoints or bundle kernel is asserted here. -/
theorem exists_jointly_smooth_interior_hodge_evolution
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
    ∃ F : ℝ → SmoothCcTensor q 0 1, F 0 = η ∧
      (∀ n : ℕ, ContinuousOn (fun t => ccTensorToHs q 1 (n : ℝ) (F t)) (Icc 0 b)) ∧
      (∀ n : ℕ, ContDiffOn ℝ ∞ (fun t => ccTensorToHs q 1 (n : ℝ) (F t)) (Ioo 0 b)) ∧
      ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞
        (fun z : M × ℝ => TotalSpace.mk' (E →L[ℝ] ℝ)
          (E := fun x : M => TangentSpace I x →L[ℝ] ℝ) z.1
          (cotangentToCLM ((F z.2).toSection z.1 (unitZeroSec (I := I) z.1))))
        (univ ×ˢ Ioo 0 b) ∧
      ∀ (n : ℕ) t, t ∈ Icc 0 b →
        HasDerivWithinAt (fun r => ccTensorToHs q 1 (n : ℝ) (F r))
          (hodgeOneFormHs q (g t) n (ccTensorToHs q 1 ((n + 2 : ℕ) : ℝ) (F t))) (Icc 0 b) t := by
  obtain ⟨F, hF0, hc, hs, hd⟩ := exists_time_smooth_sobolev_hodge_evolution g hb hg hflow q η
  exact ⟨F, hF0, hc, hs, contMDiffOn_covector_of_ccTensorToHs q (Ioo 0 b) F hs, hd⟩

end RicciFlow.Analysis.Heat
