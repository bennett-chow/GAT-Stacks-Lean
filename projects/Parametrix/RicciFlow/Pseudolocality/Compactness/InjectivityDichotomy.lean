/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Sequences.InjectivityDichotomy
import RicciFlow.Geometry.Exponential.Scaling
import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Defs

/-! # The dichotomy for the actual canonical base injectivity radii -/
set_option autoImplicit false
noncomputable section
open Filter DifferentialGeometry DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.Riemannian
open RicciFlow.Analysis.Sequences RicciFlow.Geometry.Exponential
open scoped Manifold ContDiff Topology ENNReal
namespace RicciFlow.Pseudolocality.Compactness
universe u uE uH
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless]
attribute [local instance] PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact PointedRiemannianManifold.t2TangentBundle

/-- The actual canonical base radii split into a noncollapsing subsequence or
a finite positive collapsing subsequence. In the latter case the same radii
normalize the corresponding source metrics to injectivity exactly one. -/
theorem canonical_base_injectivity_dichotomy
    (X : PointedRiemannianSeq.{u, uE, uH} I)
    (hcomplete : ∀ i, RiemannianMetricComplete (X.obj i).metric) :
    let q := fun i => intrinsicInjectivityRadiusOf (X.obj i).metric (hcomplete i)
      (X.obj i).basepoint
    (∃ r : ℝ, 0 < r ∧ ∃ f : ℕ → ℕ, StrictMono f ∧
      ∀ i, ENNReal.ofReal r ≤ q (f i)) ∨
    (∃ f : ℕ → ℕ, StrictMono f ∧
      (∀ i, q (f i) ≠ ⊤ ∧ 0 < (q (f i)).toReal ∧ (q (f i)).toReal ≤ 1 ∧
        ENNReal.ofReal (q (f i)).toReal = q (f i)) ∧
      Tendsto (fun i => (q (f i)).toReal) atTop (𝓝 0) ∧
      ∀ i, ∀ hr : 0 < (q (f i)).toReal,
        intrinsicInjectivityRadiusOf
          (scaleMetric (((q (f i)).toReal) ^ 2)⁻¹ (inv_pos.mpr (sq_pos_of_pos hr))
            (X.obj (f i)).metric)
          ((hcomplete (f i)).scaleMetric _ (inv_pos.mpr (sq_pos_of_pos hr)))
          (X.obj (f i)).basepoint = 1) := by
  dsimp only
  let q := fun i => intrinsicInjectivityRadiusOf (X.obj i).metric (hcomplete i)
    (X.obj i).basepoint
  rcases positive_lower_subsequence_or_tendsto_zero q with hnon | hzero
  · exact Or.inl hnon
  · obtain ⟨f, hf, hfinite, hreal⟩ := finite_positive_subsequence_of_tendsto_zero q
      (fun i => intrinsicInjectivityRadiusOf_pos _ _ _) hzero
    right
    refine ⟨f, hf, hfinite, hreal, ?_⟩
    intro i hr
    exact intrinsicInjectivityRadiusOf_normalize (X.obj (f i)).metric (hcomplete (f i))
      (X.obj (f i)).basepoint (hfinite i).1

end RicciFlow.Pseudolocality.Compactness
