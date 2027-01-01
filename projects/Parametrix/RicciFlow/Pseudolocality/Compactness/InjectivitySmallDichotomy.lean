/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Pseudolocality.Compactness.InjectivityDichotomy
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

/-- The actual injectivity split can impose the original small time-window
condition on every member of the collapsing subsequence. Only a tail is taken,
and both branches keep a strictly increasing map into the original sequence. -/
theorem canonical_base_injectivity_small_dichotomy
    (X : PointedRiemannianSeq.{u, uE, uH} I)
    (hcomplete : ∀ i, RiemannianMetricComplete (X.obj i).metric)
    {α : ℝ} (hα : 0 < α) :
    let q := fun i => intrinsicInjectivityRadiusOf (X.obj i).metric (hcomplete i)
      (X.obj i).basepoint
    (∃ j : ℝ, 0 < j ∧ ∃ ρ : ℕ → ℕ, StrictMono ρ ∧
      ∀ i, ENNReal.ofReal j ≤ q (ρ i)) ∨
    (∃ (ρ : ℕ → ℕ) (r : ℕ → ℝ), StrictMono ρ ∧
      (∀ i, 0 < r i) ∧ (∀ i, r i ≤ 1) ∧ Tendsto r atTop (𝓝 0) ∧
      (∀ i, 4 * r i ^ 2 ≤ α) ∧ ∀ i, q (ρ i) = ENNReal.ofReal (r i)) := by
  let q := fun i => intrinsicInjectivityRadiusOf (X.obj i).metric (hcomplete i)
    (X.obj i).basepoint
  rcases canonical_base_injectivity_dichotomy X hcomplete with hnon | hcollapse
  · exact Or.inl hnon
  · obtain ⟨f, hf, hfinite, hreal, _hnorm⟩ := hcollapse
    have ht : Tendsto (fun i => 4 * (q (f i)).toReal ^ 2) atTop (𝓝 (0 : ℝ)) := by
      simpa only [zero_pow (by decide : 2 ≠ 0), mul_zero] using (hreal.pow 2).const_mul 4
    obtain ⟨N, hN⟩ := eventually_atTop.mp (ht.eventually (gt_mem_nhds hα))
    have hshift : StrictMono (fun i : ℕ => i + N) := by
      intro i j hij
      change i + N < j + N
      omega
    right
    refine ⟨fun i => f (i + N), fun i => (q (f (i + N))).toReal,
      hf.comp hshift, fun i => (hfinite (i + N)).2.1,
      fun i => (hfinite (i + N)).2.2.1, hreal.comp hshift.tendsto_atTop,
      fun i => (hN (i + N) (by omega)).le, fun i => (hfinite (i + N)).2.2.2.symm⟩

end RicciFlow.Pseudolocality.Compactness
