/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.VolumeDichotomy.ScalarTailCutoffCalculus
import DifferentialGeometry.Geometry.Metric.RicciSoliton.Normalized
import DifferentialGeometry.Geometry.Metric.RicciSoliton.Identities

/-! # The actual scalar tail cutoff on a normalized four-dimensional shrinker

Source: `VolumeDichotomy02.tex`, proof of `lem:tail`. The potential estimates
used in the normalized-cutoff calculus are consequences of the genuine
normalized soliton equations, with V=1+f and S the metric scalar curvature.
-/
noncomputable section
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

/-- The manuscript's fixed cutoff is an actual smooth function of the
metric scalar curvature and the normalized potential. On its transition,
one constant controls both derivatives. Only the scalar derivative bounds
remain as geometric inputs; the potential estimates are derived here. -/
theorem exists_normalized_shrinker_scalar_tail_cutoff
    {g : SmoothRiemannianMetric I M} {f : C^∞⟮I, M; ℝ⟯}
    (hn : normalizedGradientRicciSoliton g f) (hdim : Module.finrank ℝ E = 4)
    (hscalar : ∀ x, 0 ≤ metricScalarAt g x) {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) :
    ∃ ξ : C^∞⟮I, M; ℝ⟯, ∃ K : ℝ, 0 < K ∧
      (∀ x, ξ x = scalarTailCutoff (metricScalarAt g x / Real.sqrt (1 + f x))) ∧
      ∀ x : M, Real.sqrt (1 + f x) ≤ metricScalarAt g x →
        metricScalarAt g x ≤ 2 * Real.sqrt (1 + f x) →
        Real.sqrt (normGradSqFun g (metricScalarAt g) x) ≤
          A * metricScalarAt g x * Real.sqrt (metricScalarAt g x) →
        |weightedLaplacian g f ⟨metricScalarAt g, metricScalar_smooth g⟩ x| ≤
          B * metricScalarAt g x ^ 2 →
        Real.sqrt (normGradSqFun g ξ x) ≤ K * Real.sqrt (metricScalarAt g x) ∧
          |weightedLaplacian g f ξ x| ≤ K * metricScalarAt g x := by
  let _ : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  let V : C^∞⟮I, M; ℝ⟯ := ContMDiffMap.const 1 + f
  let S : C^∞⟮I, M; ℝ⟯ := ⟨metricScalarAt g, metricScalar_smooth g⟩
  have hf0 (x : M) : 0 ≤ f x := by
    have hh := hn.2.2 x
    have hg := normGradSqFun_nonneg g f x
    linarith [hscalar x]
  have hV (x : M) : 0 < V x := by change 0 < 1 + f x; linarith [hf0 x]
  have hgradV (x : M) : gradientFun g V x = gradientFun g f x := by
    change gradientFun g (fun y => 1 + f y) x = _
    rw [gradientFun_add g mdifferentiableAt_const
      (f.contMDiff.mdifferentiableAt (by simp)), gradientFun_const, zero_add]
  have hnormV (x : M) : normGradSqFun g V x = normGradSqFun g f x := by
    change g.inner x (gradientFun g V x) (gradientFun g V x) = _
    rw [hgradV]
    rfl
  have hpotential (x : M) : weightedLaplacian g f f x = 2 - f x := by
    have hc : ∀ y : M, metricScalarAt g y +
        g.inner y (gradFun g f y) (gradFun g f y) - (1 : ℝ) * f y = 0 := by
      intro y
      have hh := hn.2.2 y
      change metricScalarAt g y +
        g.inner y (gradFun g f y) (gradFun g f y) = f y at hh
      linarith
    have hh := gradientRicciSoliton_weightedLaplacian_potential hn.2.1 hc x
    norm_num [hdim] at hh
    exact hh
  have hlapV (x : M) : weightedLaplacian g f V x = 2 - f x := by
    change weightedLaplacian g f (ContMDiffMap.const 1 + f) x = _
    rw [weightedLaplacian_add, weightedLaplacian_const, zero_add, hpotential]
  obtain ⟨K, hK, hbounds⟩ := scalarTailCutoff_transition_bounds g f S V hV hA hB
  refine ⟨scalarTailCutoffMap S V hV, K, hK, ?_, ?_⟩
  · intro x
    exact scalarTailCutoffMap_eq S V hV x
  · intro x hlo hhi hSgrad hSlap
    apply hbounds x (by change 1 ≤ 1 + f x; linarith [hf0 x]) hlo hhi hSgrad hSlap
    · rw [hnormV]
      have hh := hn.2.2 x
      change normGradSqFun g f x ≤ 1 + f x
      linarith [hscalar x]
    · rw [hlapV]
      change |2 - f x| ≤ 2 * (1 + f x)
      exact abs_le.mpr ⟨by linarith [hf0 x], by linarith [hf0 x]⟩

end RicciFlow.VolumeDichotomy
