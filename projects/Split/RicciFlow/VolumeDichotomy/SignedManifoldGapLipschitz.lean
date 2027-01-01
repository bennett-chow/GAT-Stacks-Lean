/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.VolumeDichotomy.SignedGapLipschitz
import RicciFlow.VolumeDichotomy.SignedTopEigenHessian
import RicciFlow.VolumeDichotomy.CalibratedWeightAssembly

/-! # The true lower gap is locally Lipschitz for the shrinker distance -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Matrix Bundle Manifold Set Filter DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff Topology Matrix.Norms.Frobenius NNReal ENNReal
namespace RicciFlow.VolumeDichotomy
variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- A C¹ germ with values in a real normed vector space has a local Lipschitz
bound for the given Riemannian source metric. -/
theorem exists_local_riemannian_lipschitz_to_model
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (g : SmoothRiemannianMetric I M) {F : M → V} {x : M} (hF : ContMDiffAt I 𝓘(ℝ, V) 1 F x) :
    ∃ (K : ℝ≥0) (U : Set M), U ∈ 𝓝 x ∧ ∀ y ∈ U, ∀ z ∈ U,
      edist (F y) (F z) ≤ (K : ℝ≥0∞)*riemannianEDistOf g y z := by
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle E (TangentSpace I : M → Type _) :=
    ⟨g.inner, g.contMDiff.continuous, fun _ _ _ => rfl⟩
  let : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional (M := M) I
  let : PseudoEMetricSpace M := .ofRiemannianMetric I M
  let : IsRiemannianManifold I M := ⟨fun _ _ => rfl⟩
  obtain ⟨K, s, hs, hKs⟩ :=
    DifferentialGeometry.Geometry.Riemannian.exists_lipschitzOnWith_extChartAt (I := I) x
  have hcomp : ContMDiffWithinAt 𝓘(ℝ, E) 𝓘(ℝ, V) 1 (F ∘ (extChartAt I x).symm)
      (range I) (extChartAt I x x) :=
    hF.comp_contMDiffWithinAt_of_eq (contMDiffWithinAt_extChartAt_symm_range_self x)
      ((extChartAt I x).left_inv (mem_extChartAt_source x))
  obtain ⟨L, t, ht, hLt⟩ := hcomp.contDiffWithinAt.exists_lipschitzOnWith I.convex_range
  have htpre : (extChartAt I x) ⁻¹' t ∈ 𝓝 x :=
    extChartAt_preimage_mem_nhds_of_mem_nhdsWithin (mem_extChartAt_source x) ht
  let u := s ∩ (extChartAt I x) ⁻¹' t ∩ (extChartAt I x).source
  have hu : u ∈ 𝓝 x := inter_mem (inter_mem hs htpre) (extChartAt_source_mem_nhds x)
  refine ⟨L * K, u, hu, ?_⟩
  intro y hy z hz
  rcases hy with ⟨⟨hys, hyt⟩, hysrc⟩
  rcases hz with ⟨⟨hzs, hzt⟩, hzsrc⟩
  have hcoord : edist (F y) (F z) ≤ L * edist (extChartAt I x y) (extChartAt I x z) := by
    simpa only [Function.comp_apply, (extChartAt I x).left_inv hysrc,
      (extChartAt I x).left_inv hzsrc] using hLt hyt hzt
  refine hcoord.trans ?_
  calc
    (L : ENNReal) * edist (extChartAt I x y) (extChartAt I x z) ≤
        L * (K * edist y z) := mul_right_mono (hKs hys hzs)
    _ = (L * K) * edist y z := by simp only [mul_assoc]

private abbrev Mat := Matrix (Fin 3) (Fin 3) ℝ
private local instance : ChartedSpace (Matrix (Fin 3) (Fin 3) ℝ)
    (Matrix (Fin 3) (Fin 3) ℝ) := chartedSpaceSelf _

/-- In a smooth symmetric horizontal matrix field the genuine unregularized
gap is locally Lipschitz for the manifold distance, even when the lower eigenvalues coincide. -/
theorem actual_lower_gap_riemannian_lipschitz_at (g : SmoothRiemannianMetric I M)
    (A : M → Mat) (x : M) (hA : ContMDiffAt I 𝓘(ℝ, Mat) 1 A x)
    (hdom : A x ∈ simpleTopProjectionDomain) (hsymm : ∀ᶠ y in 𝓝 x, (A y)ᵀ = A y) :
    ∃ (K : ℝ≥0) (U : Set M), U ∈ 𝓝 x ∧ ∀ y ∈ U, ∀ z ∈ U,
      edist (regularizedLowerBlockGap 0 (A y)) (regularizedLowerBlockGap 0 (A z)) ≤
        (K : ℝ≥0∞) * riemannianEDistOf g y z := by
  obtain ⟨L,V,hV,hgap⟩ := lower_gap_lipschitz_on_simple_top (interior_subset hdom).1
  obtain ⟨K,U,hU,hm⟩ := exists_local_riemannian_lipschitz_to_model g hA
  let W := U ∩ A ⁻¹' V ∩ {y | (A y)ᵀ = A y}
  refine ⟨L*K,W,inter_mem (inter_mem hU (hA.continuousAt hV)) hsymm,?_⟩
  intro y hy z hz
  have h := hgap (show A y ∈ _ from ⟨hy.1.2,hy.2⟩) (show A z ∈ _ from ⟨hz.1.2,hz.2⟩)
  exact h.trans (by simpa only [ENNReal.coe_mul,mul_assoc] using
    (show (L : ℝ≥0∞)*edist (A y) (A z) ≤ L*(K*riemannianEDistOf g y z) from
      mul_right_mono (hm y hy.1.1 z hz.1.1)))

end RicciFlow.VolumeDichotomy
