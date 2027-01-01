/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Topology.Manifold.CorePartialDiffeomorph
import RicciFlow.Geometry.Metric.CoreAnalyticTransport

/-! # The actual ambient differential of the retained open-core map -/
noncomputable section
open Set Function Manifold DifferentialGeometry
open scoped Manifold ContDiff Topology
namespace RicciFlow.Geometry.Metric
open RicciFlow.Topology.Manifold
variable {E F H H' M N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H] [TopologicalSpace H']
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F H'}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N] [T2Space N]

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
  [IsManifold I ∞ M] [T2Space M] [IsManifold J ∞ N] [T2Space N] in
/-- The ambient partial map has exactly the differential of the original core
diffeomorphism, under the standard tangent identifications for open subsets. -/
theorem mfderiv_corePartialDiffeomorph
    (U : TopologicalSpace.Opens M) (V : TopologicalSpace.Opens N)
    (Φ : Diffeomorph I J U V ∞) (x₀ : M) (y₀ : N) (x : U) :
    mfderiv I J (corePartialDiffeomorph U V Φ x₀ y₀) x.val = mfderiv I J Φ x := by
  let e := corePartialDiffeomorph U V Φ x₀ y₀
  have hf : e ∘ (Subtype.val : U → M) = fun z : U => (Φ z).val := by
    funext z
    change (Subtype.val : U → M).extend (fun w : U => (Φ w).val)
      (fun _ => y₀) z.val = _
    exact Subtype.val_injective.extend_apply _ _ z
  have h := mfderiv_comp x
    (e.mdifferentiableAt (by decide : (∞ : ℕ∞ω) ≠ 0) x.property)
    (contMDiff_subtype_val.mdifferentiableAt (by decide : (∞ : ℕ∞ω) ≠ 0))
  rw [hf, DifferentialGeometry.mfderiv_subtypeVal_comp, mfderiv_subtype_val] at h
  erw [ContinuousLinearMap.comp_id] at h
  exact h.symm

/-- The actual ambient partial map is a metric isometry throughout its source
core, as a consequence of the retained bundled metric pullback identity. -/
theorem corePartialDiffeomorph_preserves_inner
    (g : SmoothRiemannianMetric I M) (G : SmoothRiemannianMetric J N)
    (U : TopologicalSpace.Opens M) (V : TopologicalSpace.Opens N)
    (Φ : Diffeomorph I J U V ∞) (x₀ : M) (y₀ : N)
    (hmetric : Diffeomorph.pullbackMetricCross (G.restrictOpen V) Φ = g.restrictOpen U) :
    let e := corePartialDiffeomorph U V Φ x₀ y₀
    ∀ x ∈ U, ∀ v w : TangentSpace I x,
      g.inner x v w = G.inner (e x) (mfderiv I J e x v) (mfderiv I J e x w) := by
  intro e x hx v w
  have he : e x = (Φ ⟨x, hx⟩).val := by
    change (Subtype.val : U → M).extend (fun w : U => (Φ w).val)
      (fun _ => y₀) x = _
    exact Subtype.val_injective.extend_apply _ _ (⟨x, hx⟩ : U)
  have h := congrArg (fun k : SmoothRiemannianMetric I U => k.inner ⟨x, hx⟩ v w) hmetric
  erw [Diffeomorph.pullbackMetricCross_inner,
    SmoothRiemannianMetric.restrictOpen_inner, SmoothRiemannianMetric.restrictOpen_inner] at h
  change g.inner x v w = G.inner (e x) _ _
  rw [he, mfderiv_corePartialDiffeomorph U V Φ x₀ y₀ (⟨x, hx⟩ : U)]
  exact h.symm

end RicciFlow.Geometry.Metric
