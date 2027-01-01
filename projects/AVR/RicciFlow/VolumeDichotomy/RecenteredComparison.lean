/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.CanonicalRecenter
import DifferentialGeometry.Geometry.Metric.Pullback.PartialDiffeomorph.Basic

/-! # Comparison maps under a fixed canonical recentering

These are the actual partial diffeomorphisms, including their domains, poles
and tangent maps. Compact exhaustion survives the fixed spatial change of gauge;
the source metric inner products transform by the exact chain rule and scale.
-/
noncomputable section
open Set Filter DifferentialGeometry
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
  [ChartedSpace H M] [ChartedSpace H N] [IsManifold I ∞ N]

/-- Compose a classical comparison map with the fixed inverse canonical flow
on the limit manifold; no source-dependent change of spatial gauge is used. -/
def recenteredComparisonMap (D : M ≃ₘ⟮I, I⟯ M)
    (Φ : PartialDiffeomorph I I M N ∞) : PartialDiffeomorph I I M N ∞ :=
  D.toPartialDiffeomorph.trans Φ

omit [IsManifold I ∞ N] in
@[simp] theorem recenteredComparisonMap_apply (D : M ≃ₘ⟮I, I⟯ M)
    (Φ : PartialDiffeomorph I I M N ∞) (x : M) :
    recenteredComparisonMap D Φ x = Φ (D x) := rfl

omit [IsManifold I ∞ N] in
@[simp] theorem mem_recenteredComparisonMap_source (D : M ≃ₘ⟮I, I⟯ M)
    (Φ : PartialDiffeomorph I I M N ∞) (x : M) :
    x ∈ (recenteredComparisonMap D Φ).source ↔ D x ∈ Φ.source := by
  change (x ∈ (Set.univ : Set M) ∧ D x ∈ Φ.source) ↔ D x ∈ Φ.source
  simp

omit [IsManifold I ∞ N] in
/-- Fixed recentering preserves the genuine compact-exhaustion property of
the original classical smooth comparison maps. No common spectral or spatial
neighborhood over all approximation indices is required. -/
theorem recenteredComparisonMap_source_exhausts (D : M ≃ₘ⟮I, I⟯ M)
    (Φ : ℕ → PartialDiffeomorph I I M N ∞)
    (hΦ : ∀ K : Set M, IsCompact K → ∀ᶠ j in atTop, K ⊆ (Φ j).source) :
    ∀ K : Set M, IsCompact K → ∀ᶠ j in atTop,
      K ⊆ (recenteredComparisonMap D (Φ j)).source := by
  intro K hK
  filter_upwards [hΦ (D '' K) (hK.image D.continuous)] with j hj
  intro x hx
  exact (mem_recenteredComparisonMap_source D (Φ j) x).mpr (hj (mem_image_of_mem D hx))

omit [IsManifold I ∞ N] in
/-- The tangent map is the actual manifold derivative of the composed partial
diffeomorphism at every point in its source. -/
theorem mfderiv_recenteredComparisonMap (D : M ≃ₘ⟮I, I⟯ M)
    (Φ : PartialDiffeomorph I I M N ∞) {x : M}
    (hx : x ∈ (recenteredComparisonMap D Φ).source) :
    mfderiv I I (recenteredComparisonMap D Φ) x =
      (mfderiv I I Φ (D x)).comp (mfderiv I I D x) := by
  exact mfderiv_comp x
    ((Φ.contMDiffOn_toFun.contMDiffAt (Φ.open_source.mem_nhds
      ((mem_recenteredComparisonMap_source D Φ x).mp hx))).mdifferentiableAt (by decide))
    (D.contMDiff.mdifferentiable (by decide) x)

/-- Exact source-metric inner-product identity for the Q/2 source rescaling.
For canonical recentering choose D to be the inverse old-time-minus-one flow;
CanonicalRecenter supplies the corresponding exact limit metric identity. -/
theorem recenteredComparisonMap_scaled_inner
    (D : M ≃ₘ⟮I, I⟯ M) (Φ : PartialDiffeomorph I I M N ∞)
    (g : SmoothRiemannianMetric I N) {x : M}
    (hx : x ∈ (recenteredComparisonMap D Φ).source) (u v : TangentSpace I x) :
    (scaleMetric (1 / 2 : ℝ) (by norm_num) g).inner (recenteredComparisonMap D Φ x)
      (mfderiv I I (recenteredComparisonMap D Φ) x u)
      (mfderiv I I (recenteredComparisonMap D Φ) x v) =
    (1 / 2 : ℝ) * g.inner (Φ (D x))
      (mfderiv I I Φ (D x) (mfderiv I I D x u))
      (mfderiv I I Φ (D x) (mfderiv I I D x v)) := by
  rw [mfderiv_recenteredComparisonMap D Φ hx]
  rfl

end RicciFlow.VolumeDichotomy
