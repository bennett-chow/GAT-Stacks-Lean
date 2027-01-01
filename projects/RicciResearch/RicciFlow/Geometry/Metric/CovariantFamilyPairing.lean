/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.CovariantFamilyNorm
import RicciFlow.Geometry.Manifold.BundleOperations
import DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.Tensor0SMetricIneq

/-! Joint smoothness of the moving inner product of actual covariant tensor families. -/

noncomputable section
open Set Bundle DifferentialGeometry DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Tensor.RSTensor
open scoped Manifold ContDiff

namespace RicciFlow.Geometry.Metric

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Pairing two jointly smooth tensor sections in a jointly smooth metric
is jointly smooth on the same time set. -/
theorem inner_covariant_family_contMDiffOn
    {J : Set ℝ} {k : ℕ} (g : ℝ → SmoothRiemannianMetric I M)
    (A B : ℝ → ∀ x : M, Tensor0SSpace k I x)
    (hg : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (g p.1).inner p.2⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))) (J ×ˢ univ))
    (hA : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, Tensor0SModel k ℝ E)) ∞
      (fun p : ℝ × M => (⟨p.2, A p.1 p.2⟩ : TotalSpace (Tensor0SModel k ℝ E)
        (fun x => Tensor0SSpace k I x))) (J ×ˢ univ))
    (hB : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, Tensor0SModel k ℝ E)) ∞
      (fun p : ℝ × M => (⟨p.2, B p.1 p.2⟩ : TotalSpace (Tensor0SModel k ℝ E)
        (fun x => Tensor0SSpace k I x))) (J ×ˢ univ)) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => inner0S (g p.1) p.2 k (A p.1 p.2) (B p.1 p.2))
      (J ×ˢ univ) := by
  have hsum := normSq_covariant_family_contMDiffOn g
    (fun r x => A r x + B r x) hg (hA.add_bundle hB)
  have ha := normSq_covariant_family_contMDiffOn g A hg hA
  have hb := normSq_covariant_family_contMDiffOn g B hg hB
  convert (((hsum.sub ha).sub hb).div_const 2) using 1
  funext p
  rw [normSq0S_add]
  ring

end RicciFlow.Geometry.Metric
