/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import DifferentialGeometry.Geometry.Metric.OpenEmbeddingPullback
import DifferentialGeometry.Topology.Manifold.Diffeomorph.Restriction

/-! # Restricting actual isometric cores without changing either metric -/

noncomputable section
open Set Manifold DifferentialGeometry
open scoped Manifold ContDiff
namespace RicciFlow.Geometry.Metric
variable {E F H H' M N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H] [TopologicalSpace H']
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F H'}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N] [T2Space N]

/-- Restricting the actual core map preserves the pullback identity for the
same original and target metrics. -/
theorem pullbackMetricCross_restrict_core
    (g : SmoothRiemannianMetric I M) (G : SmoothRiemannianMetric J N)
    (U S : TopologicalSpace.Opens M) (V Y : TopologicalSpace.Opens N)
    (hSU : S ≤ U) (Φ : Diffeomorph I J U V ∞) (d : Diffeomorph I J S Y ∞)
    (hd : ∀ x : S, (d x : N) = (Φ ⟨x.val, hSU x.property⟩ : N))
    (hmetric : Diffeomorph.pullbackMetricCross (G.restrictOpen V) Φ = g.restrictOpen U) :
    Diffeomorph.pullbackMetricCross (G.restrictOpen Y) d = g.restrictOpen S := by
  let incl : S → U := fun x => ⟨x.val, hSU x.property⟩
  have hi : ContMDiff I I ∞ incl := by
    apply (ContMDiff.subtypeVal_comp_iff U incl).mp
    exact contMDiff_subtype_val
  have hiD (x : S) : mfderiv I I incl x = ContinuousLinearMap.id ℝ E := by
    rw [← DifferentialGeometry.mfderiv_subtypeVal_comp incl x]
    exact mfderiv_subtype_val S x
  have he : (fun x : S => (d x : N)) = (fun x : S => (Φ (incl x) : N)) := funext hd
  have hdD (x : S) : mfderiv I J d x = mfderiv I J Φ (incl x) := by
    have hΦ : ContMDiff I J ∞ (fun y : U => (Φ y : N)) :=
      contMDiff_subtype_val.comp Φ.contMDiff
    have hmap := congrArg (β := E →L[ℝ] F) (fun f : S → N => mfderiv I J f x) he
    have h1 : (mfderiv I J d x : E →L[ℝ] F) =
        (mfderiv I J (fun y : S => (d y : N)) x : E →L[ℝ] F) :=
      (DifferentialGeometry.mfderiv_subtypeVal_comp d x).symm
    have h2 : (mfderiv I J ((fun y : U => (Φ y : N)) ∘ incl) x : E →L[ℝ] F) =
        (mfderiv I J (fun y : U => (Φ y : N)) (incl x)).comp (mfderiv I I incl x) :=
      mfderiv_comp x (hΦ.mdifferentiableAt (by simp)) (hi.mdifferentiableAt (by simp))
    have h3 : ((mfderiv I J (fun y : U => (Φ y : N)) (incl x)).comp
        (mfderiv I I incl x) : E →L[ℝ] F) = mfderiv I J Φ (incl x) := by
      rw [DifferentialGeometry.mfderiv_subtypeVal_comp Φ (incl x), hiD x]
      rfl
    exact h1.trans (hmap.trans (h2.trans h3))
  apply SmoothRiemannianMetric.ext_inner
  intro x v w
  have h := congrArg (fun k : SmoothRiemannianMetric I U => k.inner (incl x) v w) hmetric
  erw [Diffeomorph.pullbackMetricCross_inner, SmoothRiemannianMetric.restrictOpen_inner,
    SmoothRiemannianMetric.restrictOpen_inner] at h ⊢
  rw [hdD, hd x]
  exact h

/-- A smaller fixed core inherits a restriction of the same diffeomorphism,
with exact forward and inverse point maps and the metric identity at every
supplied time. No kernel or metric is reselected. -/
theorem exists_restrict_metric_core
    (g : ℝ → SmoothRiemannianMetric I M) (G : ℝ → SmoothRiemannianMetric J N)
    (D : Set ℝ) (U S : TopologicalSpace.Opens M) (V : TopologicalSpace.Opens N)
    (hSU : S ≤ U) (Φ : Diffeomorph I J U V ∞)
    (hmetric : ∀ t ∈ D,
      Diffeomorph.pullbackMetricCross ((G t).restrictOpen V) Φ = (g t).restrictOpen U) :
    ∃ (Y : TopologicalSpace.Opens N) (hYV : Y ≤ V),
      (Y : Set N) = Subtype.val '' (Φ '' (Subtype.val ⁻¹' (S : Set M))) ∧
      ∃ d : Diffeomorph I J S Y ∞,
        (∀ x : S, (d x : N) = (Φ ⟨x.val, hSU x.property⟩ : N)) ∧
        (∀ y : Y, (d.symm y : M) = (Φ.symm ⟨y.val, hYV y.property⟩ : M)) ∧
        ∀ t ∈ D,
          Diffeomorph.pullbackMetricCross ((G t).restrictOpen Y) d = (g t).restrictOpen S := by
  obtain ⟨Y, hYV, hY, d, hd, hi⟩ :=
    DifferentialGeometry.Manifold.Diffeomorph.exists_restrict_opens Φ S hSU
  exact ⟨Y, hYV, hY, d, hd, hi, fun t ht =>
    pullbackMetricCross_restrict_core (g t) (G t) U S V Y hSU Φ d hd (hmetric t ht)⟩

end RicciFlow.Geometry.Metric
