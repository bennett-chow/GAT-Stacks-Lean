/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.VolumeDichotomy.TangentGoodSlice
import DifferentialGeometry.Geometry.Curvature.Naturality.Pullback.LocalCross

/-! Curvature sign on every actual regular chart gives curvature sign on the
canonical global good-slice metric. The proof uses the genuine slice maps,
their invertible differentials, and naturality of the actual Ricci tensor. -/
noncomputable section
open Bundle Manifold Set Filter MeasureTheory TopologicalSpace DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Curvature
open Bamler Bamler.MetricFlow
open scoped Bundle Manifold ContDiff Topology ENNReal
universe u
namespace RicciFlow.VolumeDichotomy
attribute [local instance] PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact PointedRiemannianManifold.t2TangentBundle

/-- Actual chart Ricci nonnegativity glues to the canonical native slice
metric, without a curvature-sign assumption on that metric. -/
theorem sliceMetric_ricci_nonneg_of_regular_charts
    {I : Set ℝ} (F : MetricFlow.{u} I) (hI : I.OrdConnected) (hIn : I.Nontrivial)
    (t : ℝ) (n : ℕ)
    (hRic : ∀ (φ : F.RegularChart), t ∈ φ.openTimes →
      ∀ x, ∀ v : TangentSpace (𝓡 φ.dim) x, 0 ≤ ricciTensor (φ.metric t) x v v) :
    ∀ x, ∀ v : TangentSpace (𝓡 n) x, 0 ≤ ricciTensor (SliceManifold.metric F t n) x v v := by
  let : SigmaCompactSpace (SliceManifold F t n) := SliceManifold.sigmaCompactSpace hI hIn
  intro x v
  obtain ⟨φ,⟨ht,hn⟩,a,rfl⟩ := x.exists_eq_toSliceManifold
  have hinv := φ.isInvertible_mfderiv_toSliceManifold ht hn a
  let w := (mfderiv (𝓡 φ.dim) (𝓡 n) (φ.toSliceManifold ht hn) a).inverse v
  have h := hRic φ ht a w
  rw [← φ.localPullMetric_sliceMetric ht hn, ricciTensor_localPull] at h
  simpa only [w, hinv.self_apply_inverse] using h

/-- The actual global realization produced from a good slice inherits Ricci
nonnegativity from the ordinary regular-chart metrics. -/
theorem goodSliceRealization_ricci_nonneg
    {I : Set ℝ} (F : MetricFlow.{u} I) (hI : I.OrdConnected) (hIn : I.Nontrivial)
    {t : ℝ} (ht : t ∈ I) (n : ℕ) (z : F.Slice ⟨t, ht⟩)
    (hdim : ∀ x : F.Slice ⟨t, ht⟩, F.HasLocalDimension ⟨⟨t, ht⟩,x⟩ n)
    (hint : F.IsIntrinsicAt ⟨t, ht⟩)
    (hRic : ∀ (φ : F.RegularChart), t ∈ φ.openTimes →
      ∀ x, ∀ v : TangentSpace (𝓡 φ.dim) x, 0 ≤ ricciTensor (φ.metric t) x v v) :
    ∀ x, ∀ v : TangentSpace (𝓡 n) x,
      0 ≤ ricciTensor (goodSliceRealization F hI hIn ht n z hdim hint).model.metric x v v := by
  change ∀ x, ∀ v : TangentSpace (𝓡 n) x,
    0 ≤ ricciTensor (SliceManifold.metric F t n) x v v
  exact sliceMetric_ricci_nonneg_of_regular_charts F hI hIn t n hRic

end RicciFlow.VolumeDichotomy
