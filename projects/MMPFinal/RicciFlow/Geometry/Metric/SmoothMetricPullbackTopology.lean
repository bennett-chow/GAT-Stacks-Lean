/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Manifold.SmoothTensorPullbackTopology
import RicciFlow.Geometry.Metric.SmoothMetricCovariantTopology

/-!
# Fixed diffeomorphism pullback of smooth metric spaces

The existing geometric metric pullback is a homeomorphism for the installed
smooth topology. Its tensor realization, inverse and composition are literal.
Arbitrary-filter and parameter statements precede the compact sequence adapters.
-/

noncomputable section
open Set Filter Topology
open DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions
open scoped Manifold ContDiff

namespace DifferentialGeometry.SmoothRiemannianMetric

variable {E F M N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]
  [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℝ, F) ∞ N] [T2Space N]

local instance : CompleteSpace E := FiniteDimensional.complete ℝ E
local instance : CompleteSpace F := FiniteDimensional.complete ℝ F
local instance : IsManifold 𝓘(ℝ, E) 1 M := IsManifold.of_le (n := ∞) (by decide)
local instance : IsManifold 𝓘(ℝ, F) 1 N := IsManifold.of_le (n := ∞) (by decide)

omit [T2Space N] in
/-- The actual metric tensor commutes with the existing geometric pullback. -/
theorem metricTensorField_pullbackMetricCross
    (Φ : M ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, F)⟯ N) (g : SmoothRiemannianMetric 𝓘(ℝ, F) N) :
    metricTensorField (Diffeomorph.pullbackMetricCross g Φ) =
      pullbackTensor02FieldCross Φ (metricTensorField g) := by
  apply DFunLike.ext
  intro x
  apply tensor0SSpace_ext 2 x
  intro v
  simp only [metricTensorField_apply, pullbackTensor02FieldCross_apply,
    Diffeomorph.pullbackMetricCross_inner]

/-- Fixed diffeomorphism pullback is continuous on actual smooth metric spaces. -/
theorem continuous_pullbackMetricCross (Φ : M ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, F)⟯ N) :
    Continuous (fun g : SmoothRiemannianMetric 𝓘(ℝ, F) N =>
      Diffeomorph.pullbackMetricCross g Φ) := by
  apply (continuous_iff_metricTensorField _).mpr
  simpa only [Function.comp_def, SmoothTensorTopology.pullbackCLM_apply,
    metricTensorField_pullbackMetricCross] using
    (SmoothTensorTopology.pullbackCLM Φ).continuous.comp continuous_metricTensorField

/-- The actual pullback and inverse pullback form a homeomorphism of smooth metric spaces. -/
def pullbackHomeomorph (Φ : M ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, F)⟯ N) :
    SmoothRiemannianMetric 𝓘(ℝ, F) N ≃ₜ SmoothRiemannianMetric 𝓘(ℝ, E) M where
  toFun g := Diffeomorph.pullbackMetricCross g Φ
  invFun g := Diffeomorph.pullbackMetricCross g Φ.symm
  left_inv g := by
    dsimp only
    rw [Diffeomorph.pullbackMetricCross_trans, Φ.symm_trans_self,
      Diffeomorph.pullbackMetricCross_refl]
  right_inv g := by
    dsimp only
    rw [Diffeomorph.pullbackMetricCross_trans, Φ.self_trans_symm,
      Diffeomorph.pullbackMetricCross_refl]
  continuous_toFun := continuous_pullbackMetricCross Φ
  continuous_invFun := continuous_pullbackMetricCross Φ.symm

/-- The forward homeomorphism is the pinned metric pullback. -/
@[simp]
theorem pullbackHomeomorph_apply (Φ : M ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, F)⟯ N)
    (g : SmoothRiemannianMetric 𝓘(ℝ, F) N) :
    pullbackHomeomorph Φ g = Diffeomorph.pullbackMetricCross g Φ := rfl

/-- The inverse homeomorphism is actual pullback along the inverse diffeomorphism. -/
@[simp]
theorem pullbackHomeomorph_symm_apply (Φ : M ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, F)⟯ N)
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) :
    (pullbackHomeomorph Φ).symm g = Diffeomorph.pullbackMetricCross g Φ.symm := rfl

/-- Pointwise realization retains the actual differential in both tangent slots. -/
theorem pullbackHomeomorph_inner (Φ : M ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, F)⟯ N)
    (g : SmoothRiemannianMetric 𝓘(ℝ, F) N) (x : M) (v w : TangentSpace 𝓘(ℝ, E) x) :
    (pullbackHomeomorph Φ g).inner x v w =
      g.inner (Φ x) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) Φ x v)
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) Φ x w) :=
  Diffeomorph.pullbackMetricCross_inner g Φ x v w

/-- Pullback by the identity is the identity homeomorphism. -/
@[simp]
theorem pullbackHomeomorph_refl :
    pullbackHomeomorph (_root_.Diffeomorph.refl 𝓘(ℝ, E) M ∞) =
      Homeomorph.refl (SmoothRiemannianMetric 𝓘(ℝ, E) M) := by
  ext g : 1
  exact Diffeomorph.pullbackMetricCross_refl g

/-- Composition of diffeomorphisms gives contravariant composition of metric homeomorphisms. -/
theorem pullbackHomeomorph_trans
    {W Q : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    [TopologicalSpace Q] [ChartedSpace W Q] [IsManifold 𝓘(ℝ, W) ∞ Q] [T2Space Q]
    (Φ : M ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, F)⟯ N) (Ψ : N ≃ₘ⟮𝓘(ℝ, F), 𝓘(ℝ, W)⟯ Q) :
    pullbackHomeomorph (Φ.trans Ψ) =
      (pullbackHomeomorph Ψ).trans (pullbackHomeomorph Φ) := by
  ext g : 1
  exact (Diffeomorph.pullbackMetricCross_trans g Φ Ψ).symm

/-- Actual metric-family continuity is equivalent before and after fixed pullback. -/
theorem continuous_pullback_iff (Φ : M ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, F)⟯ N)
    {P : Type*} [TopologicalSpace P] (g : P → SmoothRiemannianMetric 𝓘(ℝ, F) N) :
    Continuous (fun p => Diffeomorph.pullbackMetricCross (g p) Φ) ↔ Continuous g := by
  constructor
  · intro h
    simpa only [Function.comp_def, ← pullbackHomeomorph_apply,
      Homeomorph.symm_apply_apply] using (pullbackHomeomorph Φ).symm.continuous.comp h
  · exact fun h => (continuous_pullbackMetricCross Φ).comp h

/-- Arbitrary-filter metric convergence is equivalent before and after fixed pullback. -/
theorem tendsto_pullback_iff (Φ : M ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, F)⟯ N)
    {P : Type*} (g : P → SmoothRiemannianMetric 𝓘(ℝ, F) N) (l : Filter P)
    (h : SmoothRiemannianMetric 𝓘(ℝ, F) N) :
    Tendsto (fun p => Diffeomorph.pullbackMetricCross (g p) Φ) l
      (𝓝 (Diffeomorph.pullbackMetricCross h Φ)) ↔ Tendsto g l (𝓝 h) := by
  constructor
  · intro hg
    simpa only [Function.comp_def, ← pullbackHomeomorph_apply,
      Homeomorph.symm_apply_apply] using
      ((pullbackHomeomorph Φ).symm.continuous.tendsto
        (Diffeomorph.pullbackMetricCross h Φ)).comp hg
  · exact fun hg => ((continuous_pullbackMetricCross Φ).tendsto h).comp hg

variable [CompactSpace M] [CompactSpace N]

/-- The pinned all-compact-set metric sequence predicate is preserved by actual pullback. -/
theorem metricCInfConvergenceOnCompacts_pullback_iff
    (R : SmoothRiemannianMetric 𝓘(ℝ, F) N) (Φ : M ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, F)⟯ N)
    (g : ℕ → SmoothRiemannianMetric 𝓘(ℝ, F) N)
    (h : SmoothRiemannianMetric 𝓘(ℝ, F) N) :
    CheegerGromovCompactness.MetricCInfConvergenceOnCompacts
      (fun n => Diffeomorph.pullbackMetricCross (g n) Φ)
      (Diffeomorph.pullbackMetricCross h Φ) (Diffeomorph.pullbackMetricCross R Φ) ↔
        CheegerGromovCompactness.MetricCInfConvergenceOnCompacts g h R := by
  rw [← tendsto_iff_metricCInfConvergenceOnCompacts,
    ← tendsto_iff_metricCInfConvergenceOnCompacts, tendsto_pullback_iff]

/-- The pinned whole-base metric sequence predicate is preserved by actual pullback. -/
theorem metricCInfConvergenceOn_pullback_iff
    (R : SmoothRiemannianMetric 𝓘(ℝ, F) N) (Φ : M ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, F)⟯ N)
    (g : ℕ → SmoothRiemannianMetric 𝓘(ℝ, F) N)
    (h : SmoothRiemannianMetric 𝓘(ℝ, F) N) :
    CheegerGromovCompactness.MetricCInfConvergenceOn Set.univ
      (fun n => Diffeomorph.pullbackMetricCross (g n) Φ)
      (Diffeomorph.pullbackMetricCross h Φ) (Diffeomorph.pullbackMetricCross R Φ) ↔
        CheegerGromovCompactness.MetricCInfConvergenceOn Set.univ g h R := by
  rw [← tendsto_iff_metricCInfConvergenceOn,
    ← tendsto_iff_metricCInfConvergenceOn, tendsto_pullback_iff]

end DifferentialGeometry.SmoothRiemannianMetric
