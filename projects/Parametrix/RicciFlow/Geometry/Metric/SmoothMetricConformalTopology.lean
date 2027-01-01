/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.SmoothMetricPullbackTopology
import RicciFlow.Geometry.Manifold.SmoothMapPullback
import RicciFlow.Geometry.Manifold.SmoothTensorWeights
import DifferentialGeometry.Geometry.Metric.Conformal.Basic
import DifferentialGeometry.Geometry.Metric.Conformal.OfContDiff

/-!
# The actual conformal action on smooth metric spaces

The actual action is jointly continuous in a smooth exponent and a smooth
metric. Fixed exponents act by homeomorphisms, with inverse exponent -u. Both
pinned metric producers agree, and actual fixed pullback respects the action.
-/

noncomputable section
open Set Filter Topology
open DifferentialGeometry.Tensor0SBundle
open scoped Manifold ContDiff

namespace DifferentialGeometry

section Algebra
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- The pinned bundled and unbundled conformal metric constructions agree. -/
theorem conformalMetric_eq_conformalMetricOfContDiff
    (g : SmoothRiemannianMetric I M) (u : C^∞⟮I, M; ℝ⟯) :
    conformalMetric g u = Geometry.Metric.conformalMetricOfContDiff g u u.contMDiff := by
  apply SmoothRiemannianMetric.ext_inner
  intro x v w
  rfl

end Algebra

namespace SmoothRiemannianMetric

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M]

/-- The actual positive smooth scalar factor of a conformal metric change. -/
def conformalFactor (u : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) : C^∞⟮𝓘(ℝ, E), M; ℝ⟯ :=
  ⟨fun x => Real.exp (2 * u x),
    Real.contDiff_exp.contMDiff.comp (contMDiff_const.mul u.contMDiff)⟩

/-- The conformal factor has the metric convention exp(2u). -/
@[simp]
theorem conformalFactor_apply (u : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) (x : M) :
    conformalFactor u x = Real.exp (2 * u x) := rfl

/-- Every real smooth exponent gives a strictly positive conformal factor. -/
theorem conformalFactor_pos (u : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) (x : M) :
    0 < conformalFactor u x := Real.exp_pos _

variable [FiniteDimensional ℝ E]

/-- The actual smooth conformal factor depends continuously on its smooth exponent. -/
theorem continuous_conformalFactor :
    Continuous (conformalFactor (E := E) (M := M)) := by
  let F : C^∞⟮𝓘(ℝ), ℝ; ℝ⟯ :=
    ⟨fun t => Real.exp (2 * t),
      Real.contDiff_exp.contMDiff.comp (contMDiff_const.mul contMDiff_id)⟩
  exact SmoothMapTopology.continuous_postcomp F

section Metrics
variable [IsManifold 𝓘(ℝ, E) ∞ M]

/-- The actual tensor of a conformal metric is weighted by its actual smooth factor. -/
theorem metricTensorField_conformalMetric
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (u : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) :
    metricTensorField (conformalMetric g u) =
      SmoothTensorTopology.weight (conformalFactor u) (metricTensorField g) := by
  apply DFunLike.ext
  intro x
  apply tensor0SSpace_ext 2 x
  intro v
  simp only [metricTensorField_apply, conformalMetric_inner,
    SmoothTensorTopology.weight_apply, Tensor0SSpace.smul_apply, conformalFactor_apply,
    smul_eq_mul]

/-- The actual conformal metric depends jointly continuously on its exponent and metric. -/
theorem continuous_conformalMetric :
    Continuous (fun q : C^∞⟮𝓘(ℝ, E), M; ℝ⟯ × SmoothRiemannianMetric 𝓘(ℝ, E) M =>
      conformalMetric q.2 q.1) := by
  apply (continuous_iff_metricTensorField _).mpr
  simpa only [metricTensorField_conformalMetric, Function.comp_def] using
    SmoothTensorTopology.continuous_weight_of_continuous
      (continuous_conformalFactor.comp continuous_fst)
      (continuous_metricTensorField.comp continuous_snd)

/-- Joint continuity also holds for the pinned producer with an explicit smoothness proof. -/
theorem continuous_conformalMetricOfContDiff :
    Continuous (fun q : C^∞⟮𝓘(ℝ, E), M; ℝ⟯ × SmoothRiemannianMetric 𝓘(ℝ, E) M =>
      Geometry.Metric.conformalMetricOfContDiff q.2 q.1 q.1.contMDiff) := by
  simpa only [← conformalMetric_eq_conformalMetricOfContDiff] using
    (continuous_conformalMetric (E := E) (M := M))

/-- Independent continuous exponent and metric families give a continuous conformal family. -/
theorem continuous_conformalMetric_of_continuous {P : Type*} [TopologicalSpace P]
    {u : P → C^∞⟮𝓘(ℝ, E), M; ℝ⟯} {g : P → SmoothRiemannianMetric 𝓘(ℝ, E) M}
    (hu : Continuous u) (hg : Continuous g) :
    Continuous (fun p => conformalMetric (g p) (u p)) :=
  continuous_conformalMetric.comp (hu.prodMk hg)

/-- Simultaneously converging exponents and metrics converge after actual conformal change. -/
theorem tendsto_conformalMetric {P : Type*} {l : Filter P}
    {u : P → C^∞⟮𝓘(ℝ, E), M; ℝ⟯} {v : C^∞⟮𝓘(ℝ, E), M; ℝ⟯}
    {g : P → SmoothRiemannianMetric 𝓘(ℝ, E) M} {h : SmoothRiemannianMetric 𝓘(ℝ, E) M}
    (hu : Tendsto u l (𝓝 v)) (hg : Tendsto g l (𝓝 h)) :
    Tendsto (fun p => conformalMetric (g p) (u p)) l (𝓝 (conformalMetric h v)) :=
  continuous_conformalMetric.continuousAt.tendsto.comp (hu.prodMk_nhds hg)

/-- Fixed smooth conformal change is a homeomorphism of the actual space of metrics. -/
def conformalHomeomorph (u : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) :
    SmoothRiemannianMetric 𝓘(ℝ, E) M ≃ₜ SmoothRiemannianMetric 𝓘(ℝ, E) M where
  toFun g := conformalMetric g u
  invFun g := conformalMetric g (-u)
  left_inv g := conformalMetric_neg g u
  right_inv g := by simpa only [neg_neg] using conformalMetric_neg g (-u)
  continuous_toFun := continuous_conformalMetric.comp (continuous_const.prodMk continuous_id)
  continuous_invFun := continuous_conformalMetric.comp (continuous_const.prodMk continuous_id)

/-- The homeomorphism is the pinned bundled conformal metric construction. -/
@[simp]
theorem conformalHomeomorph_apply (u : C^∞⟮𝓘(ℝ, E), M; ℝ⟯)
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) :
    conformalHomeomorph u g = conformalMetric g u := rfl

/-- The inverse homeomorphism is actual conformal change by the negative function. -/
@[simp]
theorem conformalHomeomorph_symm_apply (u : C^∞⟮𝓘(ℝ, E), M; ℝ⟯)
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) :
    (conformalHomeomorph u).symm g = conformalMetric g (-u) := rfl

/-- The zero exponent acts by the identity homeomorphism. -/
@[simp]
theorem conformalHomeomorph_zero :
    conformalHomeomorph (0 : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) =
      Homeomorph.refl (SmoothRiemannianMetric 𝓘(ℝ, E) M) := by
  ext g : 1
  exact conformalMetric_zero g

/-- Adding smooth exponents composes the actual conformal homeomorphisms. -/
theorem conformalHomeomorph_add (u v : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) :
    conformalHomeomorph (u + v) = (conformalHomeomorph u).trans (conformalHomeomorph v) := by
  ext g : 1
  exact conformalMetric_add g u v

/-- Fixed conformal change preserves and detects arbitrary parameter continuity. -/
theorem continuous_conformal_iff (u : C^∞⟮𝓘(ℝ, E), M; ℝ⟯)
    {P : Type*} [TopologicalSpace P] (g : P → SmoothRiemannianMetric 𝓘(ℝ, E) M) :
    Continuous (fun p => conformalMetric (g p) u) ↔ Continuous g := by
  constructor
  · intro h
    simpa only [Function.comp_def, ← conformalHomeomorph_apply,
      Homeomorph.symm_apply_apply] using (conformalHomeomorph u).symm.continuous.comp h
  · exact fun h => (conformalHomeomorph u).continuous.comp h

/-- Fixed conformal change preserves and detects convergence along every filter. -/
theorem tendsto_conformal_iff (u : C^∞⟮𝓘(ℝ, E), M; ℝ⟯)
    {P : Type*} (g : P → SmoothRiemannianMetric 𝓘(ℝ, E) M) (l : Filter P)
    (h : SmoothRiemannianMetric 𝓘(ℝ, E) M) :
    Tendsto (fun p => conformalMetric (g p) u) l (𝓝 (conformalMetric h u)) ↔
      Tendsto g l (𝓝 h) := by
  constructor
  · intro hg
    simpa only [Function.comp_def, ← conformalHomeomorph_apply,
      Homeomorph.symm_apply_apply] using
      ((conformalHomeomorph u).symm.continuous.tendsto (conformalMetric h u)).comp hg
  · exact fun hg => ((conformalHomeomorph u).continuous.tendsto h).comp hg

end Metrics

section Pullback
variable [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]
  {F N : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] [TopologicalSpace N] [ChartedSpace F N]
  [IsManifold 𝓘(ℝ, F) ∞ N]

local instance : CompleteSpace E := FiniteDimensional.complete ℝ E
local instance : CompleteSpace F := FiniteDimensional.complete ℝ F
local instance : IsManifold 𝓘(ℝ, E) 1 M := IsManifold.of_le (n := ∞) (by decide)
local instance : IsManifold 𝓘(ℝ, F) 1 N := IsManifold.of_le (n := ∞) (by decide)

/-- Actual metric pullback commutes with conformal change and scalar precomposition. -/
theorem pullback_conformalMetric (Φ : M ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, F)⟯ N)
    (g : SmoothRiemannianMetric 𝓘(ℝ, F) N) (u : C^∞⟮𝓘(ℝ, F), N; ℝ⟯) :
    Diffeomorph.pullbackMetricCross (conformalMetric g u) Φ =
      conformalMetric (Diffeomorph.pullbackMetricCross g Φ)
        (SmoothMapTopology.pullbackCLM Φ.toContMDiffMap u) := by
  apply ext_inner
  intro x v w
  simp only [Diffeomorph.pullbackMetricCross_inner, conformalMetric_inner]
  rfl

end Pullback
end SmoothRiemannianMetric
end DifferentialGeometry
