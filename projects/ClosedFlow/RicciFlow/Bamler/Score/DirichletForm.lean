/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Score.FisherEndomorphism
/-! # The actual initial Dirichlet form of canonical heat scores

Conditional on one supplied evolving heat kernel. The form and its raised
endomorphism are defined by the actual initial gradient expectation.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Bundle Set Filter MeasureTheory Manifold
open scoped Topology Manifold ContDiff BigOperators
open DifferentialGeometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Tensor.Coordinates DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Integral.Measure
open RicciFlow.Analysis.Heat.Evolving
namespace RicciFlow.Bamler.Score
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
variable {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s t : ℝ}
  (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
  (has : a ≤ s) (hst : s < t) (htb : t ≤ b)
include hK has hst htb
/-- Actual gradients of canonical heat-score functions depend linearly on the frozen tangent. -/
def canonicalHeatScoreGradientMap (x : M) {r : ℝ} (hr : r ∈ Icc s t) (y : M) :
    TangentSpace I x →ₗ[ℝ] TangentSpace I y where
  toFun v := gradientFun (g r) (canonicalHeatScore g K s t x v r) y
  map_add' v w := by
    rw [canonicalHeatScore_add hK has hst htb x v w hr]
    exact gradientFun_add (g r)
      ((canonicalHeatScore_slice_contMDiff hK has hst htb x v hr).mdifferentiable (by simp) y)
      ((canonicalHeatScore_slice_contMDiff hK has hst htb x w hr).mdifferentiable (by simp) y)
  map_smul' c v := by
    rw [canonicalHeatScore_smul]
    exact gradientFun_const_smul (g r) c
      ((canonicalHeatScore_slice_contMDiff hK has hst htb x v hr).mdifferentiable (by simp) y)

omit [I.Boundaryless] in
/-- The canonical linear map evaluates to the actual spatial gradient at that time. -/
@[simp] theorem canonicalHeatScoreGradientMap_apply (x : M) {r : ℝ}
    (hr : r ∈ Icc s t) (y : M) (v : TangentSpace I x) :
    canonicalHeatScoreGradientMap hK has hst htb x hr y v =
      gradientFun (g r) (canonicalHeatScore g K s t x v r) y := rfl

omit [I.Boundaryless] in
private theorem gram_add_left (x : M) (u v w : TangentSpace I x)
    {r : ℝ} (hr : r ∈ Icc s t) (y : M) :
    canonicalHeatScoreGram g K s t x (u + v) w r y =
      canonicalHeatScoreGram g K s t x u w r y + canonicalHeatScoreGram g K s t x v w r y := by
  change (g r).inner y (canonicalHeatScoreGradientMap hK has hst htb x hr y (u + v))
    (canonicalHeatScoreGradientMap hK has hst htb x hr y w) = _
  rw [map_add, map_add, add_apply]
  rfl

omit [I.Boundaryless] in
private theorem gram_smul_left (x : M) (v w : TangentSpace I x)
    {r : ℝ} (hr : r ∈ Icc s t) (y : M) (c : ℝ) :
    canonicalHeatScoreGram g K s t x (c • v) w r y =
      c * canonicalHeatScoreGram g K s t x v w r y := by
  change (g r).inner y (canonicalHeatScoreGradientMap hK has hst htb x hr y (c • v))
    (canonicalHeatScoreGradientMap hK has hst htb x hr y w) = _
  rw [map_smul, map_smul, smul_apply, smul_eq_mul]
  rfl

omit hK has hst htb [I.Boundaryless] in
private theorem gram_symm (g : ℝ → SmoothRiemannianMetric I M) (K : KernelFunction M)
    (s t : ℝ) (x : M) (v w : TangentSpace I x) (r : ℝ) (y : M) :
    canonicalHeatScoreGram g K s t x v w r y = canonicalHeatScoreGram g K s t x w v r y :=
  (g r).symm y _ _

include hg
/-- Actual initial Dirichlet form of the scaled frozen scores, using the same kernel. -/
def canonicalHeatScoreDirichletForm (x : M) : LinearMap.BilinForm ℝ (TangentSpace I x) where
  toFun v := {
    toFun w := ∫ y, canonicalHeatScoreGram g K s t x v w s y ∂conjugateKernelMeasure g K t x s
    map_add' u w := by
      have he (y : M) : canonicalHeatScoreGram g K s t x v (u + w) s y =
          canonicalHeatScoreGram g K s t x v u s y +
            canonicalHeatScoreGram g K s t x v w s y := by
        rw [gram_symm g K s t x v (u + w),
          gram_add_left hK has hst htb x u w v ⟨le_rfl, hst.le⟩,
          gram_symm g K s t x u v, gram_symm g K s t x w v]
      simp_rw [he]
      exact integral_add
        (integrable_canonicalHeatScoreGram hK hg has hst htb x v u ⟨le_rfl, hst.le⟩)
        (integrable_canonicalHeatScoreGram hK hg has hst htb x v w ⟨le_rfl, hst.le⟩)
    map_smul' c w := by
      simp only [RingHom.id_apply, smul_eq_mul]
      have he (y : M) : canonicalHeatScoreGram g K s t x v (c • w) s y =
          c * canonicalHeatScoreGram g K s t x v w s y := by
        rw [gram_symm g K s t x v (c • w),
          gram_smul_left hK has hst htb x w v ⟨le_rfl, hst.le⟩, gram_symm g K s t x w v]
      simp_rw [he]
      exact integral_const_mul _ _ }
  map_add' u v := by
    ext w
    change (∫ y, canonicalHeatScoreGram g K s t x (u + v) w s y
      ∂conjugateKernelMeasure g K t x s) = _
    simp_rw [gram_add_left hK has hst htb x u v w ⟨le_rfl, hst.le⟩]
    exact integral_add (integrable_canonicalHeatScoreGram hK hg has hst htb x u w ⟨le_rfl, hst.le⟩)
      (integrable_canonicalHeatScoreGram hK hg has hst htb x v w ⟨le_rfl, hst.le⟩)
  map_smul' c v := by
    ext w
    change (∫ y, canonicalHeatScoreGram g K s t x (c • v) w s y
      ∂conjugateKernelMeasure g K t x s) = c * _
    simp_rw [gram_smul_left hK has hst htb x v w ⟨le_rfl, hst.le⟩]
    exact integral_const_mul _ _

/-- The form is the actual initial gradient-pairing expectation. -/
@[simp] theorem canonicalHeatScoreDirichletForm_apply (x : M) (v w : TangentSpace I x) :
    canonicalHeatScoreDirichletForm hK hg has hst htb x v w =
      ∫ y, canonicalHeatScoreGram g K s t x v w s y ∂conjugateKernelMeasure g K t x s := rfl

/-- Symmetry of the actual initial Dirichlet form. -/
theorem canonicalHeatScoreDirichletForm_symm (x : M) (v w : TangentSpace I x) :
    canonicalHeatScoreDirichletForm hK hg has hst htb x v w =
      canonicalHeatScoreDirichletForm hK hg has hst htb x w v := by
  simp only [canonicalHeatScoreDirichletForm_apply]
  exact integral_congr_ae (Eventually.of_forall (gram_symm g K s t x v w s))

/-- Nonnegativity uses the actual initial gradient, with no curvature sign. -/
theorem canonicalHeatScoreDirichletForm_nonneg (x : M) (v : TangentSpace I x) :
    0 ≤ canonicalHeatScoreDirichletForm hK hg has hst htb x v v :=
  integral_nonneg (fun _ => metric_inner_self_nonneg _ _ _)

/-- The metric-raised actual initial Dirichlet form on the frozen full tangent space. -/
def canonicalHeatScoreDirichletEndomorphism (x : M) : TangentSpace I x →ₗ[ℝ] TangentSpace I x :=
  (metricFlatEquiv (g t) x).symm.toLinearMap.comp
    (canonicalHeatScoreDirichletForm hK hg has hst htb x)

/-- Pairing recovers the actual initial Dirichlet form, without an arbitrary witness. -/
theorem canonicalHeatScoreDirichletEndomorphism_pairing (x : M) (v w : TangentSpace I x) :
    (g t).inner x v (canonicalHeatScoreDirichletEndomorphism hK hg has hst htb x w) =
      canonicalHeatScoreDirichletForm hK hg has hst htb x v w := by
  rw [(g t).symm]
  change metricFlatEquiv (g t) x ((metricFlatEquiv (g t) x).symm
    (canonicalHeatScoreDirichletForm hK hg has hst htb x w)) v = _
  rw [LinearEquiv.apply_symm_apply, canonicalHeatScoreDirichletForm_symm hK hg has hst htb]
end RicciFlow.Bamler.Score
