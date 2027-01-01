/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Fields.HarmonicGradient
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Approximation.NormalRotation
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Strain.Stability
import DifferentialGeometry.Geometry.Metric.TensorInner.Estimates.TensorProductNorm

/-! # Bounded deformation tensor of a harmonic angular correction -/

noncomputable section
open Bundle Manifold Set Filter
open scoped Topology Manifold ContDiff InnerProductSpace
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.PDE.DeTurck DifferentialGeometry.CheegerGromovCompactness BryantLaw

namespace BryantBlueprint

local notation "I₄" => 𝓘(ℝ, Euc 4)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (Euc 4) M]
  [IsManifold I₄ ∞ M] [T3Space M] {g : SmoothRiemannianMetric I₄ M} {f : C^∞⟮I₄, M; ℝ⟯}
local notation "Field" => Tensor0SField (𝕜 := ℝ) (E := Euc 4) (H := Euc 4) (I := I₄) (M := M) ∞
local notation "Vec" => Cₛ^∞⟮I₄; Euc 4, (TangentSpace I₄ : M → Type _)⟯
local notation "L∞" => comap (norm : Euc 4 → ℝ) atTop

/-- The genuine smooth deformation tensor of a vector field. -/
def vectorStrainField (g : SmoothRiemannianMetric I₄ M) (W : Vec) : Field 2 :=
  let D := metricNabla0S g (metricDualOneForm g W)
  D + transposeTwo D

theorem vectorStrainField_realizes (W : Vec) (y : M) (v w : TangentSpace I₄ y) :
    vectorStrainField g W y (vec2 (I := I₄) v w) = lieDerivMetric g W y v w := by
  let D := metricNabla0S g (metricDualOneForm g W)
  change (D y + transposeTwo D y) (vec2 (I := I₄) v w) = _
  rw [Tensor0SSpace.add_apply, transposeTwo_apply, lieDerivMetric_eq_symm_metricNabla]

theorem vectorStrainField_norm_le (W : Vec) (y : M) :
    tensorSquare g (vectorStrainField g W) y ≤
      4 * tensorSquare g (metricNabla0S g (metricDualOneForm g W)) y := by
  let D := metricNabla0S g (metricDualOneForm g W)
  let b := smoothOrthoFrameBasis g y
  have hb : ∀ i j, g.inner y (b i) (b j) = if i = j then 1 else 0 := by
    simpa only [b, smoothOrthoFrameBasis_apply] using smoothOrthoFrame_orthonormal_at_center g y
  have ht : normSq0S g y 2 (transposeTwo D y) = normSq0S g y 2 (D y) :=
    normSq0S_domDomCongr g y b (metricInverseInBasis_of_orthonormal g b hb) (Equiv.swap 0 1) (D y)
  have h := normSq0S_add_le g y 2 (D y) (transposeTwo D y)
  rw [ht] at h
  change normSq0S g y 2 (D y + transposeTwo D y) ≤ 4 * normSq0S g y 2 (D y)
  linarith only [h]

omit [T3Space M] in
/-- Intrinsic bounded distance to a rotation of the uniformly round levels
implies square-root growth of the field itself. -/
theorem NormalEndChart.rotation_field_growth (C : NormalEndChart g f) (h : C.UniformRoundLimit)
    (K : Euc 4 →L[ℝ] Euc 4) (hK : ∀ z, ⟪z, K z⟫_ℝ = 0) (W : Vec) {B : ℝ}
    (hW : ∀ᶠ x in L∞, C.gram x (C.chartField W x - K x) (C.chartField W x - K x) ≤ B ^ 2) :
    ∃ J ≥ 0, ∃ t : ℝ, ∀ y, t ≤ f y → g.inner y (W y) (W y) ≤ J * f y := by
  let J := 2 * (B ^ 2 + 8*‖K‖^2)
  have hJ : 0 ≤ J := by dsimp [J]; positivity
  refine ⟨J, hJ, C.high_potential_of_eventually_chart ?_⟩
  have ht : Tendsto (norm : Euc 4 → ℝ) L∞ atTop := tendsto_comap
  filter_upwards [ht.eventually_ge_atTop 1, C.eventually_source, hW, h.rotation_length_sq K hK]
    with x hx hs hd hv
  let y := C.chart x
  let D := mfderiv I₄ I₄ C.chart x
  let v := D (K x)
  let d := D (C.chartField W x - K x)
  have hdec : W y = d + v := by
    change W (C.chart x) = D (C.chartField W x - K x) + D (K x)
    calc W (C.chart x) = D (C.chartField W x) := (C.chartField_push W hs).symm
         _ = (D (C.chartField W x) - D (K x)) + D (K x) := (sub_add_cancel _ _).symm
         _ = _ := congrArg (fun z => z + D (K x)) (D.map_sub (C.chartField W x) (K x)).symm
  change g.inner y d d ≤ B ^ 2 at hd
  change g.inner y v v ≤ 8*‖K‖^2*‖x‖ at hv
  have hcross : 2*g.inner y d v ≤ g.inner y d d + g.inner y v v := by
    have hnon := metric_inner_self_nonneg g y (d-v)
    simp only [map_sub, sub_apply] at hnon
    rw [g.symm y v d] at hnon
    linarith only [hnon]
  change g.inner y (W y) (W y) ≤ J * f (C.chart x)
  rw [hdec, C.potential_eq x hs]
  simp only [map_add, add_apply, g.symm y v d]
  dsimp only [J]
  nlinarith only [hd, hv, hcross, mul_le_mul_of_nonneg_left hx (sq_nonneg B)]

/-- Bounded strain for a harmonic field follows from intrinsic closeness to
the rotation, scaled curvature, and round levels. It requires no derivative of
the error in the original approximate field. -/
theorem NormalEndChart.harmonic_rotation_strain_bounded (C : NormalEndChart g f)
    (hs : PositiveSolitonChart g f) (hc : C.ScaledCurvatureEstimates) (hr : C.UniformRoundLimit)
    (K : Euc 4 →L[ℝ] Euc 4) (hK : ∀ z, ⟪z, K z⟫_ℝ = 0) (W : Vec)
    (heq : ∀ x, weightedVectorLaplacian g (-f) W x = 0) {B : ℝ}
    (hW : ∀ᶠ x in L∞, C.gram x (C.chartField W x - K x) (C.chartField W x - K x) ≤ B ^ 2) :
    ∃ J ≥ 0, ∀ᶠ z in L∞, normSq0S g (C.chart z) 2 (vectorStrainField g W (C.chart z)) ≤ J := by
  obtain ⟨J, hJ, t, ht⟩ := C.rotation_field_growth hr K hK W hW
  obtain ⟨L, hL, t', hg⟩ := C.harmonic_vector_gradient_bounded hs hc W heq hJ ht
  refine ⟨4*L, by positivity, ?_⟩
  have hT : Tendsto (norm : Euc 4 → ℝ) L∞ atTop := tendsto_comap
  filter_upwards [hT.eventually_ge_atTop t', C.eventually_source] with z hz hs
  have hf : t' ≤ f (C.chart z) := C.potential_eq z hs ▸ hz
  exact (vectorStrainField_norm_le W _).trans (mul_le_mul_of_nonneg_left (hg _ hf) (by norm_num))

end BryantBlueprint
