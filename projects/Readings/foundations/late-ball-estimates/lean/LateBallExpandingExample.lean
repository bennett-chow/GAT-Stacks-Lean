/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import DifferentialGeometry.Geometry.Curvature.DimensionThree.RicciReaction
import DifferentialGeometry.Geometry.Curvature.Riemann.SectionalCurvature
import DifferentialGeometry.Geometry.Curvature.Naturality.Pullback.LocalCross
import DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.MetricComparison
import DifferentialGeometry.Geometry.Curvature.SectionalRicciBound
import DifferentialGeometry.Geometry.Curvature.Metric.Scaling
import DifferentialGeometry.Geometry.Metric.Comparison.DistanceScaling
import DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Scaling
import DifferentialGeometry.Geometry.Operator.Laplacian.Rough

/-! # The expanding Einstein defect and its directional evaluations -/

noncomputable section

open Set Bundle Manifold
open scoped Manifold ContDiff

namespace DifferentialGeometry.PDE.RicciFlow.LateBall

open Geometry.Curvature Geometry.Connection Geometry.Riemannian Tensor0SBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

private local instance : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by decide)

/-- The Hilbert–Schmidt norm of the tensor 2t Ric + g. -/
def einsteinDefectNorm (g : SmoothRiemannianMetric I M) (t : ℝ) (x : M) : ℝ :=
  Real.sqrt (normSq0S g x 2 ((2 * t) • metricRicciAt g x + metricTensorField g x))

/-- Hilbert–Schmidt control bounds the value on every diagonal, with the
square of the actual length of the tangent vector. -/
theorem abs_einstein_defect_diagonal_le (g : SmoothRiemannianMetric I M) (t : ℝ)
    (x : M) (v : TangentSpace I x) :
    |2 * t * metricRicciAt g x (vec2 v v) + g.inner x v v| ≤
      einsteinDefectNorm g t x * g.inner x v v := by
  obtain ⟨e, he⟩ := exists_orthonormal_basis g x
  have hp := abs_apply_le_sqrt_normSq0S g x 2 e he
    ((2 * t) • metricRicciAt g x + metricTensorField g x) (vec2 v v)
  have hv : vec2 v v = fun _ : Fin 2 => v := by funext j; fin_cases j <;> rfl
  change |2 * t * metricRicciAt g x (vec2 v v) + metricTensorField g x (vec2 v v)| ≤
    einsteinDefectNorm g t x * _ at hp
  rw [metricTensorField_apply, hv] at hp
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    Real.sq_sqrt (metric_inner_self_nonneg g x v)] at hp
  simpa only [hv] using hp

variable [T2Space M] [I.Boundaryless]

/-- A three-frame converts the same tensor defect into a quantitative
sectional-curvature estimate on its first two directions. -/
theorem sectional_curvature_of_einstein_defect
    (g : SmoothRiemannianMetric I M) (x : M) (t : ℝ)
    (e : Module.Basis (Fin 3) ℝ (TangentSpace I x))
    (he : ∀ i j, g.inner x (e i) (e j) = if i = j then 1 else 0) :
    |4 * t * sectionalCurvature g x (e 0) (e 1) + 1| ≤ 3 * einsteinDefectNorm g t x := by
  have hdim : Module.finrank ℝ (TangentSpace I x) = 3 := by
    simpa using Module.finrank_eq_card_basis e
  have hsc := metricScalarAt_eq_orthonormal_trace g x e he
  rw [Fin.sum_univ_three] at hsc
  have hR : metricRm04StandardAt g x (e 0) (e 1) (e 1) (e 0) =
      ricciTensor g x (e 1) (e 1) + ricciTensor g x (e 0) (e 0) - metricScalarAt g x / 2 := by
    rw [metricRm04StdAt_eq_ricci3 g x hdim]
    simp [he, metricRicciAt_apply_eq_ricciTensor, sub_eq_add_neg]
  have hsect : sectionalCurvature g x (e 0) (e 1) =
      metricRm04StandardAt g x (e 0) (e 1) (e 1) (e 0) := by
    rw [sectionalCurvature_eq_metricRm04StandardAt_div]
    simp [he]
  have heval (i : Fin 3) :
      |2 * t * ricciTensor g x (e i) (e i) + 1| ≤ einsteinDefectNorm g t x := by
    simpa only [metricRicciAt_apply_eq_ricciTensor, he, ite_true, mul_one]
      using abs_einstein_defect_diagonal_le g t x (e i)
  rw [hsect, hR, hsc]
  obtain ⟨h₀, h₀'⟩ := abs_le.mp (heval 0)
  obtain ⟨h₁, h₁'⟩ := abs_le.mp (heval 1)
  obtain ⟨h₂, h₂'⟩ := abs_le.mp (heval 2)
  rw [abs_le]
  constructor <;> linarith

end DifferentialGeometry.PDE.RicciFlow.LateBall

end

/-! # A hyperbolic slice under homothetic Ricci flow -/

noncomputable section

open Set Bundle Manifold
open scoped Manifold ContDiff ENNReal

namespace DifferentialGeometry.PDE.RicciFlow.LateBall

open Geometry.Curvature Geometry.Connection Geometry.Riemannian Tensor0SBundle
open Geometry.Riemannian.BonnetMyers Integral.Connection Geometry.Operator

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

private local instance : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by decide)

/-- Curvature −1 determines the covariant Ricci tensor at the point.
The sectional hypothesis is written with the Gram determinant cleared. -/
theorem ricci_of_hyperbolic_three_slice (h : SmoothRiemannianMetric I M)
    (x : M) (dim : Module.finrank ℝ E = 3)
    (sec : ∀ v w : TangentSpace I x, metricRm04StandardAt h x v w w v =
      -(h.inner x v v * h.inner x w w - h.inner x v w ^ 2)) :
    metricRicciAt h x = (-2 : ℝ) • metricTensorField h x := by
  let : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  have hdiag (v : TangentSpace I x) : ricciTensor h x v v = -2 * h.inner x v v := by
    rcases eq_or_ne v 0 with rfl | hv
    · simp
    obtain ⟨e, he, hperp⟩ := exists_perp_pos h x v (h.pos x v hv)
    rw [← ricci_eq_sum_perp h x v (h.pos x v hv) e he hperp]
    have hterm (i) :
        h.inner x (riemannOp (LeviCivita h) x (e i) v v) (e i) = -h.inner x v v := by
      rw [h.symm, ← rm04_eq_inner_riem, sec, hperp, he]
      simp
    simp only [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, dim]
    norm_num
  have hpair (v w : TangentSpace I x) : ricciTensor h x v w = -2 * h.inner x v w := by
    have hsum := hdiag (v + w)
    simp only [map_add, add_apply, ricciTensor_symm h x w v, h.symm x w v] at hsum
    linarith [hdiag v, hdiag w]
  ext v
  have hv : v = vec2 (v 0) (v 1) := by funext j; fin_cases j <;> rfl
  conv_lhs => rw [hv, metricRicciAt_apply_eq_ricciTensor, hpair]
  change _ = (-2 : ℝ) * metricTensorField h x v
  rw [metricTensorField_apply]

/-- For the actual rescaled metric on any hyperbolic three-manifold, the
metric ODE is the Ricci equation and the Einstein defect is exactly √3/(1+4t). -/
theorem hyperbolic_expansion_and_defect (h : SmoothRiemannianMetric I M)
    (x : M) (dim : Module.finrank ℝ E = 3) {t : ℝ} (ht : 0 ≤ t)
    (sec : ∀ v w : TangentSpace I x, metricRm04StandardAt h x v w w v =
      -(h.inner x v v * h.inner x w w - h.inner x v w ^ 2)) :
    let g := scaleMetric (1 + 4 * t) (by positivity) h
    (∀ v w : TangentSpace I x, HasDerivAt (fun s : ℝ => (1 + 4 * s) * h.inner x v w)
      (-2 * metricRicciAt g x (vec2 v w)) t) ∧
      einsteinDefectNorm g t x = Real.sqrt 3 / (1 + 4 * t) := by
  let c := 1 + 4 * t
  have hc : 0 < c := by dsimp [c]; positivity
  let g := scaleMetric c hc h
  have hRic : metricRicciAt g x = (-2 : ℝ) • metricTensorField h x :=
    (metricRicciAt_scaleMetric c hc h x).trans (ricci_of_hyperbolic_three_slice h x dim sec)
  have hgt : metricTensorField g x = c • metricTensorField h x := by
    ext v
    simp [g, metricTensorField_apply, scaleMetric_inner, smul_eq_mul]
  have hd : (2 * t) • metricRicciAt g x + metricTensorField g x = metricTensorField h x := by
    rw [hRic, hgt, smul_smul, ← add_smul, show 2 * t * -2 + c = 1 by dsimp [c]; ring, one_smul]
  have hnorm : normSq0S h x 2 (metricTensorField h x) = 3 := by
    obtain ⟨e, he⟩ := exists_orthonormal_basis h x
    have hinv := metricInverseInBasis_of_orthonormal h e he
    have hfield : metricTensorField h x = metricTensor0S h x := by
      ext v
      rw [metricTensorField_apply, metricTensor0S_apply]
    rw [hfield, normSq0S_metricTensor0S_eq_card h e _ hinv, Fintype.card_fin]
    exact_mod_cast dim
  constructor
  · intro v w
    have hval : metricRicciAt g x (vec2 v w) = -2 * h.inner x v w := by
      rw [hRic]
      rfl
    change HasDerivAt _ (-2 * metricRicciAt g x (vec2 v w)) t
    rw [hval]
    convert (((hasDerivAt_id t).const_mul 4).const_add 1).mul_const (h.inner x v w) using 1
    · funext s
      dsimp
    · ring
  · change einsteinDefectNorm g t x = Real.sqrt 3 / c
    unfold einsteinDefectNorm
    rw [hd, normSq0S_two_scale, hnorm, ← sq, Real.sqrt_mul (sq_nonneg c⁻¹),
      Real.sqrt_sq (inv_pos.mpr hc).le, div_eq_inv_mul]

/-- The hyperbolic model supplies the central estimate uniformly in the mark,
at every tolerance. One may take T = √3 / (4ξ). -/
theorem hyperbolic_model_central_estimate (h : SmoothRiemannianMetric I M)
    (dim : Module.finrank ℝ E = 3)
    (sec : ∀ x : M, ∀ v w : TangentSpace I x, metricRm04StandardAt h x v w w v =
      -(h.inner x v v * h.inner x w w - h.inner x v w ^ 2)) {ξ : ℝ} (hξ : 0 < ξ) :
    ∃ T > (0 : ℝ), ∀ t, T ≤ t → ∀ ht : 0 ≤ t, ∀ x : M,
      einsteinDefectNorm (scaleMetric (1 + 4 * t) (by positivity) h) t x < ξ := by
  let T := Real.sqrt 3 / (4 * ξ)
  have hT : 0 < T := by dsimp [T]; positivity
  refine ⟨T, hT, ?_⟩
  intro t hTt ht x
  rw [(hyperbolic_expansion_and_defect h x dim ht (sec x)).2]
  apply (div_lt_iff₀ (by positivity)).mpr
  have hbound := (div_le_iff₀ (by positivity : 0 < 4 * ξ)).mp hTt
  linarith

omit [I.Boundaryless] [T2Space M] [FiniteDimensional ℝ E] in
/-- The exact distance multiplier between two homothetic slices, including
the case of points in different connected components. -/
theorem hyperbolic_expansion_distance (h : SmoothRiemannianMetric I M)
    (x y : M) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    riemannianEDistOf (scaleMetric (1 + 4 * b) (by positivity) h) x y =
      ENNReal.ofReal (Real.sqrt ((1 + 4 * b) / (1 + 4 * a))) *
        riemannianEDistOf (scaleMetric (1 + 4 * a) (by positivity) h) x y := by
  have hA : 0 < 1 + 4 * a := by positivity
  have hB : 0 < 1 + 4 * b := by positivity
  rw [edistOf_scale, edistOf_scale,
    ← mul_assoc, ← ENNReal.ofReal_mul (Real.sqrt_nonneg _), Real.sqrt_div hB.le,
    div_mul_cancel₀ _ (Real.sqrt_pos.mpr hA).ne']

end DifferentialGeometry.PDE.RicciFlow.LateBall

end
