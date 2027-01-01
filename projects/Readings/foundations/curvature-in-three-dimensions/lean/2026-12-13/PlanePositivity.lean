/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import DifferentialGeometry.Geometry.Curvature.DimensionThree.RicciReaction
import DifferentialGeometry.Geometry.Curvature.Naturality.Pullback.LocalCross
import DifferentialGeometry.Geometry.Curvature.Riemann.SectionalCurvature
import DifferentialGeometry.Geometry.Curvature.SectionalOrthonormalization
import DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.MetricComparison
import DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Algebra.MetricShift

/-! # Sharp pointwise estimate for the curvature of a plane in dimension three

Resolve the squared norm of trace-free Ricci into the error on the chosen plane
and four squared components. Its normal is the third vector in an arbitrary
orthonormal three-frame. The formula also identifies the equality case.
-/

open Bundle
open scoped Manifold ContDiff

namespace DifferentialGeometry.Geometry.Curvature.DimensionThree

open Riemannian Connection Tensor0SBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

/-- Half the scalar curvature counts each coordinate plane once. Subtracting
Ricci curvature in the normal direction leaves the sectional curvature of the plane. -/
theorem sectionalCurvature_eq_half_scalar_sub_ricci_normal
    (g : SmoothRiemannianMetric I M) (x : M)
    (b : Module.Basis (Fin 3) ℝ (TangentSpace I x)) (hb : OrthonormalBasisAt g x b) :
    sectionalCurvature g x (b 0) (b 1) = metricScalarAt g x / 2 - ricciTensor g x (b 2) (b 2) := by
  have hdim : Module.finrank ℝ (TangentSpace I x) = 3 := by
    simpa using Module.finrank_eq_card_basis b
  have htrace := metricScalarAt_eq_orthonormal_trace g x b hb
  rw [Fin.sum_univ_three] at htrace
  rw [sectionalCurvature_eq_metricRm04StandardAt_of_unit_orthogonal g x (b 0) (b 1)
    (hb 0 0) (hb 1 1) (hb 0 1), metricRm04StdAt_eq_ricci3 g x hdim]
  have inner_b (i j : Fin 3) : g.inner x (b i) (b j) = if i = j then 1 else 0 := hb i j
  norm_num [inner_b, metricRicciAt_apply_eq_ricciTensor]
  linarith

omit [I.Boundaryless] [T2Space M] in
/-- Complete an orthonormal pair for the given Riemannian metric to a tangent frame.
The last vector is a unit normal to the given plane. -/
theorem exists_orthonormal_three_frame_of_pair
    (g : SmoothRiemannianMetric I M) (x : M) (hdim : Module.finrank ℝ (TangentSpace I x) = 3)
    (v w : TangentSpace I x)
    (hv : g.inner x v v = 1) (hw : g.inner x w w = 1) (hvw : g.inner x v w = 0) :
    ∃ B : Module.Basis (Fin 3) ℝ (TangentSpace I x),
      B 0 = v ∧ B 1 = w ∧
        ∀ i j : Fin 3, g.inner x (B i) (B j) = if i = j then (1 : ℝ) else 0 := by
  let fiber := (tangentMetricData g x).metric
  let : InnerProductSpace.Core ℝ (TangentSpace I x) := fiber.toCore
  let : NormedAddCommGroup (TangentSpace I x) :=
    @InnerProductSpace.Core.toNormedAddCommGroup ℝ _ _ _ _ fiber.toCore
  let : InnerProductSpace ℝ (TangentSpace I x) :=
    @InnerProductSpace.ofCore ℝ _ _ _ _ fiber.toCore.toCore
  have inner_eq (a c : TangentSpace I x) : Inner.inner ℝ a c = g.inner x a c :=
    (MetricFiberData.toCore_inner fiber a c).trans ((tangentMetricData g x).inner_eq a c)
  let pair : Fin 3 → TangentSpace I x := ![v, w, 0]
  let slots : Set (Fin 3) := {0, 1}
  have orth : Orthonormal ℝ (slots.domRestrict pair) := by
    rw [orthonormal_iff_ite]
    rintro ⟨i, hi⟩ ⟨j, hj⟩
    rw [inner_eq]
    rcases hi with h | h <;> rcases hj with h' | h' <;> subst i <;> subst j <;>
      norm_num [Set.domRestrict, pair, Subtype.ext_iff, hv, hw, hvw, g.symm x w v]
  obtain ⟨frame, hframe⟩ :=
    Orthonormal.exists_orthonormalBasis_extension_of_card_eq (𝕜 := ℝ)
      (by simpa using hdim) orth
  refine ⟨frame.toBasis, hframe 0 (by decide), hframe 1 (by decide), ?_⟩
  intro i j
  change g.inner x (frame i) (frame j) = _
  rw [← inner_eq, frame.inner_eq_ite]

/-- The squared error left in the sharp plane estimate, in an adapted frame.
The scalar parts cancel from the difference of tangential diagonal entries
and vanish in the off-diagonal entries. -/
theorem sectionalDefect_sum_of_squares
    (g : SmoothRiemannianMetric I M) (x : M)
    (b : Module.Basis (Fin 3) ℝ (TangentSpace I x)) (hb : OrthonormalBasisAt g x b) :
    2 * normSq0S g x 2 (metricRicciAt g x -
        (metricScalarAt g x / 3) • metricTensorField g x) -
      3 * (sectionalCurvature g x (b 0) (b 1) - metricScalarAt g x / 6) ^ 2 =
      (ricciTensor g x (b 0) (b 0) - ricciTensor g x (b 1) (b 1)) ^ 2 +
        4 * ((ricciTensor g x (b 0) (b 1)) ^ 2 + (ricciTensor g x (b 0) (b 2)) ^ 2 +
          (ricciTensor g x (b 1) (b 2)) ^ 2) := by
  classical
  let S := metricRicciAt g x - (metricScalarAt g x / 3) • metricTensorField g x
  have hnorm : normSq0S g x 2 S = ∑ i, ∑ j, (S (vec2 (b i) (b j))) ^ 2 := by
    rw [normSq0S_identity_eq_sum_sq g x 2 b (metricInverseInBasis_of_orthonormal g b hb),
      sum_fin_two_fun]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    congr 1
    rw [component0S_apply]
    congr 1
    funext k
    fin_cases k <;> rfl
  have hentry (i j : Fin 3) : S (vec2 (b i) (b j)) =
      ricciTensor g x (b i) (b j) - (metricScalarAt g x / 3) * (if i = j then 1 else 0) := by
    change metricRicciAt g x (vec2 (b i) (b j)) -
      (metricScalarAt g x / 3) * metricTensorField g x (vec2 (b i) (b j)) = _
    rw [metricRicciAt_apply_eq_ricciTensor, metricTensorField_apply]
    change _ - _ * g.inner x (b i) (b j) = _
    rw [hb i j]
    rfl
  have htrace := metricScalarAt_eq_orthonormal_trace g x b hb
  rw [Fin.sum_univ_three] at htrace
  change 2 * normSq0S g x 2 S - _ = _
  rw [hnorm, sectionalCurvature_eq_half_scalar_sub_ricci_normal g x b hb]
  simp only [Fin.sum_univ_three, hentry]
  norm_num
  rw [ricciTensor_symm g x (b 1) (b 0), ricciTensor_symm g x (b 2) (b 0),
    ricciTensor_symm g x (b 2) (b 1), htrace]
  ring

/-- The deviation of one plane from one sixth of the scalar curvature uses
at most two thirds of the squared norm of trace-free Ricci. -/
theorem sectionalDefect_sq_le_two_thirds
    (g : SmoothRiemannianMetric I M) (x : M)
    (b : Module.Basis (Fin 3) ℝ (TangentSpace I x)) (hb : OrthonormalBasisAt g x b) :
    (sectionalCurvature g x (b 0) (b 1) - metricScalarAt g x / 6) ^ 2 ≤
      2 / 3 * normSq0S g x 2
        (metricRicciAt g x - (metricScalarAt g x / 3) • metricTensorField g x) := by
  have hid := sectionalDefect_sum_of_squares g x b hb
  have hnonneg : 0 ≤ (ricciTensor g x (b 0) (b 0) - ricciTensor g x (b 1) (b 1)) ^ 2 +
      4 * ((ricciTensor g x (b 0) (b 1)) ^ 2 + (ricciTensor g x (b 0) (b 2)) ^ 2 +
        (ricciTensor g x (b 1) (b 2)) ^ 2) := by positivity
  linarith only [hid, hnonneg]

/-- Equality occurs precisely when the unit normal is an eigenvector and Ricci
restricts to a scalar form on the chosen plane. -/
theorem sectionalDefect_sq_eq_two_thirds_iff
    (g : SmoothRiemannianMetric I M) (x : M)
    (b : Module.Basis (Fin 3) ℝ (TangentSpace I x)) (hb : OrthonormalBasisAt g x b) :
    (sectionalCurvature g x (b 0) (b 1) - metricScalarAt g x / 6) ^ 2 =
        2 / 3 * normSq0S g x 2
          (metricRicciAt g x - (metricScalarAt g x / 3) • metricTensorField g x) ↔
      ricciTensor g x (b 0) (b 0) = ricciTensor g x (b 1) (b 1) ∧
      ricciTensor g x (b 0) (b 1) = 0 ∧ ricciTensor g x (b 0) (b 2) = 0 ∧
      ricciTensor g x (b 1) (b 2) = 0 := by
  have hid := sectionalDefect_sum_of_squares g x b hb
  constructor
  · intro h
    have hz : (ricciTensor g x (b 0) (b 0) - ricciTensor g x (b 1) (b 1)) ^ 2 +
        4 * ((ricciTensor g x (b 0) (b 1)) ^ 2 + (ricciTensor g x (b 0) (b 2)) ^ 2 +
          (ricciTensor g x (b 1) (b 2)) ^ 2) = 0 := by linarith only [hid, h]
    rcases (add_eq_zero_iff_of_nonneg (sq_nonneg _) (by positivity)).mp hz with ⟨ha, hmix⟩
    have hz' := (mul_eq_zero.mp hmix).resolve_left (by norm_num)
    rcases (add_eq_zero_iff_of_nonneg (by positivity) (sq_nonneg _)).mp hz' with ⟨hab, hc⟩
    rcases (add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)).mp hab with ⟨hd, he⟩
    exact ⟨sub_eq_zero.mp (sq_eq_zero_iff.mp ha), sq_eq_zero_iff.mp hd,
      sq_eq_zero_iff.mp he, sq_eq_zero_iff.mp hc⟩
  · rintro ⟨ha, hd, he, hc⟩
    rw [ha, hd, he, hc] at hid
    linarith only [hid]

/-- The sharp estimate for a plane presented by any independent spanning pair. -/
theorem sectionalDefect_sq_le_two_thirds_of_independent
    (g : SmoothRiemannianMetric I M) (x : M)
    (hdim : Module.finrank ℝ (TangentSpace I x) = 3)
    (v w : TangentSpace I x) (hvw : LinearIndependent ℝ ![v, w]) :
    (sectionalCurvature g x v w - metricScalarAt g x / 6) ^ 2 ≤
      2 / 3 * normSq0S g x 2
        (metricRicciAt g x - (metricScalarAt g x / 3) • metricTensorField g x) := by
  obtain ⟨u, z, hu, hz, huz, hcurv⟩ := exists_orthonormal_pair_sectional_quotient g x v w hvw
  obtain ⟨b, h₀, h₁, hb⟩ := exists_orthonormal_three_frame_of_pair g x hdim u z hu hz huz
  have hplane : sectionalCurvature g x v w = sectionalCurvature g x (b 0) (b 1) := by
    rw [h₀, h₁, sectionalCurvature_eq_metricRm04StandardAt_of_unit_orthogonal g x u z hu hz huz,
      sectionalCurvature_eq_metricRm04StandardAt_div]
    exact hcurv.symm
  rw [hplane]
  exact sectionalDefect_sq_le_two_thirds g x b hb

end DifferentialGeometry.Geometry.Curvature.DimensionThree

/-! # When the trace-free Ricci norm forces positive sectional curvature

The hypotheses concern the actual scalar curvature and trace-free Ricci norm
on a Riemannian three-manifold. At the boundary of the optimal ball, a flat
plane determines every Ricci component in its adapted orthonormal frame.
-/

open Bundle
open scoped Manifold ContDiff

namespace DifferentialGeometry.Geometry.Curvature.DimensionThree

open Riemannian Connection Tensor0SBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

/-- On the closed threshold ball at a point of positive scalar curvature, every
plane has nonnegative sectional curvature. -/
theorem sectional_nonneg_of_traceFree_threshold
    (g : SmoothRiemannianMetric I M) (x : M)
    (hdim : Module.finrank ℝ (TangentSpace I x) = 3)
    (hR : 0 < metricScalarAt g x)
    (hD : 24 * normSq0S g x 2
      (metricRicciAt g x - (metricScalarAt g x / 3) • metricTensorField g x) ≤
      (metricScalarAt g x) ^ 2)
    (v w : TangentSpace I x) (hvw : LinearIndependent ℝ ![v, w]) :
    0 ≤ sectionalCurvature g x v w := by
  have hplane := sectionalDefect_sq_le_two_thirds_of_independent g x hdim v w hvw
  by_contra! hneg
  have hp : 0 < (-sectionalCurvature g x v w) *
      (metricScalarAt g x / 3 - sectionalCurvature g x v w) :=
    mul_pos (neg_pos.mpr hneg) (by linarith only [hneg, hR])
  nlinarith only [hplane, hD, hp]
-- End of sectional_nonneg_of_traceFree_threshold

/-- In the interior of the threshold ball at a point of positive scalar
curvature, every plane has strictly positive sectional curvature. -/
theorem sectional_pos_of_traceFree_threshold
    (g : SmoothRiemannianMetric I M) (x : M)
    (hdim : Module.finrank ℝ (TangentSpace I x) = 3)
    (hR : 0 < metricScalarAt g x)
    (hD : 24 * normSq0S g x 2
      (metricRicciAt g x - (metricScalarAt g x / 3) • metricTensorField g x) <
      (metricScalarAt g x) ^ 2)
    (v w : TangentSpace I x) (hvw : LinearIndependent ℝ ![v, w]) :
    0 < sectionalCurvature g x v w := by
  have hplane := sectionalDefect_sq_le_two_thirds_of_independent g x hdim v w hvw
  by_contra! hnonpos
  have hp : 0 ≤ (-sectionalCurvature g x v w) *
      (metricScalarAt g x / 3 - sectionalCurvature g x v w) :=
    mul_nonneg (neg_nonneg.mpr hnonpos) (by linarith only [hnonpos, hR])
  nlinarith only [hplane, hD, hp]
-- End of sectional_pos_of_traceFree_threshold

/-- Inside the closed threshold ball, a flat coordinate plane forces these
three Ricci eigenvalues and vanishing mixed entries in any adapted orthonormal
frame. The third vector is normal to the plane. -/
theorem sectional_zero_iff_quarter_quarter_half
    (g : SmoothRiemannianMetric I M) (x : M)
    (b : Module.Basis (Fin 3) ℝ (TangentSpace I x)) (hb : OrthonormalBasisAt g x b)
    (hD : 24 * normSq0S g x 2
      (metricRicciAt g x - (metricScalarAt g x / 3) • metricTensorField g x) ≤
      (metricScalarAt g x) ^ 2) :
    sectionalCurvature g x (b 0) (b 1) = 0 ↔
      ricciTensor g x (b 0) (b 0) = metricScalarAt g x / 4 ∧
      ricciTensor g x (b 1) (b 1) = metricScalarAt g x / 4 ∧
      ricciTensor g x (b 2) (b 2) = metricScalarAt g x / 2 ∧
      ricciTensor g x (b 0) (b 1) = 0 ∧ ricciTensor g x (b 0) (b 2) = 0 ∧
      ricciTensor g x (b 1) (b 2) = 0 := by
  have hnormal := sectionalCurvature_eq_half_scalar_sub_ricci_normal g x b hb
  constructor
  · intro hflat
    have hplane := sectionalDefect_sq_le_two_thirds g x b hb
    have heq : (sectionalCurvature g x (b 0) (b 1) - metricScalarAt g x / 6) ^ 2 =
        2 / 3 * normSq0S g x 2
          (metricRicciAt g x - (metricScalarAt g x / 3) • metricTensorField g x) := by
      rw [hflat] at hplane ⊢
      nlinarith only [hplane, hD]
    obtain ⟨htan, h₀₁, h₀₂, h₁₂⟩ := (sectionalDefect_sq_eq_two_thirds_iff g x b hb).mp heq
    have htrace := metricScalarAt_eq_orthonormal_trace g x b hb
    rw [Fin.sum_univ_three] at htrace
    exact ⟨by linarith only [htrace, hnormal, hflat, htan],
      by linarith only [htrace, hnormal, hflat, htan], by linarith only [hnormal, hflat],
      h₀₁, h₀₂, h₁₂⟩
  · rintro ⟨_, _, hν, _, _, _⟩
    linarith only [hnormal, hν]
-- End of sectional_zero_iff_quarter_quarter_half

end DifferentialGeometry.Geometry.Curvature.DimensionThree
