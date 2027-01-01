/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import DifferentialGeometry.Geometry.Curvature.DimensionThree.RicciReaction
import DifferentialGeometry.Geometry.Curvature.Naturality.Pullback.LocalCross
import DifferentialGeometry.Geometry.Curvature.Riemann.SectionalCurvature
import DifferentialGeometry.Geometry.Curvature.SectionalOrthonormalization
import DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Algebra.MetricShift
import DifferentialGeometry.Geometry.Curvature.Metric.Scaling
import DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Scaling

/-! # Three-dimensional plane and trace formulas

The four shared lemmas below are reproduced from the book’s SectionalPinching.lean.
The Berger curvature calculations follow them, in namespace RicciFlow.BergerRecords.
-/

open Bundle
open scoped Manifold ContDiff

namespace DifferentialGeometry.Geometry.Curvature.DimensionThree

open Riemannian Connection Tensor0SBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Removing the scalar part of Ricci subtracts one third of the squared scalar
curvature from its squared Hilbert–Schmidt norm in dimension three. -/
theorem normSq_traceFreeRicci_eq_in_dimension_three
    (g : SmoothRiemannianMetric I M) (x : M) (hdim : Module.finrank ℝ (TangentSpace I x) = 3) :
    normSq0S g x 2 (metricRicciAt g x - (metricScalarAt g x / 3) • metricTensorField g x) =
      normSq0S g x 2 (metricRicciAt g x) - (metricScalarAt g x) ^ 2 / 3 := by
  have hdim' : Module.finrank ℝ E = 3 := hdim
  change normSq0S g x 2
    (metricRicciAt g x - (metricScalarAt g x / 3) • Operator.metricTensor0S g x) = _
  rw [normSq0S_sub_smul_metricTensor0S, hdim', ← metricScalarAt_def]
  push_cast
  ring

variable [T2Space M] [I.Boundaryless]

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

/-- In a Ricci eigenframe the unit normal determines the curvature of any plane. -/
theorem sectionalCurvature_eq_half_scalar_sub_sum_normal_components
    (g : SmoothRiemannianMetric I M) (x : M)
    (b : Module.Basis (Fin 3) ℝ (TangentSpace I x)) (hb : OrthonormalBasisAt g x b)
    (e : Module.Basis (Fin 3) ℝ (TangentSpace I x)) (eigenvalue : Fin 3 → ℝ)
    (hdiag : ∀ i j, ricciTensor g x (e i) (e j) = if i = j then eigenvalue i else 0) :
    sectionalCurvature g x (b 0) (b 1) =
      metricScalarAt g x / 2 - ∑ i, eigenvalue i * (e.repr (b 2) i) ^ 2 := by
  rw [sectionalCurvature_eq_half_scalar_sub_ricci_normal g x b hb]
  congr 1
  let v := b 2
  let a := e.repr v
  change ricciTensor g x v v = ∑ i, eigenvalue i * (a i) ^ 2
  have hv : ∑ i, a i • e i = v := e.sum_repr v
  calc
    ricciTensor g x v v =
        ricciTensor g x (∑ i, a i • e i) (∑ i, a i • e i) := by rw [hv]
    _ = ∑ i, eigenvalue i * (a i) ^ 2 := by
      simp only [map_sum, map_smul, _root_.sum_apply,
        _root_.smul_apply, smul_eq_mul, hdiag]
      apply Finset.sum_congr rfl
      intro i _
      simp [mul_ite, pow_two]
      ring

end DifferentialGeometry.Geometry.Curvature.DimensionThree

namespace DifferentialGeometry.Geometry.Curvature.DimensionThree

open Riemannian Connection Tensor0SBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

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

end DifferentialGeometry.Geometry.Curvature.DimensionThree

/-! # Scalar-normalized curvature in a Berger frame

In an orthonormal Berger frame the two mixed planes have equal sectional
curvature, and Ricci is diagonal. From the three computed coordinate sectional
curvatures and the off-diagonal Ricci equations we obtain the actual curvature
of every plane and the squared trace-free Ricci norm after scalar normalization.
-/

open Filter Set DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Curvature.DimensionThree
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.Tensor0SBundle
open scoped Manifold ContDiff Topology

namespace RicciFlow.BergerRecords

/-- Sectional curvature after scalar normalization, for squared vertical normal
component `w` and Berger shape parameter `q`. -/
noncomputable def sectionalProfile (q w : ℝ) : ℝ :=
  (1 - w) * (q / (2 * (4 - q))) + w * ((4 - 3 * q) / (2 * (4 - q)))

/-- The scalar curvature of a Berger metric with horizontal scale `B` and shape `q`. -/
noncomputable def recordScale (q B : ℝ) : ℝ := 2 * (4 - q) / B

/-- The record curvature supplies a positive metric scale on this range of shapes. -/
theorem recordScale_pos {q B : ℝ} (hq : q ≤ 1) (hB : 0 < B) : 0 < recordScale q B :=
  div_pos (mul_pos (by norm_num) (by linarith)) hB

/-- Exact signed error from the limiting curvature. -/
theorem sectionalProfile_sub_one_sixth {q : ℝ} (hq : q < 4) (w : ℝ) :
    sectionalProfile q w - 1 / 6 = (3 * w - 1) * (2 * (1 - q) / (3 * (4 - q))) := by
  unfold sectionalProfile
  field_simp [ne_of_gt (sub_pos.mpr hq)]
  ring

/-- One upper bound for all planes, including a plane that varies with the metric. -/
theorem sectionalProfile_error_le {q w : ℝ} (hq : q ≤ 1) (hw : w ∈ Icc 0 1) :
    |sectionalProfile q w - 1 / 6| ≤ 4 * (1 - q) / (3 * (4 - q)) := by
  have hd : 0 < 4 - q := by linarith
  have hfactor : 0 ≤ 2 * (1 - q) / (3 * (4 - q)) :=
    div_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr hq)) (by positivity)
  have hw' : |3 * w - 1| ≤ 2 := abs_le.mpr ⟨by linarith [hw.1], by linarith [hw.2]⟩
  rw [sectionalProfile_sub_one_sixth (by linarith) w, abs_mul, abs_of_nonneg hfactor]
  convert mul_le_mul_of_nonneg_right hw' hfactor using 1
  ring

/-- The endpoint curvatures bound the curvature of every normal direction. -/
theorem sectionalProfile_mem_Icc {q w : ℝ} (hq : q ≤ 1) (hw : w ∈ Icc 0 1) :
    sectionalProfile q w ∈ Icc (q / (2 * (4 - q))) ((4 - 3 * q) / (2 * (4 - q))) := by
  let a := q / (2 * (4 - q))
  let b := (4 - 3 * q) / (2 * (4 - q))
  have hab : a ≤ b := div_le_div_of_nonneg_right (by linarith) (by linarith)
  change a ≤ (1 - w) * a + w * b ∧ (1 - w) * a + w * b ≤ b
  constructor
  · nlinarith only [mul_nonneg hw.1 (sub_nonneg.mpr hab)]
  · nlinarith only [mul_nonneg (sub_nonneg.mpr hw.2) (sub_nonneg.mpr hab)]

/-- The sectional curvature tends uniformly to one sixth over all directions
as the Berger parameter approaches one from below. -/
theorem tendstoUniformlyOn_sectionalProfile :
    TendstoUniformlyOn sectionalProfile (fun _ => 1 / 6) (𝓝[≤] (1 : ℝ)) (Icc 0 1) := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have hbelow : ∀ᶠ q : ℝ in 𝓝[≤] 1, q ≤ 1 := self_mem_nhdsWithin
  have hnear : ∀ᶠ q : ℝ in 𝓝[≤] 1, 1 - ε < q :=
    mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds (by linarith))
  filter_upwards [hbelow, hnear] with q hq hclose w hw
  rw [Real.dist_eq, abs_sub_comm]
  apply (sectionalProfile_error_le hq hw).trans_lt
  apply (div_lt_iff₀ (by linarith : 0 < 3 * (4 - q))).mpr
  nlinarith only [hε, hclose, mul_nonneg hε.le (sub_nonneg.mpr hq)]
-- End of tendstoUniformlyOn_sectionalProfile

section Frame

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

/-- In an orthonormal horizontal-horizontal-vertical frame, Ricci is diagonal,
the two mixed planes have curvature `mixed`, and the horizontal plane has curvature
`horizontal`. These are the input curvature calculations for a Berger metric. -/
structure CurvatureFrameAt (g : SmoothRiemannianMetric I M) (x : M)
    (e : Module.Basis (Fin 3) ℝ (TangentSpace I x)) (mixed horizontal : ℝ) : Prop where
  orthonormal : OrthonormalBasisAt g x e
  horizontalPlane : sectionalCurvature g x (e 0) (e 1) = horizontal
  mixedPlane₀ : sectionalCurvature g x (e 2) (e 1) = mixed
  mixedPlane₁ : sectionalCurvature g x (e 0) (e 2) = mixed
  ricciOffDiagonal : ∀ i j : Fin 3, i ≠ j → ricciTensor g x (e i) (e j) = 0
-- End of CurvatureFrameAt

variable {g : SmoothRiemannianMetric I M} {x : M}
  {e : Module.Basis (Fin 3) ℝ (TangentSpace I x)} {mixed horizontal q B : ℝ}

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] in
private theorem orthonormal_reindex (he : OrthonormalBasisAt g x e) (p : Equiv.Perm (Fin 3)) :
    OrthonormalBasisAt g x (e.reindex p) := by
  intro i j
  simp only [Module.Basis.reindex_apply]
  rw [he]
  simp [delta3]

/-- Tracing the three sectional curvatures gives the scalar and Ricci tensor
entries in the horizontal-horizontal-vertical frame. -/
theorem CurvatureFrameAt.ricci_trace (F : CurvatureFrameAt g x e mixed horizontal) :
    metricScalarAt g x = 2 * (horizontal + 2 * mixed) ∧
    ∀ i j : Fin 3, ricciTensor g x (e i) (e j) =
      if i = j then (if i = 2 then 2 * mixed else horizontal + mixed) else 0 := by
  have h₂ := sectionalCurvature_eq_half_scalar_sub_ricci_normal g x e F.orthonormal
  rw [F.horizontalPlane] at h₂
  have h₀ := sectionalCurvature_eq_half_scalar_sub_ricci_normal g x _
    (orthonormal_reindex F.orthonormal (Equiv.swap 0 2))
  have h₁ := sectionalCurvature_eq_half_scalar_sub_ricci_normal g x _
    (orthonormal_reindex F.orthonormal (Equiv.swap 1 2))
  simp only [Module.Basis.reindex_apply] at h₀ h₁
  change sectionalCurvature g x (e 2) (e 1) =
    metricScalarAt g x / 2 - ricciTensor g x (e 0) (e 0) at h₀
  change sectionalCurvature g x (e 0) (e 2) =
    metricScalarAt g x / 2 - ricciTensor g x (e 1) (e 1) at h₁
  rw [F.mixedPlane₀] at h₀
  rw [F.mixedPlane₁] at h₁
  have htrace := metricScalarAt_eq_orthonormal_trace g x e F.orthonormal
  rw [Fin.sum_univ_three] at htrace
  constructor
  · linarith
  · intro i j
    by_cases hij : i = j
    · subst j
      fin_cases i <;> norm_num <;> linarith
    · simp [hij, F.ricciOffDiagonal i j hij]
-- End of CurvatureFrameAt.ricci_trace

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] in
/-- The square of the vertical component of the unit normal is between zero and one. -/
theorem normalWeight_mem_unitInterval (he : OrthonormalBasisAt g x e)
    (b : Module.Basis (Fin 3) ℝ (TangentSpace I x)) (hb : OrthonormalBasisAt g x b) :
    (g.inner x (b 2) (e 2)) ^ 2 ∈ Icc (0 : ℝ) 1 := by
  have hw := inner_eq_sum_repr3 he (b 2) (e 2)
  norm_num [Fin.sum_univ_three, Module.Basis.repr_self, Finsupp.single_apply] at hw
  have hu := inner_eq_sum_repr3 he (b 2) (b 2)
  rw [hb 2 2, Fin.sum_univ_three] at hu
  rw [hw]
  constructor
  · positivity
  · simp [delta3] at hu
    nlinarith [sq_nonneg (e.repr (b 2) 0), sq_nonneg (e.repr (b 2) 1)]

/-- Curvature of the plane normal to `b 2` as a convex combination of its two
axis-frame values, with the actual squared vertical inner product as weight. -/
theorem CurvatureFrameAt.sectional_of_unit_normal (F : CurvatureFrameAt g x e mixed horizontal)
    (b : Module.Basis (Fin 3) ℝ (TangentSpace I x)) (hb : OrthonormalBasisAt g x b) :
    sectionalCurvature g x (b 0) (b 1) =
      (1 - (g.inner x (b 2) (e 2)) ^ 2) * mixed +
        (g.inner x (b 2) (e 2)) ^ 2 * horizontal := by
  obtain ⟨hR, hRic⟩ := F.ricci_trace
  have hw := inner_eq_sum_repr3 F.orthonormal (b 2) (e 2)
  norm_num [Fin.sum_univ_three, Module.Basis.repr_self, Finsupp.single_apply] at hw
  have hu := inner_eq_sum_repr3 F.orthonormal (b 2) (b 2)
  rw [hb 2 2, Fin.sum_univ_three] at hu
  simp [delta3] at hu
  rw [sectionalCurvature_eq_half_scalar_sub_sum_normal_components g x b hb e _ hRic,
    hR, Fin.sum_univ_three, hw]
  norm_num
  linear_combination (horizontal + mixed) * hu

/-- The trace gives exactly the scale used for these curvature records. -/
theorem CurvatureFrameAt.scalar_eq_recordScale
    (F : CurvatureFrameAt g x e (q / B) ((4 - 3 * q) / B)) :
    metricScalarAt g x = recordScale q B := by
  rw [F.ricci_trace.1]
  unfold recordScale
  ring

/-- Multiplication by the scalar at the chosen point makes the new scalar there one. -/
theorem CurvatureFrameAt.normalized_scalar
    (F : CurvatureFrameAt g x e (q / B) ((4 - 3 * q) / B)) (hq : q ≤ 1) (hB : 0 < B) :
    metricScalarAt (scaleMetric (recordScale q B) (recordScale_pos hq hB) g) x = 1 := by
  rw [metricScalarAt_scaleMetric, F.scalar_eq_recordScale,
    inv_mul_cancel₀ (recordScale_pos hq hB).ne']

/-- Every plane in an orthonormal frame has the predicted curvature in the
actual positively rescaled metric, with weight read off from its unit normal. -/
theorem CurvatureFrameAt.normalized_sectional
    (F : CurvatureFrameAt g x e (q / B) ((4 - 3 * q) / B)) (hq : q ≤ 1) (hB : 0 < B)
    (b : Module.Basis (Fin 3) ℝ (TangentSpace I x)) (hb : OrthonormalBasisAt g x b) :
    sectionalCurvature (scaleMetric (recordScale q B) (recordScale_pos hq hB) g) x (b 0) (b 1) =
      sectionalProfile q ((g.inner x (b 2) (e 2)) ^ 2) := by
  rw [sectionalCurvature_scaleMetric, F.sectional_of_unit_normal b hb]
  unfold sectionalProfile recordScale
  field_simp [hB.ne', ne_of_gt (by linarith : 0 < 4 - q)]
-- End of CurvatureFrameAt.normalized_sectional

/-- The interval and error bound hold for every independent spanning pair,
whether or not the supplied pair is orthogonal or normalized. -/
theorem CurvatureFrameAt.normalized_plane_bounds
    (F : CurvatureFrameAt g x e (q / B) ((4 - 3 * q) / B)) (hq : q ≤ 1) (hB : 0 < B)
    (v w : TangentSpace I x) (hvw : LinearIndependent ℝ ![v, w]) :
    let K := sectionalCurvature (scaleMetric (recordScale q B) (recordScale_pos hq hB) g) x v w
    K ∈ Icc (q / (2 * (4 - q))) ((4 - 3 * q) / (2 * (4 - q))) ∧
      |K - 1 / 6| ≤ 4 * (1 - q) / (3 * (4 - q)) := by
  have hdim : Module.finrank ℝ (TangentSpace I x) = 3 := by
    simpa using Module.finrank_eq_card_basis e
  obtain ⟨u, z, hu, hz, huz, hcurv⟩ := exists_orthonormal_pair_sectional_quotient g x v w hvw
  obtain ⟨b, h₀, h₁, hb⟩ := exists_orthonormal_three_frame_of_pair g x hdim u z hu hz huz
  have hplane : sectionalCurvature g x v w = sectionalCurvature g x (b 0) (b 1) := by
    rw [h₀, h₁, sectionalCurvature_eq_metricRm04StandardAt_of_unit_orthogonal g x u z hu hz huz,
      sectionalCurvature_eq_metricRm04StandardAt_div]
    exact hcurv.symm
  have hscaled := F.normalized_sectional hq hB b hb
  rw [sectionalCurvature_scaleMetric] at hscaled
  dsimp only
  rw [sectionalCurvature_scaleMetric, hplane, hscaled]
  have hw := normalWeight_mem_unitInterval F.orthonormal b hb
  exact ⟨sectionalProfile_mem_Icc hq hw, sectionalProfile_error_le hq hw⟩
-- End of CurvatureFrameAt.normalized_plane_bounds

private theorem CurvatureFrameAt.normSq_ricci (F : CurvatureFrameAt g x e mixed horizontal) :
    normSq0S g x 2 (metricRicciAt g x) = 2 * (horizontal + mixed) ^ 2 + (2 * mixed) ^ 2 := by
  obtain ⟨hR, hRic⟩ := F.ricci_trace
  have hd : RicciDiagAt (metricRicciAt g x) (metricScalarAt g x)
      (horizontal + mixed) (horizontal + mixed) (2 * mixed) e := by
    constructor
    · rw [hR]
      unfold ricciEigenScalar3
      ring
    · intro i j
      rw [ricciCompAt_apply, metricRicciAt_apply_eq_ricciTensor, hRic]
      fin_cases i <;> fin_cases j <;> norm_num [ricciDiag3]
  rw [normSq0S_metricRicciAt_eq_ricciEigenNormSq3_of_ricciDiag g x e F.orthonormal _ _ _ hd]
  unfold ricciEigenNormSq3
  ring

/-- At the initial shape the two extreme curvatures are attained by a mixed
plane and the horizontal plane of the positively rescaled metric. -/
theorem CurvatureFrameAt.initial_plane_curvatures
    (F : CurvatureFrameAt g x e ((1 / 2) / B) ((4 - 3 * (1 / 2)) / B)) (hB : 0 < B) :
    let G := scaleMetric (recordScale (1 / 2) B) (recordScale_pos (by norm_num) hB) g
    sectionalCurvature G x (e 0) (e 2) = 1 / 14 ∧
      sectionalCurvature G x (e 0) (e 1) = 5 / 14 := by
  dsimp only
  rw [sectionalCurvature_scaleMetric, sectionalCurvature_scaleMetric,
    F.mixedPlane₁, F.horizontalPlane]
  constructor <;> unfold recordScale <;> field_simp [hB.ne'] <;> ring
-- End of CurvatureFrameAt.initial_plane_curvatures

/-- The geometric squared norm of the trace-free Ricci tensor for the
scalar-normalized metric, computed in terms of the Berger shape. -/
theorem CurvatureFrameAt.normalized_traceFreeRicci_normSq
    (F : CurvatureFrameAt g x e (q / B) ((4 - 3 * q) / B)) (hq : q ≤ 1) (hB : 0 < B) :
    let G := scaleMetric (recordScale q B) (recordScale_pos hq hB) g
    normSq0S G x 2 (metricRicciAt G x - (metricScalarAt G x / 3) • metricTensorField G x) =
      8 * (1 - q) ^ 2 / (3 * (4 - q) ^ 2) := by
  have hdim : Module.finrank ℝ (TangentSpace I x) = 3 := by
    simpa using Module.finrank_eq_card_basis e
  dsimp only
  rw [normSq_traceFreeRicci_eq_in_dimension_three _ x hdim, F.normalized_scalar hq hB,
    metricRicciAt_scaleMetric, normSq0S_two_scale, F.normSq_ricci]
  unfold recordScale
  field_simp [hB.ne', ne_of_gt (by linarith : 0 < 4 - q)]
  ring
-- End of CurvatureFrameAt.normalized_traceFreeRicci_normSq

/-- Along a family of Berger records with shape tending to one, the actual
normalized sectional curvatures tend to one sixth even for moving points and planes. -/
theorem tendsto_sectionalCurvature_of_records
    {ι : Type*} {l : Filter ι} (g : ι → SmoothRiemannianMetric I M) (x : ι → M)
    (e : ∀ i, Module.Basis (Fin 3) ℝ (TangentSpace I (x i))) (q B : ι → ℝ)
    (F : ∀ i, CurvatureFrameAt (g i) (x i) (e i) (q i / B i) ((4 - 3 * q i) / B i))
    (hs : ∀ i, q i ≤ 1) (hB : ∀ i, 0 < B i) (hq : Tendsto q l (𝓝 1))
    (v w : ∀ i, TangentSpace I (x i)) (hvw : ∀ i, LinearIndependent ℝ ![v i, w i]) :
    Tendsto (fun i => sectionalCurvature
      (scaleMetric (recordScale (q i) (B i)) (recordScale_pos (hs i) (hB i)) (g i))
      (x i) (v i) (w i)) l (𝓝 (1 / 6)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hnear : ∀ᶠ i in l, 1 - ε < q i := hq.eventually (Ioi_mem_nhds (by linarith))
  filter_upwards [hnear] with i hi
  rw [Real.dist_eq]
  apply ((F i).normalized_plane_bounds (hs i) (hB i) (v i) (w i) (hvw i)).2.trans_lt
  apply (div_lt_iff₀ (by linarith [hs i] : 0 < 3 * (4 - q i))).mpr
  nlinarith only [hε, hi, mul_nonneg hε.le (sub_nonneg.mpr (hs i))]
-- End of tendsto_sectionalCurvature_of_records

end Frame

end RicciFlow.BergerRecords
