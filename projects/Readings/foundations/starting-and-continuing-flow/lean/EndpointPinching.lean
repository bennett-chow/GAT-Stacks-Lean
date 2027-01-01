/-
Copyright (c) 2026 Ricci Flow Stacks Project. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project
-/
import DifferentialGeometry.Geometry.Curvature.DimensionThree.RicciReaction
import DifferentialGeometry.Geometry.Curvature.Naturality.Pullback.LocalCross
import DifferentialGeometry.Geometry.Curvature.Riemann.SectionalCurvature
import DifferentialGeometry.Geometry.Curvature.SectionalOrthonormalization
import DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.MetricComparison
import DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Algebra.MetricShift
import Mathlib.Algebra.QuadraticDiscriminant
import DifferentialGeometry.Geometry.Curvature.DimensionThree.Algebra.Pinching
import Mathlib.Order.Bounds.Defs
import Mathlib.Tactic.FieldSimp
import DifferentialGeometry.Geometry.Flow.RicciFlow.Preservation.Pinching.Estimate.Pinching
import DifferentialGeometry.Geometry.Flow.RicciFlow.Preservation.RicciPinching
import DifferentialGeometry.Geometry.Flow.RicciFlow.Preservation.ScalarMinimum
import DifferentialGeometry.Analysis.Parabolic.MaximumPrinciple.Scalar.AffineBarrier
import DifferentialGeometry.Geometry.Metric.Family.TensorNorm
import DifferentialGeometry.Geometry.Flow.RicciFlow.Scaling.Parabolic
import DifferentialGeometry.Analysis.Parabolic.MaximumPrinciple.Scalar.Weak
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.Ring

/-! # Linear Ricci pinching from positive initial Ricci curvature

This file includes the sectional-curvature algebra, the sharp reaction, the fixed-power proof,
and the supporting-power proof. Its final sections treat the reaction ODE and every record plane.
-/

/-! # Sectional curvature and trace-free Ricci in dimension three

An orthonormal three-frame specifies both the plane and its unit normal. All
quantities use the same metric at the same point.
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

variable [T2Space M]

/-- With the full covariant four-tensor norm, the three-dimensional identity is
|Rm|² = 4 |Ric|² − R². -/
theorem normSq_riemann_eq_four_mul_normSq_ricci_sub_scalar_sq
    (g : SmoothRiemannianMetric I M) (x : M) (hdim : Module.finrank ℝ (TangentSpace I x) = 3) :
    normSq0S g x 4 (metricRm04At g x) =
      4 * normSq0S g x 2 (metricRicciAt g x) - (metricScalarAt g x) ^ 2 := by
  obtain ⟨e, u, v, w, he, hdiag⟩ := exists_orthonormal_curvature_eigenframe g x hdim
  let a := (v + w) / 2
  let b := (u + w) / 2
  let c := (u + v) / 2
  change RicciDiagAt (metricRicciAt g x) (metricScalarAt g x) a b c e at hdiag
  have hneg : RicciDiagAt (-(metricRicciAt g x)) (-(metricScalarAt g x)) (-a) (-b) (-c) e := by
    constructor
    · rw [hdiag.1]
      unfold ricciEigenScalar3
      ring
    · intro i j
      change -ricciCompAt e (metricRicciAt g x) i j = ricciDiag3 (-a) (-b) (-c) i j
      rw [hdiag.2 i j]
      fin_cases i <;> fin_cases j <;> simp [ricciDiag3]
  have htrace := metricRiemannFromRicci3DTraceDataAt g x e he
  rw [normSq0S_four_eq_standardRmNormSq3 he, standardRmNormSq3_at htrace hneg,
    normSq0S_metricRicciAt_eq_ricciEigenNormSq3_of_ricciDiag g x e he a b c hdiag, hdiag.1]
  unfold rmSecNormSq3 sec12Ric3 sec13Ric3 sec23Ric3 ricciEigenNormSq3 ricciEigenScalar3
  ring

/-- Nonnegative Ricci curvature therefore bounds the full squared curvature
norm by three times the squared scalar curvature. -/
theorem normSq_riemann_le_three_mul_scalar_sq_of_ricci_nonneg
    (g : SmoothRiemannianMetric I M) (x : M) (hdim : Module.finrank ℝ (TangentSpace I x) = 3)
    (hRic : RicciNonnegAt (metricRicciAt g x)) :
    normSq0S g x 4 (metricRm04At g x) ≤ 3 * (metricScalarAt g x) ^ 2 := by
  obtain ⟨e, u, v, w, he, hdiag⟩ := exists_orthonormal_curvature_eigenframe g x hdim
  let a := (v + w) / 2
  let b := (u + w) / 2
  let c := (u + v) / 2
  change RicciDiagAt (metricRicciAt g x) (metricScalarAt g x) a b c e at hdiag
  have hpos (i : Fin 3) : 0 ≤ ricciDiag3 a b c i i := by
    rw [← hdiag.2 i i, ricciCompAt_apply]
    exact hRic (e i)
  have ha : 0 ≤ a := by simpa [ricciDiag3] using hpos 0
  have hb : 0 ≤ b := by simpa [ricciDiag3] using hpos 1
  have hc : 0 ≤ c := by simpa [ricciDiag3] using hpos 2
  rw [normSq_riemann_eq_four_mul_normSq_ricci_sub_scalar_sq g x hdim,
    normSq0S_metricRicciAt_eq_ricciEigenNormSq3_of_ricciDiag g x e he a b c hdiag, hdiag.1]
  linarith only [ricciEigenNormSq3_le_scalar_sq_of_nonnegative a b c ha hb hc]

variable [I.Boundaryless]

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

/-- Subtracting one sixth of the scalar curvature from the curvature of any
two-plane gives an error bounded by the Hilbert–Schmidt norm of trace-free Ricci. -/
theorem abs_sectionalCurvature_sub_sixth_scalar_le
    (g : SmoothRiemannianMetric I M) (x : M)
    (b : Module.Basis (Fin 3) ℝ (TangentSpace I x)) (hb : OrthonormalBasisAt g x b) :
    |sectionalCurvature g x (b 0) (b 1) - metricScalarAt g x / 6| ≤
      Real.sqrt (normSq0S g x 2
        (metricRicciAt g x - (metricScalarAt g x / 3) • metricTensorField g x)) := by
  let v := b 2
  have hv : g.inner x v v = 1 := hb 2 2
  have hslots : vec2 v v = fun _ : Fin 2 => v := by
    funext j
    fin_cases j <;> rfl
  have h := abs_apply_le_sqrt_normSq0S g x 2 b hb
    (metricRicciAt g x - (metricScalarAt g x / 3) • metricTensorField g x) (vec2 v v)
  change |metricRicciAt g x (vec2 v v) -
    (metricScalarAt g x / 3) * metricTensorField g x (vec2 v v)| ≤ _ at h
  rw [metricRicciAt_apply_eq_ricciTensor, metricTensorField_apply, hslots] at h
  simp only [hv, Real.sqrt_one, Finset.prod_const_one, mul_one] at h
  rw [sectionalCurvature_eq_half_scalar_sub_ricci_normal g x b hb]
  convert h using 1
  rw [← abs_neg]
  congr 1
  dsimp [v]
  ring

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

/-- Rotate the normal between the last two directions of a Ricci eigenframe. -/
theorem sectionalCurvature_eq_half_scalar_sub_tilted_normal
    (g : SmoothRiemannianMetric I M) (x : M)
    (b : Module.Basis (Fin 3) ℝ (TangentSpace I x)) (hb : OrthonormalBasisAt g x b)
    (e : Module.Basis (Fin 3) ℝ (TangentSpace I x)) (eigenvalue : Fin 3 → ℝ)
    (hdiag : ∀ i j, ricciTensor g x (e i) (e j) = if i = j then eigenvalue i else 0)
    (θ : ℝ) (hnormal : b 2 = Real.sin θ • e 1 + Real.cos θ • e 2) :
    sectionalCurvature g x (b 0) (b 1) =
      metricScalarAt g x / 2 - (eigenvalue 1 * Real.sin θ ^ 2 + eigenvalue 2 * Real.cos θ ^ 2) := by
  rw [sectionalCurvature_eq_half_scalar_sub_sum_normal_components g x b hb e eigenvalue hdiag,
    Fin.sum_univ_three, hnormal]
  simp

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

variable [I.Boundaryless] [T2Space M]

/-- A lower quadratic-form bound on Ricci gives both sharp sectional bounds in
dimension three, for any linearly independent pair spanning the plane. -/
theorem sectionalCurvature_bounds_of_ricci_pinching
    (g : SmoothRiemannianMetric I M) (x : M) (hdim : Module.finrank ℝ (TangentSpace I x) = 3)
    {ε : ℝ} (hRic : ∀ z : TangentSpace I x,
      ε * metricScalarAt g x * g.inner x z z ≤ ricciTensor g x z z)
    (v w : TangentSpace I x) (hvw : LinearIndependent ℝ ![v, w]) :
    (2 * ε - 1 / 2) * metricScalarAt g x ≤ sectionalCurvature g x v w ∧
      sectionalCurvature g x v w ≤ (1 / 2 - ε) * metricScalarAt g x := by
  obtain ⟨u, q, hu, hq, huq, hcurv⟩ := exists_orthonormal_pair_sectional_quotient g x v w hvw
  obtain ⟨b, h₀, h₁, hb⟩ := exists_orthonormal_three_frame_of_pair g x hdim u q hu hq huq
  have hplane : sectionalCurvature g x v w = sectionalCurvature g x (b 0) (b 1) := by
    rw [h₀, h₁, sectionalCurvature_eq_metricRm04StandardAt_of_unit_orthogonal g x u q hu hq huq,
      sectionalCurvature_eq_metricRm04StandardAt_div]
    exact hcurv.symm
  have hdir (j : Fin 3) : ε * metricScalarAt g x ≤ ricciTensor g x (b j) (b j) := by
    simpa [hb j j] using hRic (b j)
  have htrace := metricScalarAt_eq_orthonormal_trace g x b hb
  rw [Fin.sum_univ_three] at htrace
  rw [hplane, sectionalCurvature_eq_half_scalar_sub_ricci_normal g x b hb]
  constructor
  · linarith only [htrace, hdir 0, hdir 1]
  · linarith only [hdir 2]

/-- If a plane is flat at the quarter Ricci bound, tilting its unit normal by θ
into a unit tangent direction gives sectional curvature (R/4) sin² θ. -/
theorem sectionalCurvature_tilt_from_flat_plane_of_quarter_pinching
    (g : SmoothRiemannianMetric I M) (x : M)
    (hRic : ∀ z : TangentSpace I x,
      metricScalarAt g x / 4 * g.inner x z z ≤ ricciTensor g x z z)
    (b : Module.Basis (Fin 3) ℝ (TangentSpace I x)) (hb : OrthonormalBasisAt g x b)
    (hflat : sectionalCurvature g x (b 0) (b 1) = 0)
    (c : Module.Basis (Fin 3) ℝ (TangentSpace I x)) (hc : OrthonormalBasisAt g x c)
    (θ : ℝ) (hnormal : c 2 = Real.sin θ • b 1 + Real.cos θ • b 2) :
    sectionalCurvature g x (c 0) (c 1) = metricScalarAt g x / 4 * Real.sin θ ^ 2 := by
  let R := metricScalarAt g x
  have htrace := metricScalarAt_eq_orthonormal_trace g x b hb
  rw [Fin.sum_univ_three] at htrace
  have h₂ : ricciTensor g x (b 2) (b 2) = R / 2 := by
    rw [sectionalCurvature_eq_half_scalar_sub_ricci_normal g x b hb] at hflat
    dsimp [R]
    linarith
  have hdir (i : Fin 3) : R / 4 ≤ ricciTensor g x (b i) (b i) := by
    simpa [R, hb i i, delta3] using hRic (b i)
  have h₁ : ricciTensor g x (b 1) (b 1) = R / 4 := by
    change R = _ at htrace
    linarith only [htrace, h₂, hdir 0, hdir 1]
  have symm := ricciTensor_symm g x (b 2) (b 1)
  have hpol (s : ℝ) :
      0 ≤ R / 4 * (s * s) + (2 * ricciTensor g x (b 1) (b 2)) * s + 0 := by
    have h := hRic (b 1 + s • b 2)
    change R / 4 * _ ≤ _ at h
    simp only [map_add, add_apply, map_smul, smul_apply, smul_eq_mul] at h
    rw [show g.inner x (b 1) (b 1) = 1 from hb 1 1,
      show g.inner x (b 2) (b 2) = 1 from hb 2 2,
      show g.inner x (b 1) (b 2) = 0 from hb 1 2,
      show g.inner x (b 2) (b 1) = 0 from hb 2 1, h₁, h₂, symm] at h
    linarith only [h]
  have hmix : ricciTensor g x (b 1) (b 2) = 0 := by
    have hd := discrim_le_zero hpol
    simp only [discrim, mul_zero, sub_zero] at hd
    nlinarith only [hd, sq_nonneg (ricciTensor g x (b 1) (b 2))]
  rw [sectionalCurvature_eq_half_scalar_sub_ricci_normal g x c hc, hnormal]
  simp only [map_add, add_apply, map_smul, smul_apply, smul_eq_mul, symm, hmix, h₁, h₂]
  change R / 2 - _ = R / 4 * _
  linear_combination -(R / 2) * (Real.sin_sq_add_cos_sq θ)

end DifferentialGeometry.Geometry.Curvature.DimensionThree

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

/-! # The sharp constant for the quartic pinching reaction

Hamilton's reaction polynomial has a greatest lower bound relative to the
product of the squared Ricci norm and its squared trace-free norm on the
positive, uniformly pinched three-dimensional Ricci cone.
-/

set_option autoImplicit false

namespace RicciFlow.SharpPinchingReaction

open DifferentialGeometry.Geometry.Curvature Set

/-- The reaction exponent supplied by a lower bound `Ric ≥ ε R g`. -/
noncomputable def reactionExponent (ε : ℝ) : ℝ :=
  6 * ε ^ 2 / ((1 - ε) ^ 2 + 2 * ε ^ 2)

private theorem denominator_pos (ε : ℝ) : 0 < (1 - ε) ^ 2 + 2 * ε ^ 2 := by
  by_cases h : ε = 0
  · simp [h]
  · positivity

/-- In the open range for a positive three-dimensional pinching cone, the
reaction exponent lies in the range of the favorable gradient-square terms. -/
theorem reactionExponent_mem_Ioo {ε : ℝ} (hε : 0 < ε) (hε3 : ε < 1 / 3) :
    reactionExponent ε ∈ Ioo 0 1 := by
  unfold reactionExponent
  refine ⟨div_pos (by positivity) (denominator_pos ε), (div_lt_one (denominator_pos ε)).mpr ?_⟩
  nlinarith only [mul_pos (by linarith : 0 < 1 + ε) (by linarith : 0 < 1 - 3 * ε)]
-- End of reactionExponent_mem_Ioo

private theorem gap_remainder (x y z : ℝ) :
    hamiltonCubicQ3 x y z - 3 * z ^ 2 * tracefreeRicciEigenNormSq3 x y z =
      2 * (x ^ 2 - z ^ 2) * (x - y) ^ 2 + 2 * (x ^ 2 - y ^ 2) * (x - y) * (y - z) := by
  unfold hamiltonCubicQ3 ricciEigenNormSq3 ricciEigenScalar3 ricciEigenTraceCube3
    tracefreeRicciEigenNormSq3 ricciEigenPairwiseGapSq3
  ring

private theorem fixed_minimum_bound {x y z : ℝ} (hxy : y ≤ x) (hyz : z ≤ y) (hz : 0 ≤ z) :
    6 * z ^ 2 * ricciEigenNormSq3 x y z * tracefreeRicciEigenNormSq3 x y z ≤
      ((x + y) ^ 2 + 2 * z ^ 2) * hamiltonCubicQ3 x y z := by
  let d := tracefreeRicciEigenNormSq3 x y z
  let w := (x + y) ^ 2 + 2 * z ^ 2
  have hd : 0 ≤ d := tracefreeRicciEigenNormSq3_nonneg x y z
  have hw : 0 ≤ w := by dsimp [w]; positivity
  have hxySq := pow_le_pow_left₀ (hz.trans hyz) hxy 2
  have hgap : 3 * d ≤ 2 * (x ^ 2 - z ^ 2) := by
    dsimp [d, tracefreeRicciEigenNormSq3, ricciEigenPairwiseGapSq3]
    nlinarith only [mul_nonneg (sub_nonneg.mpr hxy) (sub_nonneg.mpr hyz),
      mul_nonneg hz (sub_nonneg.mpr (hyz.trans hxy))]
  have hq : 3 * d * (z ^ 2 + (x - y) ^ 2) ≤ hamiltonCubicQ3 x y z := by
    have hr := gap_remainder x y z
    change hamiltonCubicQ3 x y z - 3 * z ^ 2 * d = _ at hr
    nlinarith only [hr, mul_nonneg (mul_nonneg (sub_nonneg.mpr hxySq) (sub_nonneg.mpr hxy))
      (sub_nonneg.mpr hyz), mul_le_mul_of_nonneg_right hgap (sq_nonneg (x - y))]
  calc
    _ ≤ w * (3 * d * (z ^ 2 + (x - y) ^ 2)) := by
      change 6 * z ^ 2 * ricciEigenNormSq3 x y z * d ≤ _
      have hwz : 0 ≤ w - z ^ 2 := by dsimp [w]; nlinarith only [sq_nonneg (x + y), sq_nonneg z]
      have hprod := mul_nonneg (mul_nonneg hd hwz) (sq_nonneg (x - y))
      dsimp [w, ricciEigenNormSq3] at hprod ⊢
      nlinarith only [hprod]
    _ ≤ _ := mul_le_mul_of_nonneg_left hq hw

/-- The ordered Ricci eigenvalue cone supplies the sharp global lower bound
for Hamilton's quartic, including the case of vanishing trace-free part. -/
theorem sharp_quartic_bound {x y z ε : ℝ} (h : PinchEigen3 x y z ε)
    (hε : 0 < ε) (hR : 0 < ricciEigenScalar3 x y z) :
    reactionExponent ε * ricciEigenNormSq3 x y z * tracefreeRicciEigenNormSq3 x y z ≤
      hamiltonCubicQ3 x y z := by
  let w := (x + y) ^ 2 + 2 * z ^ 2
  let b := (1 - ε) ^ 2 + 2 * ε ^ 2
  let s := ricciEigenNormSq3 x y z
  let d := tracefreeRicciEigenNormSq3 x y z
  let q := hamiltonCubicQ3 x y z
  have hs : 0 ≤ s := ricciEigenNormSq3_nonneg x y z
  have hd : 0 ≤ d := tracefreeRicciEigenNormSq3_nonneg x y z
  have hz : 0 < z := (mul_pos hε hR).trans_le h.lower
  have hw : 0 < w := by dsimp [w]; positivity
  have hb : 0 < b := denominator_pos ε
  have hsl : ε * (x + y) ≤ z * (1 - ε) := by
    have hl := h.lower
    dsimp [ricciEigenScalar3] at hl
    linarith only [hl]
  have hsquare := pow_le_pow_left₀
    (mul_nonneg h.delta_nonneg (add_nonneg h.nonneg1 h.nonneg2)) hsl 2
  have hzcomp : ε ^ 2 * w ≤ b * z ^ 2 := by
    dsimp [w, b]
    nlinarith only [hsquare]
  have hbase : 6 * z ^ 2 * s * d ≤ w * q := fixed_minimum_bound h.ord12 h.ord23 h.nonneg3
  have hmul : w * (6 * ε ^ 2 * s * d) ≤ w * (b * q) := by
    nlinarith only [mul_le_mul_of_nonneg_left hbase hb.le,
      mul_le_mul_of_nonneg_right hzcomp (mul_nonneg hs hd)]
  have hscaled := le_of_mul_le_mul_left hmul hw
  change 6 * ε ^ 2 / b * s * d ≤ q
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_iff₀ hb]
  linarith only [hscaled]
-- End of sharp_quartic_bound

/-- The best constant for all spectra is attained at scalar one with the two
largest Ricci eigenvalues equal and the smallest eigenvalue exactly `ε`. -/
theorem isGreatest_reactionExponent {ε : ℝ} (hε : 0 < ε) (hε3 : ε < 1 / 3) :
    IsGreatest {α : ℝ | ∀ x y z : ℝ, PinchEigen3 x y z ε → 0 < ricciEigenScalar3 x y z →
      α * ricciEigenNormSq3 x y z * tracefreeRicciEigenNormSq3 x y z ≤ hamiltonCubicQ3 x y z}
      (reactionExponent ε) := by
  refine ⟨fun _ _ _ h hR => sharp_quartic_bound h hε hR, ?_⟩
  intro α hα
  let a := (1 - ε) / 2
  have haz : ε < a := by dsimp [a]; linarith
  have hsum : ricciEigenScalar3 a a ε = 1 := by dsimp [a, ricciEigenScalar3]; ring
  have hcone : PinchEigen3 a a ε ε :=
    ⟨le_rfl, haz.le, (hε.trans haz).le, (hε.trans haz).le, hε.le, hε.le, by simp [hsum]⟩
  have hnorm : 0 < ricciEigenNormSq3 a a ε := by unfold ricciEigenNormSq3; positivity
  have hd : 0 < tracefreeRicciEigenNormSq3 a a ε := by
    unfold tracefreeRicciEigenNormSq3 ricciEigenPairwiseGapSq3
    have hdiff := sq_pos_of_pos (sub_pos.mpr haz)
    linarith
  have heq : hamiltonCubicQ3 a a ε =
      reactionExponent ε * ricciEigenNormSq3 a a ε * tracefreeRicciEigenNormSq3 a a ε := by
    dsimp [reactionExponent, hamiltonCubicQ3, ricciEigenNormSq3, ricciEigenScalar3,
      ricciEigenTraceCube3, tracefreeRicciEigenNormSq3, ricciEigenPairwiseGapSq3, a]
    field_simp [(denominator_pos ε).ne']
    ring
  have hbound := hα a a ε hcone (by rw [hsum]; norm_num)
  rw [heq] at hbound
  exact le_of_mul_le_mul_right (le_of_mul_le_mul_right hbound hd) hnorm
-- End of isGreatest_reactionExponent

end RicciFlow.SharpPinchingReaction

/-! # The sharp quartic exponent along a closed three-dimensional Ricci flow

The tensor maximum principle preserves the initial Ricci cone. Its sharp
quartic inequality then makes the weighted trace-free Ricci norm a scalar
subsolution. Both maximum principles are applied to the given smooth flow.
-/

set_option autoImplicit false

open Set Bundle DifferentialGeometry DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Analysis.Parabolic
open DifferentialGeometry.PDE.RicciFlow
open scoped Manifold ContDiff

namespace RicciFlow.SharpPinchingReaction

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {D : RealTimeInterval} {S : SolutionOn (I := I) (M := M) D}

/-- Evaluate the sharp quartic inequality on the Ricci tensor of the actual metric. -/
theorem sharp_reaction_nonneg_at {t ε δ : ℝ} {x : M}
    (hdim : Module.finrank ℝ (TangentSpace I x) = 3)
    (hR : 0 < S.scalar t x) (hε : 0 < ε) (hδ : δ ≤ reactionExponent ε)
    (hcone : TwoTensorNonnegativeAt
      (pinchTensor S.base.metric (twoTensorSecToFamily S.ricci) S.scalar ε t) x) :
    0 ≤ cubicQ S.scalar (ricciNorm S) (ricciCube S) t x -
      δ * ricciNorm S t x * traceFreeRicciNormSq S.scalar (ricciNorm S) t x := by
  classical
  obtain ⟨b, a, c, d, hb, hac, hcd, hdiag⟩ := ricciEigen3_ordered (S.base.metric t)
    (S.ricciAt t x) hdim (ricci_is_symmetric S t x)
  have hscalar : S.scalar t x = ricciEigenScalar3 a c d := by
    apply scalar_eq_diag _ hdiag
    simpa [SolutionOn.scalar_eq_metricTrace] using
      scalarTrace_delta (S.base.metric t) (S.ricciAt t x) hb
  have hric : TwoTensorNonnegativeAt (twoTensorSecToFamily S.ricci t) x := by
    intro v
    have h := hcone v
    change 0 ≤ twoTensorSecToFamily S.ricci t x v v - ε * S.scalar t x *
      (S.base.metric t).inner x v v at h
    exact (mul_nonneg (mul_nonneg hε.le hR.le) (metric_inner_self_nonneg _ _ _)).trans
      (sub_nonneg.mp h)
  have hc := pinchEigen3Unordered_of_pinchTensor_nonneg S hb ⟨hscalar, hdiag.2⟩ hric hcone hε.le
  have hp : PinchEigen3 a c d ε :=
    ⟨hac, hcd, hc.nonneg1, hc.nonneg2, hc.nonneg3, hε.le, hc.lower3⟩
  have hq := sharp_quartic_bound hp hε (hscalar ▸ hR)
  have hd := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hδ (ricciEigenNormSq3_nonneg a c d))
    (tracefreeRicciEigenNormSq3_nonneg a c d)
  have hnorm : ricciNorm S t x = ricciEigenNormSq3 a c d := by
    have hinner := ricciNorm_inner (S.base.metric t) (S.ricciAt t x) b
      (orthonormal_invBasis3 (S.base.metric t) b hb)
    exact hinner.symm.trans (ricciNormAt_diag hdiag)
  have hcube : ricciCube S t x = ricciEigenTraceCube3 a c d :=
    ricciCubeInv_diag (S.base.metric t) hb hdiag
  change 0 ≤ cubicQAt (S.scalar t x) (ricciNorm S t x) (ricciCube S t x) -
    δ * ricciNorm S t x * traceFreeRicciNormSqAt (S.scalar t x) (ricciNorm S t x)
  rw [hscalar, hnorm, hcube, cubicQ_eigen, trace_free_ricci_norm_sq_eigenvalues]
  exact sub_nonneg.mpr (hd.trans hq)
-- End of sharp_reaction_nonneg_at


private theorem continuousOn_sqRicci (hS : IsSolutionOn S) :
    ContinuousOn (fun p : ℝ × M => ricciNorm S p.1 p.2) (D.carrier ×ˢ (univ : Set M)) := by
  have hc := continuous_normSq0S_family S.base.metric (fun t x => S.ricci t x)
    hS.smoothMetric.metricTensor_cont hS.ricciCont
  rw [continuousOn_iff_continuous_domRestrict]
  have hm : Continuous (fun p : D.carrier ×ˢ (univ : Set M) =>
      ((⟨p.1.1, p.2.1⟩ : D.carrier), p.1.2)) :=
    ((continuous_fst.comp continuous_subtype_val).subtype_mk _).prodMk
      (continuous_snd.comp continuous_subtype_val)
  exact (hc.comp hm).congr fun _ => rfl

private theorem positive_scalar_on_domain [I.Boundaryless] [CompactSpace M]
    (hS : IsSolutionOn S) {omega : ℝ} (homega : 0 < omega)
    (hD : D = RealTimeInterval.closedOpen 0 omega homega)
    (hinit : ∀ x : M, 0 < S.scalar 0 x) (t : ℝ) (ht : t ∈ D.carrier) (x : M) :
    0 < S.scalar t x := by
  subst D
  obtain ⟨y, hy⟩ := exists_scalar_le_at_earlier_time_of_compact S hS ht.1
    (fun _ h => ⟨h.1, h.2.trans_lt ht.2⟩) (fun _ h => ⟨h.1, h.2.trans ht.2⟩) x
  exact (hinit y).trans_le hy

variable [CompleteSpace E] [I.Boundaryless] [CompactSpace M]
  [VectorBundle ℝ E (TangentSpace I : M → Type _)]


private theorem sharp_subsolution (hS : IsSmoothSolutionOn S)
    (hdim : ∀ x : M, Module.finrank ℝ (TangentSpace I x) = 3)
    {T ε δ t : ℝ} (hT : 0 < T) (ht : t ∈ Icc 0 T) (htreg : t ∈ D.regular)
    (hslab : Icc 0 T ⊆ D.carrier)
    (hpos : ∀ (τ : D.RegularTime) x, 0 < S.scalar τ x)
    (hε : 0 < ε) (hε3 : ε < 1/3) (hδ0 : 0 < δ) (hδ : δ ≤ reactionExponent ε)
    (x : M) (hcone : TwoTensorNonnegativeAt
      (pinchTensor S.base.metric (twoTensorSecToFamily S.ricci) S.scalar ε t) x) :
    parabolicOperatorWithDrift (flowG S) T (pinchDriftVector (flowG S) S.scalar δ)
      (pinchQuotient S δ) t x ≤ 0 := by
  let τ : D.RegularTime := ⟨t, htreg⟩
  have hR := hpos τ x
  have hs := pinch_evolution_rhs_le_drift (flowG S) S.scalar (ricciNorm S)
    (scalarGradientNormSq S) (ricciGradientCouplingNormSq S)
    (cubicQ S.scalar (ricciNorm S) (ricciCube S)) δ t x hR hδ0
    (hδ.trans_lt (reactionExponent_mem_Ioo hε hε3).2)
    (ricci_gradient_coupling_norm_sq_nonneg S t x) (scalar_gradient_norm_sq_nonneg S t x)
    (trace_free_ricci_norm_sq_nonneg S (fun _ y => hdim y) t x)
    (sharp_reaction_nonneg_at (hdim x) hR hε hδ hcone)
  have hd := ((pinch_quotient_evolution_of_solution (epsilon := δ) S hS.isSolution
    (fun _ y => hdim y) hpos τ x).mono hslab).derivWithin ((uniqueDiffOn_Icc hT) t ht)
  unfold parabolicOperatorWithDrift heatOperatorWithDrift driftTerm pinchQuotient
  rw [hd, ← pinchDriftTerm_eq_inner_drift]
  change _ + _ - (quotLap (flowG S) _ _ _ _ t x + _) ≤ 0
  linarith only [hs]

variable [ContMDiffVectorBundle (∞ : WithTop ℕ∞) E (TangentSpace I : M → Type _) I]

/-- On the actual compact flow the initial weighted pinching constant is preserved for every
specified exponent up to the sharp quartic threshold, including the threshold itself. -/
theorem weighted_quotient_le_initial (hS : IsSmoothSolutionOn S)
    {omega ε δ C : ℝ} (homega : 0 < omega) (hD : D = RealTimeInterval.closedOpen 0 omega homega)
    (hdim : ∀ x : M, Module.finrank ℝ (TangentSpace I x) = 3)
    (hε : 0 < ε) (hε3 : ε < 1/3) (hδ0 : 0 < δ) (hδ : δ ≤ reactionExponent ε)
    (hscalar : ∀ x : M, 0 < S.scalar 0 x)
    (hcone : ∀ (x : M) (v : TangentSpace I x), ε * S.scalar 0 x *
      (S.base.metric 0).inner x v v ≤ ricciTensor (S.base.metric 0) x v v)
    (hC : ∀ x : M, pinchQuotient S δ 0 x ≤ C) :
    ∀ t ∈ D.carrier, ∀ x : M, pinchQuotient S δ t x ≤ C := by
  subst D
  have hpos := positive_scalar_on_domain hS.isSolution homega rfl hscalar
  intro T hT x
  have hslab : Icc 0 T ⊆ Ico 0 omega := fun _ h => ⟨h.1, h.2.trans_lt hT.2⟩
  have hreg : Ioc 0 T ⊆ Ioo 0 omega := fun _ h => ⟨h.1, h.2.trans_lt hT.2⟩
  have hposReg (τ : (RealTimeInterval.closedOpen 0 omega homega).RegularTime) (y : M) :
      0 < S.scalar τ y := hpos τ ⟨τ.2.1.le, τ.2.2⟩ y
  have hpres := pinch_solution_closed hS hT.1 hε3 hdim hslab hreg (by
    intro y v
    apply sub_nonneg.mpr
    exact (hcone y v).trans_eq (metricRicciAt_apply_eq_ricciTensor (S.base.metric 0) y v v).symm)
  have hbound := scalar_subsolution_affine_bound (flowG S) T (pinchDriftVector (flowG S) S.scalar δ)
    (pinchQuotient S δ) C 0 (by
      simpa only [zero_mul, add_zero] using pinchQuotient_slab_continuous_of_ricciNorm S hS
        (epsilon := δ) (C := C) homega rfl hT.2 hpos ((continuousOn_sqRicci hS.isSolution).mono
        (Set.prod_mono hslab Set.Subset.rfl)))
    (fun t ht hp y => ((pinch_quotient_evolution_of_solution (epsilon := δ) S hS.isSolution
      (fun _ z => hdim z) hposReg ⟨t, hreg ⟨hp, ht.2⟩⟩ y).mono hslab).differentiableWithinAt)
    (fun t ht hp => pinchQuotient_space_pos S hS δ hposReg ⟨t, hreg ⟨hp, ht.2⟩⟩)
    (fun t ht hp => pinchQuotient_grad_pos S hS δ hposReg ⟨t, hreg ⟨hp, ht.2⟩⟩)
    hC (fun t ht hp y => sharp_subsolution hS hdim (hp.trans_le ht.2) ht (hreg ⟨hp, ht.2⟩)
      hslab hposReg hε hε3 hδ0 hδ y (hpres t ht y))
  simpa only [zero_mul, add_zero] using hbound T ⟨hT.1, le_rfl⟩ x
-- End of weighted_quotient_le_initial

/-- The squared trace-free Ricci norm obeys the scalar-power estimate throughout the flow,
with the prescribed sharp quartic exponent and a single constant coming from the initial metric. -/
theorem exists_tracefree_bound_at_sharp_exponent (hS : IsSmoothSolutionOn S)
    {omega ε : ℝ} (homega : 0 < omega) (hD : D = RealTimeInterval.closedOpen 0 omega homega)
    (hdim : ∀ x : M, Module.finrank ℝ (TangentSpace I x) = 3)
    (hε : 0 < ε) (hε3 : ε < 1/3) (hscalar : ∀ x : M, 0 < S.scalar 0 x)
    (hcone : ∀ (x : M) (v : TangentSpace I x), ε * S.scalar 0 x *
      (S.base.metric 0).inner x v v ≤ ricciTensor (S.base.metric 0) x v v) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ D.carrier, ∀ x : M,
      traceFreeRicciNormSq S.scalar (ricciNorm S) t x ≤
        C * (S.scalar t x) ^ (2 - reactionExponent ε) := by
  have hz : (0 : ℝ) ∈ D.carrier := by rw [hD]; exact ⟨le_rfl, homega⟩
  obtain ⟨C, hC, hinit⟩ := pinchQuotient_initial_bound S hS (reactionExponent ε) hz hscalar
  have hquot := weighted_quotient_le_initial hS homega hD hdim hε hε3
    (reactionExponent_mem_Ioo hε hε3).1 le_rfl hscalar hcone hinit
  refine ⟨C, hC, ?_⟩
  intro t ht x
  have hR := positive_scalar_on_domain hS.isSolution homega hD hscalar t ht x
  have h := hquot t ht x
  unfold pinchQuotient quotField at h
  rw [Real.rpow_one, Real.rpow_neg hR.le, ← div_eq_mul_inv] at h
  exact (div_le_iff₀ (Real.rpow_pos_of_pos hR _)).mp h
-- End of exists_tracefree_bound_at_sharp_exponent

end RicciFlow.SharpPinchingReaction

/-! # A linear pinching bound for positive Ricci flow in three dimensions

An initial positive Ricci tensor on a smooth closed three-dimensional flow gives
a constant bounding the squared norm of trace-free Ricci by scalar curvature
throughout its lifetime. At a possible new maximum we compare a variable weight
with a touching fixed power and apply Hamilton's fixed-power evolution there.

The final sections calculate an invariant for the curvature reaction ODE and bound
the curvature of every two-plane before a genuine scalar-curvature record.
-/

set_option autoImplicit false


open Set
open DifferentialGeometry.Analysis.Parabolic

namespace RicciFlow.EndpointPinching

/-- The interpolation weight agrees with a constant multiple of `r` to first order in size
at infinity, while recording a finite positive shape parameter at low curvature. -/
noncomputable def weight (p L r : ℝ) : ℝ := (r ^ p + L) ^ (1 / p)

/-- The log-log slope of the weight at a positive supporting value. -/
noncomputable def slope (p L r : ℝ) : ℝ := r ^ p / (r ^ p + L)

theorem slope_mem_Ioo {p L r : ℝ} (hL : 0 < L) (hr : 0 < r) : slope p L r ∈ Ioo 0 1 := by
  have hv := Real.rpow_pos_of_pos hr p
  exact ⟨div_pos hv (add_pos hv hL), (div_lt_one (add_pos hv hL)).mpr (lt_add_of_pos_right _ hL)⟩

theorem self_le_weight {p L r : ℝ} (hp : 0 < p) (hL : 0 ≤ L) (hr : 0 < r) :
    r ≤ weight p L r := by
  calc
    r = (r ^ p) ^ (1 / p) := by
      rw [← Real.rpow_mul hr.le, mul_one_div_cancel hp.ne', Real.rpow_one]
    _ ≤ _ := Real.rpow_le_rpow (Real.rpow_nonneg hr.le _) (le_add_of_nonneg_right hL)
      (by positivity : 0 ≤ 1 / p)

theorem power_supports_weight {p L r s : ℝ} (hp : 0 < p) (hL : 0 < L)
    (hr : 0 < r) (hs : 0 < s) :
    weight p L r * (s / r) ^ slope p L r ≤ weight p L s := by
  let θ := slope p L r
  have hθ := slope_mem_Ioo (p := p) hL hr
  have hrp := Real.rpow_pos_of_pos hr p
  have hsp := Real.rpow_pos_of_pos hs p
  have hsum := add_pos hrp hL
  have ham := Real.geom_mean_le_arith_mean2_weighted (p₁ := (s / r) ^ p) (p₂ := 1)
    hθ.1.le (sub_nonneg.mpr hθ.2.le) (Real.rpow_nonneg (div_pos hs hr).le _) zero_le_one
    (by ring)
  rw [Real.one_rpow, mul_one, mul_one, Real.div_rpow hs.le hr.le] at ham
  have harith : θ * (s ^ p / r ^ p) + (1 - θ) = (s ^ p + L) / (r ^ p + L) := by
    dsimp [θ, slope]
    field_simp [hrp.ne', hsum.ne']
    ring
  rw [← Real.div_rpow hs.le hr.le, ← Real.rpow_mul (div_pos hs hr).le] at ham
  have hpow : (s / r) ^ (p * θ) ≤ (s ^ p + L) / (r ^ p + L) := by
    exact ham.trans_eq (by simpa only [Real.div_rpow hs.le hr.le] using harith)
  have hroot := Real.rpow_le_rpow (Real.rpow_nonneg (div_pos hs hr).le _) hpow
    (by positivity : 0 ≤ 1 / p)
  rw [← Real.rpow_mul (div_pos hs hr).le,
    show (p * θ) * (1 / p) = θ by field_simp,
    Real.div_rpow (add_pos hsp hL).le hsum.le] at hroot
  simpa only [weight, θ, mul_comm] using (le_div_iff₀ (Real.rpow_pos_of_pos hsum _)).mp hroot
-- End of power_supports_weight

/-- A continuous field cannot develop a larger maximum if at every positive spatial maximum
above its initial ceiling it has a touching lower support with nonpositive time derivative. -/
theorem upper_bound_of_lower_support {X : Type*} [TopologicalSpace X] [CompactSpace X]
    {T B : ℝ} (hT : 0 ≤ T) (F : ℝ → X → ℝ)
    (hcont : ContinuousOn (fun z : ℝ × X => F z.1 z.2) (Icc 0 T ×ˢ univ))
    (hinit : ∀ x : X, F 0 x ≤ B)
    (hsupport : ∀ t ∈ Ioc 0 T, ∀ x : X,
      B < F t x → (∀ y : X, F t y ≤ F t x) →
      ∃ (g : ℝ → ℝ) (v : ℝ), (∀ u ∈ Icc 0 T, g u ≤ F u x) ∧ g t = F t x ∧
        HasDerivAt g v t ∧ v ≤ 0) :
    ∀ x : X, F T x ≤ B := by
  intro y
  rcases hT.eq_or_lt with h | ht
  · simpa [← h] using hinit y
  by_contra! hbad
  let a := (F T y - B) / (2 * T)
  have ha : 0 < a := div_pos (sub_pos.mpr hbad) (mul_pos two_pos ht)
  have htilt : a * (2 * T) = F T y - B := div_mul_cancel₀ _ (mul_pos two_pos ht).ne'
  let V (q : ℝ × X) := F q.1 q.2 - a * q.1
  have hc : ContinuousOn V (Icc 0 T ×ˢ univ) :=
    hcont.sub (continuous_const.mul continuous_fst).continuousOn
  obtain ⟨⟨t, x⟩, hm, hmax⟩ := (isCompact_Icc.prod isCompact_univ).exists_isMaxOn
    (show (Icc 0 T ×ˢ (univ : Set X)).Nonempty from ⟨(T, y), ⟨hT, le_rfl⟩, trivial⟩) hc
  have hhigh : B < F t x := by
    have h := hmax (show (T, y) ∈ Icc 0 T ×ˢ (univ : Set X) from ⟨⟨hT, le_rfl⟩, trivial⟩)
    dsimp [V] at h
    nlinarith only [htilt, hbad, h, mul_nonneg ha.le hm.1.1]
  have hpos : 0 < t := lt_of_le_of_ne hm.1.1 fun h => (hinit x).not_gt (h ▸ hhigh)
  have hspatial (z : X) : F t z ≤ F t x := by
    exact (sub_le_sub_iff_right (a * t)).mp (hmax (show (t, z) ∈ _ ×ˢ univ from ⟨hm.1, trivial⟩))
  obtain ⟨g, v, hbelow, heq, hd, hv⟩ := hsupport t ⟨hpos, hm.1.2⟩ x hhigh hspatial
  have htop : IsMaxOn (fun q => g q - a * q) (Icc 0 T) t := by
    intro q hq
    exact (sub_le_sub_right (hbelow q hq) _).trans ((hmax (show (q, x) ∈ _ ×ˢ univ from
      ⟨hq, trivial⟩)).trans_eq (by dsimp [V]; rw [heq]))
  have hl := derivWithin_nonneg_at_Icc_max_of_pos htop.isLocalMaxOn hm.1 hpos
  have hd' := (hd.sub ((hasDerivAt_id t).const_mul a)).hasDerivWithinAt.derivWithin
    (uniqueDiffOn_Icc ht t hm.1)
  change derivWithin (fun q => g q - a * q) (Icc 0 T) t = v - a * 1 at hd'
  rw [hd', mul_one] at hl
  linarith only [hl, hv, ha]
-- End of upper_bound_of_lower_support

end RicciFlow.EndpointPinching

/-! # A variable supporting exponent for the intrinsic Ricci reaction

The improved fixed-exponent estimate controls the distance of the smallest
normalized Ricci eigenvalue from one third. This lets a supporting power
approach exponent one as scalar curvature increases.
-/


open Set Bundle DifferentialGeometry DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.PDE.RicciFlow
open RicciFlow.SharpPinchingReaction
open scoped Manifold ContDiff

namespace RicciFlow.EndpointPinching

/-- A loss in the cone coefficient of order `r⁻ᵖ` is enough for the supporting power. -/
theorem slope_le_reactionExponent {ε b A p r : ℝ} (hε : 0 < ε) (hb : ε ≤ b)
    (hA : 0 ≤ A) (hr : 0 < r) (hgap : (1 / 3 - b) * r ^ p ≤ A) :
    slope p (1 + A / ε ^ 2) r ≤ reactionExponent b := by
  let L := 1 + A / ε ^ 2
  have hεsq := sq_pos_of_pos hε
  have hL : 0 < L := by dsimp [L]; positivity
  have hb0 := hε.trans_le hb
  have hrp := Real.rpow_pos_of_pos hr p
  have hden : 0 < (1 - b) ^ 2 + 2 * b ^ 2 := by positivity
  have he : (1 - b) ^ 2 + 2 * b ^ 2 - 6 * b ^ 2 ≤ 4 * (1 / 3 - b) := by
    nlinarith only [sq_nonneg (b - 1 / 3)]
  have hB : A ≤ ε ^ 2 * L := by
    dsimp [L]
    field_simp [hεsq.ne']
    nlinarith only [hεsq]
  have hsquare := pow_le_pow_left₀ hε.le hb 2
  have hrhs := hB.trans (mul_le_mul_of_nonneg_right hsquare hL.le)
  change r ^ p / (r ^ p + L) ≤ 6 * b ^ 2 / ((1 - b) ^ 2 + 2 * b ^ 2)
  rw [div_le_div_iff₀ (add_pos hrp hL) hden]
  nlinarith only [mul_le_mul_of_nonneg_right he hrp.le, hgap, hrhs, hA]

private theorem gap_times_power_le_sqrt {a b c p C : ℝ}
    (hR : 0 < ricciEigenScalar3 a b c) (hC : 0 ≤ C)
    (hd : tracefreeRicciEigenNormSq3 a b c ≤ C * (ricciEigenScalar3 a b c) ^ (2 - 2 * p)) :
    (1 / 3 - c / ricciEigenScalar3 a b c) * (ricciEigenScalar3 a b c) ^ p ≤ Real.sqrt C := by
  let r := ricciEigenScalar3 a b c
  have hsq : (r / 3 - c) ^ 2 ≤ tracefreeRicciEigenNormSq3 a b c := by
    dsimp [r, ricciEigenScalar3, tracefreeRicciEigenNormSq3, ricciEigenPairwiseGapSq3]
    nlinarith only [sq_nonneg (2 * a - b - c), sq_nonneg (2 * b - a - c)]
  have hprod : (r / 3 - c) ^ 2 * (r ^ p) ^ 2 ≤ C * r ^ 2 := by
    have h := mul_le_mul_of_nonneg_right (hsq.trans hd) (sq_nonneg (r ^ p))
    have he : r ^ (2 - 2 * p) * (r ^ p) ^ 2 = r ^ 2 := by
      rw [← Real.rpow_two (r ^ p), ← Real.rpow_mul hR.le, ← Real.rpow_add hR]
      rw [show (2 : ℝ) - 2 * p + p * 2=2 by ring, Real.rpow_two]
    change _ ≤ C * r ^ (2 - 2 * p) * (r ^ p) ^ 2 at h
    rwa [mul_assoc, he] at h
  have hle : (r / 3 - c) * r ^ p ≤ Real.sqrt C * r := by
    have hz := mul_nonneg (Real.sqrt_nonneg C) hR.le
    apply le_of_sq_le_sq _ hz
    rw [mul_pow, mul_pow, Real.sq_sqrt hC]
    exact hprod
  apply le_of_mul_le_mul_right _ hR
  change (1 / 3 - c / r) * r ^ p * r ≤ Real.sqrt C * r
  have hrr : r ≠ 0 := hR.ne'
  rw [show (1 / 3 - c / r) * r ^ p * r = (r / 3 - c) * r ^ p by field_simp [hrr]]
  exact hle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {D : RealTimeInterval} {S : SolutionOn (I := I) (M := M) D}

/-- Evaluate the supporting power's favorable quartic sign on an actual three-dimensional
Ricci tensor using its cone and any fixed positive-power estimate. -/
theorem supporting_reaction_nonneg {t ε p C : ℝ} {x : M}
    (hdim : Module.finrank ℝ (TangentSpace I x) = 3)
    (hR : 0 < S.scalar t x) (hε : 0 < ε) (hC : 0 ≤ C)
    (hcone : TwoTensorNonnegativeAt
      (pinchTensor S.base.metric (twoTensorSecToFamily S.ricci) S.scalar ε t) x)
    (hd : traceFreeRicciNormSq S.scalar (ricciNorm S) t x ≤ C * (S.scalar t x) ^ (2 - 2 * p)) :
    0 ≤ cubicQ S.scalar (ricciNorm S) (ricciCube S) t x -
      slope p (1 + Real.sqrt C / ε ^ 2) (S.scalar t x) * ricciNorm S t x *
        traceFreeRicciNormSq S.scalar (ricciNorm S) t x := by
  classical
  obtain ⟨b, a, c, d, hb, hac, hcd, hdiag⟩ := ricciEigen3_ordered (S.base.metric t)
    (S.ricciAt t x) hdim (ricci_is_symmetric S t x)
  have hscalar : S.scalar t x = ricciEigenScalar3 a c d := by
    apply scalar_eq_diag _ hdiag
    simpa [SolutionOn.scalar_eq_metricTrace] using
      scalarTrace_delta (S.base.metric t) (S.ricciAt t x) hb
  have hric : TwoTensorNonnegativeAt (twoTensorSecToFamily S.ricci t) x := by
    intro v
    exact (mul_nonneg (mul_nonneg hε.le hR.le) (metric_inner_self_nonneg _ _ _)).trans
      (sub_nonneg.mp (hcone v))
  have hc := pinchEigen3Unordered_of_pinchTensor_nonneg S hb ⟨hscalar, hdiag.2⟩ hric hcone hε.le
  have hnorm : ricciNorm S t x = ricciEigenNormSq3 a c d := by
    have hinner := ricciNorm_inner (S.base.metric t) (S.ricciAt t x) b
      (orthonormal_invBasis3 (S.base.metric t) b hb)
    exact hinner.symm.trans (ricciNormAt_diag hdiag)
  have hcube : ricciCube S t x = ricciEigenTraceCube3 a c d :=
    ricciCubeInv_diag (S.base.metric t) hb hdiag
  let r := ricciEigenScalar3 a c d
  have hr : 0 < r := by rwa [hscalar] at hR
  have hmin : ε ≤ d / r := (le_div_iff₀ hr).mpr hc.lower3
  have hfrac := hε.trans_le hmin
  have hp : PinchEigen3 a c d (d / r) :=
    ⟨hac, hcd, hc.nonneg1, hc.nonneg2, hc.nonneg3, hfrac.le, (div_mul_cancel₀ d hr.ne').le⟩
  change traceFreeRicciNormSqAt _ _ ≤ _ at hd
  rw [hscalar, hnorm, trace_free_ricci_norm_sq_eigenvalues] at hd
  have hsl := slope_le_reactionExponent hε hmin (Real.sqrt_nonneg C) hr
    (gap_times_power_le_sqrt hr hC hd)
  have hq := sharp_quartic_bound hp hfrac hr
  have hle := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hsl (ricciEigenNormSq3_nonneg a c d))
    (tracefreeRicciEigenNormSq3_nonneg a c d)
  change 0 ≤ cubicQAt (S.scalar t x) (ricciNorm S t x) (ricciCube S t x) -
    _ * ricciNorm S t x * traceFreeRicciNormSqAt (S.scalar t x) (ricciNorm S t x)
  rw [hscalar, hnorm, hcube, cubicQ_eigen, trace_free_ricci_norm_sq_eigenvalues]
  exact sub_nonneg.mpr (hle.trans hq)
-- End of supporting_reaction_nonneg

end RicciFlow.EndpointPinching

/-! # The linear scalar-curvature bound for the squared trace-free Ricci norm

The variable weight is touched at a possible new spacetime maximum by one
of Hamilton's ordinary fixed powers. We use its actual flow evolution only
at that contact. This avoids differentiating the least Ricci eigenvalue.
-/


open Set Bundle Filter DifferentialGeometry DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Analysis.Parabolic
open RicciFlow.SharpPinchingReaction
open scoped Manifold ContDiff Topology

namespace RicciFlow.EndpointPinching

private theorem continuous_first_slice {X : Type*} [TopologicalSpace X]
    {K : Set ℝ} {F : ℝ → X → ℝ} (h : ContinuousOn (fun q : ℝ × X => F q.1 q.2) (K ×ˢ univ))
    (h0 : (0 : ℝ) ∈ K) : Continuous (F 0) := by
  have hmap : Continuous (fun x : X => ((0 : ℝ), x)) := continuous_const.prodMk continuous_id
  have hmem (x : X) : ((0 : ℝ), x) ∈ K ×ˢ (univ : Set X) := ⟨h0, trivial⟩
  exact h.comp_continuous hmap hmem

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {D : RealTimeInterval} {S : SolutionOn (I := I) (M := M) D}

/-- The variable weight times the squared relative Ricci defect on a time slice. -/
noncomputable def weightedDefect (S : SolutionOn (I := I) (M := M) D)
    (p L t : ℝ) (x : M) : ℝ :=
  weight p L (S.scalar t x) * (traceFreeRicciNormSq S.scalar (ricciNorm S) t x / (S.scalar t x) ^ 2)

private theorem fixedPower_eq (θ t : ℝ) (x : M) (hr : 0 < S.scalar t x) :
    pinchQuotient S θ t x = (S.scalar t x) ^ θ *
      (traceFreeRicciNormSq S.scalar (ricciNorm S) t x / (S.scalar t x) ^ 2) := by
  unfold pinchQuotient quotField
  rw [Real.rpow_one, show - (2 - θ) = θ + (-2) by ring, Real.rpow_add hr,
    Real.rpow_neg hr.le, Real.rpow_two]
  ring

private theorem support_le (p L r t : ℝ) (x : M) (hp : 0 < p) (hL : 0 < L) (hr : 0 < r)
    (hs : 0 < S.scalar t x) (hd : 0 ≤ traceFreeRicciNormSq S.scalar (ricciNorm S) t x) :
    weight p L r / r ^ (slope p L r) * pinchQuotient S (slope p L r) t x ≤
      weightedDefect S p L t x := by
  rw [fixedPower_eq _ _ _ hs, weightedDefect]
  have h := power_supports_weight hp hL hr hs
  rw [Real.div_rpow hs.le hr.le] at h
  convert mul_le_mul_of_nonneg_right h (div_nonneg hd (sq_nonneg (S.scalar t x))) using 1
  ring

private theorem support_eq (p L t : ℝ) (x : M) (hr : 0 < S.scalar t x) :
    let r := S.scalar t x
    weight p L r / r ^ (slope p L r) * pinchQuotient S (slope p L r) t x =
      weightedDefect S p L t x := by
  dsimp only
  rw [fixedPower_eq _ _ _ hr, weightedDefect, ← mul_assoc,
    div_mul_cancel₀ _ (Real.rpow_pos_of_pos hr _).ne']

private theorem continuousOn_weightedDefect (hS : IsSolutionOn S) (p L : ℝ) (hL : 0 < L)
    (hpos : ∀ t ∈ D.carrier, ∀ x : M, 0 < S.scalar t x) :
    ContinuousOn (fun q : ℝ × M => weightedDefect S p L q.1 q.2) (D.carrier ×ˢ univ) := by
  have hn : ContinuousOn (fun q : ℝ × M => ricciNorm S q.1 q.2) (D.carrier ×ˢ univ) := by
    have hc := continuous_normSq0S_family S.base.metric (fun t x => S.ricci t x)
      hS.smoothMetric.metricTensor_cont hS.ricciCont
    rw [continuousOn_iff_continuous_domRestrict]
    have hm : Continuous (fun q : D.carrier ×ˢ (univ : Set M) =>
        ((⟨q.1.1, q.2.1⟩ : D.carrier), q.1.2)) :=
      ((continuous_fst.comp continuous_subtype_val).subtype_mk _).prodMk
        (continuous_snd.comp continuous_subtype_val)
    exact (hc.comp hm).congr fun _ => rfl
  have hs := hS.scalarCont
  have hd := hn.sub ((hs.pow 2).mul (continuousOn_const (c := (3 : ℝ)⁻¹)))
  have hw := ((hs.rpow_const (p := p) (fun q h => Or.inl (hpos _ h.1 q.2).ne')).add
    (continuousOn_const (c := L))).rpow_const (p := 1 / p) (fun q h =>
      Or.inl (add_pos (Real.rpow_pos_of_pos (hpos _ h.1 q.2) p) hL).ne')
  exact hw.mul (hd.div (hs.pow 2) (fun q h => (sq_pos_of_pos (hpos _ h.1 q.2)).ne'))

variable [I.Boundaryless] [CompleteSpace E] [CompactSpace M]
  [VectorBundle ℝ E (TangentSpace I : M → Type _)]

private theorem supporting_power_time_deriv (hS : IsSmoothSolutionOn S)
    (hdim : ∀ y : M, Module.finrank ℝ (TangentSpace I y) = 3)
    (hpos : ∀ (q : D.RegularTime) y, 0 < S.scalar q y)
    (q : D.RegularTime) (x : M) {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (hmax : ∀ y : M, pinchQuotient S θ q y ≤ pinchQuotient S θ q x)
    (hq : 0 ≤ cubicQ S.scalar (ricciNorm S) (ricciCube S) q x -
      θ * ricciNorm S q x * traceFreeRicciNormSq S.scalar (ricciNorm S) q x) :
    ∃ v : ℝ, HasDerivAt (fun t => pinchQuotient S θ t x) v q ∧ v ≤ 0 := by
  let G := flowG S
  let f := pinchQuotient S θ q
  have hdiff := pinchQuotient_space_pos S hS θ hpos q
  have hgrad := pinchQuotient_grad_pos S hS θ hpos q x
  have hloc : IsLocalMax f x := Filter.Eventually.of_forall hmax
  have hlap := laplacianAt_nonpos_at_spatial_max_of_isInteriorPoint G (q : ℝ) hloc
    BoundarylessManifold.isInteriorPoint (hdiff x) (Filter.Eventually.of_forall hdiff) hgrad
  have hz := gradientFun_eq_zero_at_spatial_min (G.metric q) hloc.neg (hdiff x).neg
  change gradientFun (G.metric q) (-f) x = 0 at hz
  rw [gradientFun_neg _ (f := f) (hdiff x), neg_eq_zero] at hz
  have hdrift : pinchDriftTerm G S.scalar (ricciNorm S) θ q x = 0 := by
    rw [pinchDriftTerm_eq_inner_drift]
    change (G.metric q).inner x _ (gradientFun (G.metric q) f x) = 0
    rw [hz, map_zero]
  have hreaction := pinch_evolution_rhs_le_drift G S.scalar (ricciNorm S)
    (scalarGradientNormSq S) (ricciGradientCouplingNormSq S)
    (cubicQ S.scalar (ricciNorm S) (ricciCube S)) θ q x (hpos q x) hθ0 hθ1
    (ricci_gradient_coupling_norm_sq_nonneg S q x) (scalar_gradient_norm_sq_nonneg S q x)
    (trace_free_ricci_norm_sq_nonneg S (fun _ y => hdim y) q x) hq
  have he := (pinch_quotient_evolution_of_solution (epsilon := θ) S hS.isSolution
    (fun _ y => hdim y) hpos q x).hasDerivAt (D.regular_mem_nhds q.2)
  exact ⟨_, he, add_nonpos hlap (hreaction.trans hdrift.le)⟩


variable [ContMDiffVectorBundle (∞ : WithTop ℕ∞) E (TangentSpace I : M → Type _) I]

omit [VectorBundle ℝ E (TangentSpace I : M → Type _)]
  [ContMDiffVectorBundle (∞ : WithTop ℕ∞) E (TangentSpace I : M → Type _) I] in
private theorem positive_scalar_from_zero (hS : IsSmoothSolutionOn S)
    {omega : ℝ} (homega : 0 < omega) (hD : D = RealTimeInterval.closedOpen 0 omega homega)
    (hscalar : ∀ x : M, 0 < S.scalar 0 x) :
    ∀ t ∈ D.carrier, ∀ x : M, 0 < S.scalar t x := by
  subst D
  intro t ht x
  obtain ⟨y, hy⟩ := exists_scalar_le_at_earlier_time_of_compact S hS.isSolution ht.1
    (fun _ h => ⟨h.1, h.2.trans_lt ht.2⟩) (fun _ h => ⟨h.1, h.2.trans ht.2⟩) x
  exact (hscalar y).trans_le hy

/-- The endpoint constant can be prescribed entirely at time zero. The two initial
ceilings bound the ordinary fixed power and the supported variable weight respectively. -/
theorem linear_tracefree_bound_of_initial_ceilings (hS : IsSmoothSolutionOn S)
    {omega ε : ℝ} (homega : 0 < omega) (hD : D = RealTimeInterval.closedOpen 0 omega homega)
    (hdim : ∀ x : M, Module.finrank ℝ (TangentSpace I x) = 3)
    (hε : 0 < ε) (hε3 : ε < 1 / 3) (hscalar : ∀ x : M, 0 < S.scalar 0 x)
    (hcone : ∀ (x : M) (v : TangentSpace I x), ε * S.scalar 0 x *
      (S.base.metric 0).inner x v v ≤ ricciTensor (S.base.metric 0) x v v)
    {C B : ℝ} (hC : 0 ≤ C)
    (hCinit : ∀ x : M, pinchQuotient S (reactionExponent ε) 0 x ≤ C)
    (hinit : ∀ x : M, weightedDefect S (reactionExponent ε / 2)
      (1 + Real.sqrt C / ε ^ 2) 0 x ≤ B) :
    ∀ t ∈ D.carrier, ∀ x : M,
      traceFreeRicciNormSq S.scalar (ricciNorm S) t x ≤ B * S.scalar t x := by
  subst D
  let p := reactionExponent ε / 2
  have hp : 0 < p := half_pos (reactionExponent_mem_Ioo hε hε3).1
  let L := 1 + Real.sqrt C / ε ^ 2
  have hL : 0 < L := by dsimp [L]; positivity
  have hpos := positive_scalar_from_zero hS homega rfl hscalar
  have hquot := weighted_quotient_le_initial hS homega rfl hdim hε hε3
    (reactionExponent_mem_Ioo hε hε3).1 le_rfl hscalar hcone hCinit
  have hpin (t : ℝ) (ht : t ∈ Ico 0 omega) (z : M) :
      traceFreeRicciNormSq S.scalar (ricciNorm S) t z ≤
        C * (S.scalar t z) ^ (2 - reactionExponent ε) := by
    have h := hquot t ht z
    have hr := hpos t ht z
    unfold pinchQuotient quotField at h
    rw [Real.rpow_one, Real.rpow_neg hr.le, ← div_eq_mul_inv] at h
    exact (div_le_iff₀ (Real.rpow_pos_of_pos hr _)).mp h
  have hc := continuousOn_weightedDefect hS.isSolution p L hL hpos
  intro T hT y
  have hslab : Icc 0 T ⊆ Ico 0 omega := fun _ h => ⟨h.1, h.2.trans_lt hT.2⟩
  have hreg : Ioc 0 T ⊆ Ioo 0 omega := fun _ h => ⟨h.1, h.2.trans_lt hT.2⟩
  have hposReg (q : (RealTimeInterval.closedOpen 0 omega homega).RegularTime) (x : M) :
      0 < S.scalar q x := hpos q ⟨q.2.1.le, q.2.2⟩ x
  have hpres := pinch_solution_closed hS hT.1 hε3 hdim hslab hreg (by
    intro x v
    exact sub_nonneg.mpr ((hcone x v).trans_eq
      (metricRicciAt_apply_eq_ricciTensor (S.base.metric 0) x v v).symm))
  have hnonneg (t : ℝ) (x : M) := trace_free_ricci_norm_sq_nonneg S (fun _ z => hdim z) t x
  have hb := upper_bound_of_lower_support hT.1 (weightedDefect S p L)
    (hc.mono (Set.prod_mono hslab Set.Subset.rfl)) hinit (by
      intro t ht x _hhigh hmax
      let r := S.scalar t x
      have hr : 0 < r := hpos t (hslab ⟨ht.1.le, ht.2⟩) x
      let θ := slope p L r
      let c := weight p L r / r ^ θ
      have hcpos : 0 < c := div_pos (Real.rpow_pos_of_pos
        (add_pos (Real.rpow_pos_of_pos hr p) hL) _) (Real.rpow_pos_of_pos hr θ)
      have heq : c * pinchQuotient S θ t x = weightedDefect S p L t x := support_eq p L t x hr
      have hbelow (u : ℝ) (hu : u ∈ Icc 0 T) (z : M) :
          c * pinchQuotient S θ u z ≤ weightedDefect S p L u z :=
        support_le p L r u z hp hL hr (hpos u (hslab hu) z) (hnonneg u z)
      have hmaxQ (z : M) : pinchQuotient S θ t z ≤ pinchQuotient S θ t x :=
        le_of_mul_le_mul_left ((hbelow t ⟨ht.1.le, ht.2⟩ z).trans
          ((hmax z).trans_eq heq.symm)) hcpos
      have hδ := slope_mem_Ioo (p := p) hL hr
      have hreact := supporting_reaction_nonneg (hdim x) hr hε hC (hpres t ⟨ht.1.le, ht.2⟩ x)
        (p := p) (by
          rw [show 2 - 2 * p = 2 - reactionExponent ε by dsimp [p]; ring]
          exact hpin t (hslab ⟨ht.1.le, ht.2⟩) x)
      obtain ⟨v, hv, hv0⟩ := supporting_power_time_deriv hS hdim hposReg
        ⟨t, hreg ht⟩ x hδ.1 hδ.2 hmaxQ hreact
      exact ⟨fun u => c * pinchQuotient S θ u x, c * v, (fun u hu => hbelow u hu x),
        heq, hv.const_mul c, mul_nonpos_of_nonneg_of_nonpos hcpos.le hv0⟩) y
  have hr := hpos T hT y
  have hcomp := mul_le_mul_of_nonneg_right (self_le_weight hp hL.le hr)
    (div_nonneg (hnonneg T y) (sq_nonneg (S.scalar T y)))
  change weight p L (S.scalar T y) * _ ≤ B at hb
  have h := hcomp.trans hb
  rw [show S.scalar T y * (traceFreeRicciNormSq S.scalar (ricciNorm S) T y / (S.scalar T y) ^ 2) =
    traceFreeRicciNormSq S.scalar (ricciNorm S) T y / S.scalar T y by field_simp] at h
  exact (div_le_iff₀ hr).mp h
-- End of linear_tracefree_bound_of_initial_ceilings

/-- On every smooth closed three-dimensional flow with a positive initial Ricci cone, the
squared trace-free Ricci norm stays below a fixed multiple of the scalar curvature. -/
theorem exists_linear_tracefree_bound_of_cone (hS : IsSmoothSolutionOn S)
    {omega ε : ℝ} (homega : 0 < omega) (hD : D = RealTimeInterval.closedOpen 0 omega homega)
    (hdim : ∀ x : M, Module.finrank ℝ (TangentSpace I x) = 3)
    (hε : 0 < ε) (hε3 : ε < 1 / 3) (hscalar : ∀ x : M, 0 < S.scalar 0 x)
    (hcone : ∀ (x : M) (v : TangentSpace I x), ε * S.scalar 0 x *
      (S.base.metric 0).inner x v v ≤ ricciTensor (S.base.metric 0) x v v) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ t ∈ D.carrier, ∀ x : M,
      traceFreeRicciNormSq S.scalar (ricciNorm S) t x ≤ B * S.scalar t x := by
  have hz : (0 : ℝ) ∈ D.carrier := by rw [hD]; exact ⟨le_rfl, homega⟩
  obtain ⟨C, hC, hCinit⟩ := pinchQuotient_initial_bound S hS (reactionExponent ε) hz hscalar
  let p := reactionExponent ε / 2
  let L := 1 + Real.sqrt C / ε ^ 2
  have hL : 0 < L := by dsimp [L]; positivity
  have hpos := positive_scalar_from_zero hS homega hD hscalar
  have hc := continuousOn_weightedDefect hS.isSolution p L hL hpos
  have h0 := continuous_first_slice hc hz
  obtain ⟨B, hB, hinit⟩ := compact_nonneg_upper_bound _ h0
  exact ⟨B, hB, linear_tracefree_bound_of_initial_ceilings hS homega hD hdim hε hε3
    hscalar hcone hC hCinit hinit⟩
-- End of exists_linear_tracefree_bound_of_cone


/-- Positive Ricci curvature of the initial metric suffices for the linear pinching estimate.
The constant may depend on the initial metric. No curvature blow-up or convergence is assumed. -/
theorem exists_linear_tracefree_bound (hS : IsSmoothSolutionOn S)
    {omega : ℝ} (homega : 0 < omega) (hD : D = RealTimeInterval.closedOpen 0 omega homega)
    (hdim : ∀ x : M, Module.finrank ℝ (TangentSpace I x) = 3)
    (hpos : ∀ (x : M) (v : TangentSpace I x), v ≠ 0 → 0 < ricciTensor (S.base.metric 0) x v v) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ t ∈ D.carrier, ∀ x : M,
      traceFreeRicciNormSq S.scalar (ricciNorm S) t x ≤ B * S.scalar t x := by
  classical
  by_cases hn : Nonempty M
  · let : Nonempty M := hn
    have hz : (0 : ℝ) ∈ D.carrier := by rw [hD]; exact ⟨le_rfl, homega⟩
    have hrc : RicciPosInitial (twoTensorSecToFamily S.ricci) := by
      intro x v hv
      exact (hpos x v hv).trans_eq (metricRicciAt_apply_eq_ricciTensor (S.base.metric 0) x v v).symm
    obtain ⟨ε, hε, hε3, hcone⟩ := pinchInitialLt_pos (initialMetricRicciDataOfSolution S)
      (initialMetricRicciDataOfSolution_positive S hrc)
      (initial_scalar_curvature_continuous_of_solution S hS.isSolution hz)
    apply exists_linear_tracefree_bound_of_cone hS homega hD hdim hε hε3
    · intro x
      exact metricTrace_pos_of_posDef (S.base.metric 0) (S.ricciAt 0 x) (hdim x) (hrc x)
    · intro x v
      exact (sub_nonneg.mp (hcone x v)).trans_eq
        (metricRicciAt_apply_eq_ricciTensor (S.base.metric 0) x v v)
  · exact ⟨0, le_rfl, fun _ _ x => (hn ⟨x⟩).elim⟩
-- End of exists_linear_tracefree_bound

end RicciFlow.EndpointPinching

/-! # An equality trajectory for the spatially homogeneous reaction ODE -/


namespace RicciFlow.EndpointPinching

/-- When two larger Ricci eigenvalues coincide, the spatially undifferentiated reaction gives
closed equations for scalar curvature and for the least eigenvalue as a fraction of it. -/
theorem two_equal_reaction_derivatives {x z : ℝ → ℝ} {t : ℝ}
    (hr : 0 < 2 * x t + z t)
    (hx : HasDerivAt x (x t * (x t + z t) + (x t - z t) ^ 2) t)
    (hz : HasDerivAt z (2 * x t * z t) t) :
    let r := 2 * x t + z t
    let q := z t / r
    HasDerivAt (fun s => 2 * x s + z s) (r ^ 2 * (1 - 2 * q + 3 * q ^ 2)) t ∧
      HasDerivAt (fun s => z s / (2 * x s + z s)) (q ^ 2 * r * (1 - 3 * q)) t := by
  dsimp only
  have h := (hx.const_mul 2).add hz
  constructor
  · convert h using 1
    field_simp [hr.ne']
    ring
  · convert hz.div h hr.ne' using 1
    simp only [Pi.add_apply]
    field_simp [hr.ne']
    ring
-- End of two_equal_reaction_derivatives

/-- The logarithm of the first integral on this nonround ODE branch has zero time derivative. -/
theorem reaction_log_integral_deriv {r q : ℝ → ℝ} {t : ℝ}
    (hr : 0 < r t) (hq : 0 < q t) (hthird : q t < 1 / 3)
    (hdr : HasDerivAt r ((r t) ^ 2 * (1 - 2 * q t + 3 * (q t) ^ 2)) t)
    (hdq : HasDerivAt q ((q t) ^ 2 * r t * (1 - 3 * q t)) t) :
    HasDerivAt (fun s => Real.log (r s) - Real.log (q s) + (q s)⁻¹ +
      2 * Real.log (1 - 3 * q s)) 0 t := by
  have hgap : 0 < 1 - 3 * q t := by linarith
  have hg := (hasDerivAt_const t (1 : ℝ)).sub (hdq.const_mul 3)
  have h := (((hdr.log hr.ne').sub (hdq.log hq.ne')).add (hdq.inv hq.ne')).add
    ((hg.log hgap.ne').const_mul 2)
  convert h using 1
  simp only [Pi.sub_apply]
  have hstep : 1 - q t * 3 ≠ 0 := by simpa only [mul_comm] using hgap.ne'
  field_simp [hr.ne', hq.ne', hgap.ne', hstep]
  ring
-- End of reaction_log_integral_deriv

end RicciFlow.EndpointPinching

/-! # Uniform curvature bounds before each actual scalar record -/


open Set Bundle DifferentialGeometry DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.PDE.RicciFlow
open scoped Manifold ContDiff

namespace RicciFlow.EndpointPinching

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {D : RealTimeInterval} {S : SolutionOn (I := I) (M := M) D}

/-- The geometric trace-free Ricci tensor squared uses exactly the scalar expression in
Hamilton's evolution. Constant rescaling multiplies it by the reciprocal square of the scale. -/
theorem record_tensor_defect_scaling {τ Q : ℝ} (hτ : τ ∈ D.carrier) (hQ : 0 < Q)
    (s : ℝ) (x : M) (hdim : Module.finrank ℝ (TangentSpace I x) = 3) :
    let g := (parabolicSolution S τ Q hQ hτ).base.metric s
    normSq0S g x 2 (metricRicciAt g x - (metricScalarAt g x / 3) • metricTensorField g x) =
      Q⁻¹ ^ 2 * traceFreeRicciNormSq S.scalar (ricciNorm S) (parabolicTime τ Q s) x := by
  let Y := parabolicSolution S τ Q hQ hτ
  let g := Y.base.metric s
  change normSq0S g x 2 _ = _
  rw [DimensionThree.normSq_traceFreeRicci_eq_in_dimension_three g x hdim]
  change traceFreeRicciNormSq Y.scalar (ricciNorm Y) s x = _
  simp only [Y, traceFreeRicciNormSq, traceFreeRicciNormSqOf, traceFreeRicciNormSqAtOf,
    parabolicSolution_scalar, parabolicSolution_ricciNorm]
  ring
-- End of record_tensor_defect_scaling

variable [I.Boundaryless] [CompleteSpace E] [CompactSpace M]
  [VectorBundle ℝ E (TangentSpace I : M → Type _)]
  [ContMDiffVectorBundle (∞ : WithTop ℕ∞) E (TangentSpace I : M → Type _) I]

/-- On every scalar-record interval, one constant chosen before the record bounds the norm
of the actual trace-free Ricci tensor and the curvature error of every independent plane. -/
theorem every_record_curvature_bounds (hS : IsSmoothSolutionOn S)
    {omega : ℝ} (homega : 0 < omega) (hD : D = RealTimeInterval.closedOpen 0 omega homega)
    (hdim : ∀ x : M, Module.finrank ℝ (TangentSpace I x) = 3)
    (hpos : ∀ (x : M) (v : TangentSpace I x), v ≠ 0 → 0 < ricciTensor (S.base.metric 0) x v v) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {τ Q : ℝ} (hτ : τ ∈ D.carrier) (hQ : 0 < Q) (p : M),
      S.scalar τ p = Q → (∀ t ∈ Icc 0 τ, ∀ z : M, S.scalar t z ≤ Q) →
      let Y := parabolicSolution S τ Q hQ hτ
      Y.scalar 0 p = 1 ∧ ∀ s ∈ Icc (-(Q * τ)) 0, ∀ x : M,
        let g := Y.base.metric s
        let d := normSq0S g x 2
          (metricRicciAt g x - (metricScalarAt g x / 3) • metricTensorField g x)
        d ≤ B * metricScalarAt g x / Q ∧ √d ≤ √(B / Q) ∧
          ∀ (v w : TangentSpace I x), LinearIndependent ℝ ![v, w] →
            |sectionalCurvature g x v w - metricScalarAt g x / 6| ≤ √(2 * B / (3 * Q)) := by
  obtain ⟨B, hB, hbound⟩ := exists_linear_tracefree_bound hS homega hD hdim hpos
  refine ⟨B, hB, ?_⟩
  intro τ Q hτ hQ p hmark hrecord
  let Y := parabolicSolution S τ Q hQ hτ
  constructor
  · simp only [parabolicSolution_scalar, parabolicTime_zero, hmark, inv_mul_cancel₀ hQ.ne']
  intro s hs x
  let t := parabolicTime τ Q s
  have ht : t ∈ Icc 0 τ := by
    have hlo : -τ ≤ s / Q := (le_div_iff₀ hQ).mpr (by nlinarith only [hs.1])
    have hhi := div_nonpos_of_nonpos_of_nonneg hs.2 hQ.le
    change 0 ≤ τ + s / Q ∧ τ + s / Q ≤ τ
    constructor <;> linarith only [hlo, hhi]
  have hmem : t ∈ D.carrier := by
    rw [hD] at hτ ⊢
    exact ⟨ht.1, ht.2.trans_lt hτ.2⟩
  let g := Y.base.metric s
  let d := normSq0S g x 2
    (metricRicciAt g x - (metricScalarAt g x / 3) • metricTensorField g x)
  have hscalar : metricScalarAt g x = Q⁻¹ * S.scalar t x := by
    change Y.scalar s x = _
    simp only [Y, t, parabolicSolution_scalar]
  have hstrong : d ≤ B * metricScalarAt g x / Q := by
    change normSq0S g x 2 _ ≤ _
    rw [record_tensor_defect_scaling hτ hQ s x (hdim x), hscalar]
    calc
      _ ≤ Q⁻¹ ^ 2 * (B * S.scalar t x) :=
        mul_le_mul_of_nonneg_left (hbound t hmem x) (sq_nonneg _)
      _ = _ := by ring
  have hunit : metricScalarAt g x ≤ 1 := by
    rw [hscalar, mul_comm, ← div_eq_mul_inv]
    exact (div_le_one hQ).mpr (hrecord t ht x)
  have hd : d ≤ B / Q := hstrong.trans
    (div_le_div_of_nonneg_right ((mul_le_mul_of_nonneg_left hunit hB).trans_eq (mul_one B)) hQ.le)
  refine ⟨hstrong, Real.sqrt_le_sqrt hd, ?_⟩
  intro v w hvw
  have hp := DimensionThree.sectionalDefect_sq_le_two_thirds_of_independent g x (hdim x) v w hvw
  have hsq : (sectionalCurvature g x v w - metricScalarAt g x / 6) ^ 2 ≤ 2 * B / (3 * Q) := by
    calc
      _ ≤ 2 / 3 * d := hp
      _ ≤ 2 / 3 * (B / Q) := mul_le_mul_of_nonneg_left hd (by norm_num)
      _ = _ := by field_simp
  simpa only [Real.sqrt_sq_eq_abs] using Real.sqrt_le_sqrt hsq
-- End of every_record_curvature_bounds

end RicciFlow.EndpointPinching
