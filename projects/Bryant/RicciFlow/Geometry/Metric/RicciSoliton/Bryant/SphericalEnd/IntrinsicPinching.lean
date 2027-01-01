/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Approximation.RicciDeviation
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Approximation.FrameRepresentation

/-! # Initial cylindrical Ricci pinching without a marked round limit

For the Hamilton normalization, the squared Brendle deviation can be expressed in
terms of scalar curvature, the squared Ricci norm and the derivative of scalar
curvature along the gradient. Hamilton's scalar equation then supplies the
qualitative pinching directly from the two intrinsic cylindrical ratios.
-/

noncomputable section
open Filter Manifold
open scoped ContDiff Manifold Topology
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
namespace BryantBlueprint
local notation "I₄" => 𝓘(ℝ, Euc 4)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (Euc 4) M] [IsManifold I₄ ∞ M]
  [T3Space M] {g : SmoothRiemannianMetric I₄ M} {f : C^∞⟮I₄, M; ℝ⟯}

private theorem deviation_matrix_norm (A : FrameMatrix) (q R : ℝ)
    (htr : R = ∑ i, A i i) :
    let D (i j : Fin 4) := 3 * A i j - R * ((if i = j then 1 else 0) -
      (if i = 0 then q else 0) * (if j = 0 then q else 0))
    frameInner D D = 9 * frameInner A A +
      R ^ 2 * (q ^ 4 - 2 * q ^ 2 - 2) + 6 * R * (q ^ 2 * A 0 0) := by
  simp only [Fin.sum_univ_four] at htr
  dsimp only
  norm_num [frameInner, Fin.sum_univ_four]
  linear_combination 6 * R * htr

/-- Pointwise identity for the true norm in dimension four at any regular point
of the potential. -/
theorem PositiveSolitonChart.normSq_brendleDeviation (hs : PositiveSolitonChart g f)
    (x : M) (hx : gradFun g f x ≠ 0) :
    let R := metricScalarAt g x
    normSq0S g x 2 (brendleDeviation g f x) = 9 * normSq0S g x 2 (metricRicciAt g x) +
      R ^ 2 * (R ^ 2 - 3) - 3 * R * mvfderiv I₄ (metricScalarAt g) x (gradFun g f x) := by
  obtain ⟨q, e, _, hq, he, hX⟩ := BryantComparison.exists_gradient_frame (g := g) (f := f) x hx
  let A := tensorFrameEntries e (metricRicciAt g x)
  let R := metricScalarAt g x
  have hA (i j : Fin 4) : A i j = ricciTensor g x (e i) (e j) :=
    metricRicciAt_apply_eq_ricciTensor g x _ _
  have htr : R = ∑ i, A i i := by
    simp_rw [hA]
    exact metricScalarAt_eq_orthonormal_trace g x e he
  have hslot (i : Fin 4) : g.inner x (gradFun g f x) (e i) = if i = 0 then q else 0 := by
    rw [hX, map_smul, smul_apply, smul_eq_mul, he]
    by_cases hi : i = 0
    · subst i; simp
    · simp [hi, Ne.symm hi]
  have hD : tensorFrameEntries e (brendleDeviation g f x) = fun i j =>
      3 * A i j - R * ((if i = j then 1 else 0) -
        (if i = 0 then q else 0) * (if j = 0 then q else 0)) := by
    funext i j
    exact (brendleDeviation_apply x (e i) (e j)).trans (by rw [he, hslot, hslot, hA])
  have hE : q ^ 2 = 1 - R := by linarith only [hq, hs.hamilton x]
  have hRc : ricciTensor g x (gradFun g f x) (gradFun g f x) = q ^ 2 * A 0 0 := by
    rw [hX, hA, map_smul, smul_eq_mul, map_smul, smul_apply, smul_eq_mul]
    ring
  have hd := BryantComparison.Local.scalar_differential hs x (gradFun g f x)
  change mvfderiv I₄ (metricScalarAt g) x (gradFun g f x) = _ at hd
  rw [hRc] at hd
  rw [normSq0S_eq_frameInner e he, hD, deviation_matrix_norm A q R htr,
    normSq0S_eq_frameInner e he, hd]
  change _ = 9 * frameInner A A + R ^ 2 * (R ^ 2 - 3) - _
  linear_combination R ^ 2 * (q ^ 2 - 1 - R) * hE

/-- The scale-invariant squared deviation tends to zero from scalar and Ricci
curvature invariants alone, on any filter where the three cylinder limits hold. -/
theorem PositiveSolitonChart.brendleDeviation_ratio_tendsto_zero
    (hs : PositiveSolitonChart g f) {l : Filter M}
    (hR : Tendsto (metricScalarAt g) l (𝓝 0))
    (hlap : Tendsto (fun y => ΔG g ⟨metricScalarAt g, metricScalar_smooth g⟩ y /
      metricScalarAt g y ^ 2) l (𝓝 0))
    (hric : Tendsto (fun y => normSq0S g y 2 (metricRicciAt g y) / metricScalarAt g y ^ 2)
      l (𝓝 (1 / 3 : ℝ))) :
    Tendsto (fun y => normSq0S g y 2 (brendleDeviation g f y) / metricScalarAt g y ^ 2)
      l (𝓝 0) := by
  let R : C^∞⟮I₄, M; ℝ⟯ := ⟨metricScalarAt g, metricScalar_smooth g⟩
  have htotal := (((tendsto_const_nhds (x := (9 : ℝ))).mul hric).add
    ((hR.pow 2).sub (tendsto_const_nhds (x := (3 : ℝ))))).add
    (((tendsto_const_nhds (x := (3 : ℝ))).mul hR).mul
      (hlap.add ((tendsto_const_nhds (x := (2 : ℝ))).mul hric)))
  norm_num only at htotal
  apply htotal.congr'
  filter_upwards [hR.eventually_lt_const (by norm_num : (0 : ℝ) < 1)] with y hy
  have hX : gradFun g f y ≠ 0 := by
    intro hz
    have hh := hs.hamilton y
    rw [hz, map_zero] at hh
    simp at hh
    linarith
  have heq := hs.normSq_brendleDeviation y hX
  have hd := gradientRicciSoliton_weightedLaplacian_scalar hs.soliton y
  change weightedLaplacian g (-f) R y = _ at hd
  rw [weightedLaplacian_apply, show gradFun g (⇑(-f)) y = -gradFun g f y from
    Connection.gradFun_neg g (f.contMDiff.mdifferentiable (by simp) y),
    map_neg, neg_apply, sub_neg_eq_add, g.symm y (gradFun g f y) (gradFun g R y),
    inner_gradFun, zero_mul, zero_sub] at hd
  change ΔG g R y + mvfderiv I₄ (metricScalarAt g) y (gradFun g f y) = _ at hd
  rw [heq]
  change 9 * (_ / (R y)^2) + ((R y)^2 - 3) + (3 * R y) *
    (ΔG g R y / (R y)^2 + 2 * (_ / (R y)^2)) = _ / (R y)^2
  have hn : R y ≠ 0 := (hs.scalar_pos y).ne'
  field_simp [hn]
  change _ = 9 * _ + (R y)^2 * ((R y)^2 - 3) - 3 * R y * _
  linear_combination 3 * R y * hd

/-- Multiplication by the square of the limiting scalar scale gives the initial
condition for the tensor maximum principle. -/
theorem PositiveSolitonChart.brendleDeviation_initial_of_cylindrical_curvature
    (hs : PositiveSolitonChart g f) {l : Filter M} {c : ℝ}
    (hscale : Tendsto (fun y => f y * metricScalarAt g y) l (𝓝 c))
    (hR : Tendsto (metricScalarAt g) l (𝓝 0))
    (hlap : Tendsto (fun y => ΔG g ⟨metricScalarAt g, metricScalar_smooth g⟩ y /
      metricScalarAt g y ^ 2) l (𝓝 0))
    (hric : Tendsto (fun y => normSq0S g y 2 (metricRicciAt g y) / metricScalarAt g y ^ 2)
      l (𝓝 (1 / 3 : ℝ))) :
    Tendsto (fun y => (f y) ^ 2 * normSq0S g y 2 (brendleDeviation g f y)) l (𝓝 0) := by
  have h := (hscale.pow 2).mul (hs.brendleDeviation_ratio_tendsto_zero hR hlap hric)
  rw [mul_zero] at h
  apply h.congr
  intro y
  field_simp [(hs.scalar_pos y).ne']

end BryantBlueprint
