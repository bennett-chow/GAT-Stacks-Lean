/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Geometry.Boundary.DefiningFunction.Basic
import DifferentialGeometry.Geometry.Metric.RicciSoliton.Normalized
import DifferentialGeometry.Geometry.Operator.HessianComposition
import DifferentialGeometry.Geometry.Operator.NormGradSqScaling
import DifferentialGeometry.Geometry.Curvature.MetricPairing
import DifferentialGeometry.Geometry.Curvature.Bochner.OrthonormalFrameTrace
import DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.MetricComparison

/-! # The potential normal in a scalar-rescaled metric

The scaling parameter is spatially constant. Horizontal means tangent to a
potential level set. The estimates concern genuine Levi-Civita derivatives;
no derivative or decay of a freely specified normal is assumed.
Reference: MSM293, `tex/Chapter-02.tex`, the potential level-set discussion
equation `eq: nux is nabla f oer its norm`: ν = ∇f/|∇f|.
The present rescaled identity is derived directly from the pinned soliton equation.
-/
noncomputable section
open Bundle Manifold Filter DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Boundary
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy

section Geometry
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

/-- The gradient normalized using the actual metric at each point. -/
def potentialUnitNormal (g : SmoothRiemannianMetric I M) (f : M → ℝ) (x : M) :
    TangentSpace I x :=
  (Real.sqrt (normGradSqFun g f x))⁻¹ • gradFun g f x

omit [I.Boundaryless] [T2Space M] in
/-- On a regular level this is the geometric outward unit normal. -/
theorem potentialUnitNormal_eq_levelSetOutwardNormal
    (g : SmoothRiemannianMetric I M) (f : M → ℝ) (x : M)
    (hpos : 0 < normGradSqFun g f x) :
    potentialUnitNormal g f x = levelSetOutwardNormal g f x := by
  exact (levelSetOutwardNormal_eq g f x hpos).symm

omit [I.Boundaryless] [T2Space M] in
/-- Its length is one in the actual metric. -/
theorem potentialUnitNormal_unit
    (g : SmoothRiemannianMetric I M) (f : M → ℝ) (x : M)
    (hpos : 0 < normGradSqFun g f x) :
    g.inner x (potentialUnitNormal g f x) (potentialUnitNormal g f x) = 1 := by
  rw [potentialUnitNormal_eq_levelSetOutwardNormal g f x hpos]
  exact levelSetOutwardNormal_unit g f x hpos

omit [T2Space M] in
/-- The actual normal is smooth near every regular potential level. -/
theorem potentialUnitNormal_contMDiffAt
    (g : SmoothRiemannianMetric I M) {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ) ∞ f) (x : M) (hpos : 0 < normGradSqFun g f x) :
    ContMDiffAt I (I.prod 𝓘(ℝ, E)) ∞
      (fun y => TotalSpace.mk' E y (potentialUnitNormal g f y)) x := by
  have hnorm := (normGradSqFun_contMDiff g hf).contMDiffAt (x := x)
  have hsqrt : ContMDiffAt I 𝓘(ℝ) ∞
      (fun y => Real.sqrt (normGradSqFun g f y)) x :=
    (Real.contDiffAt_sqrt hpos.ne').contMDiffAt.comp x hnorm
  exact (hsqrt.inv₀ (Real.sqrt_pos.mpr hpos).ne').smul_section
    (gradFun_contMDiff_total g hf).contMDiffAt

set_option backward.isDefEq.respectTransparency false in
/-- The coefficient derivative drops out against a horizontal vector. -/
theorem potentialUnitNormal_horizontal_derivative
    (g : SmoothRiemannianMetric I M) {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ) ∞ f) (x : M)
    (hpos : 0 < normGradSqFun g f x) (v w : TangentSpace I x)
    (hw : mvfderiv I f x w = 0) :
    g.inner x ((LeviCivita g).toFun (potentialUnitNormal g f) x v) w =
      (Real.sqrt (normGradSqFun g f x))⁻¹ * hessFun g f x v w := by
  have hnorm := (normGradSqFun_contMDiff g hf).contMDiffAt (x := x)
  have hsqrt : ContMDiffAt I 𝓘(ℝ) ∞
      (fun y => Real.sqrt (normGradSqFun g f y)) x :=
    (Real.contDiffAt_sqrt hpos.ne').contMDiffAt.comp x hnorm
  have hcoeff := (hsqrt.inv₀ (Real.sqrt_pos.mpr hpos).ne').mdifferentiableAt (by simp)
  have hgrad := (gradFun_contMDiff_total g hf).mdifferentiable (by simp) x
  have hc := congrArg (fun L => L v)
    ((LeviCivita g).isCovariantDerivativeOnUniv.leibniz hgrad hcoeff)
  change (LeviCivita g).toFun (potentialUnitNormal g f) x v = _ at hc
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply] at hc
  rw [hc]
  simp only [map_add, add_apply, map_smul, smul_apply, smul_eq_mul]
  have hinner : g.inner x (gradFun g f x) w = 0 := by
    rw [inner_gradFun]
    change mvfderiv I f x w = 0
    exact hw
  rw [hinner, mul_zero, add_zero, ← hessFun_eq_cov_grad g hf]

set_option backward.isDefEq.respectTransparency false in
/-- A bounded actual Rm norm bounds unit Ricci components by the dimension. -/
theorem ricciTensor_abs_le_dim_mul_rmNorm_of_unit [NeZero (Module.finrank ℝ E)]
    (g : SmoothRiemannianMetric I M) (x : M) (v w : TangentSpace I x)
    (hv : g.inner x v v = 1) (hw : g.inner x w w = 1) :
    |ricciTensor g x v w| ≤ (Module.finrank ℝ E : ℝ) *
      Real.sqrt (Tensor0SBundle.normSq0S g x 4 (metricRm04At g x)) := by
  classical
  let B := fun i : Fin (Module.finrank ℝ E) => smoothOrthoFrame g x i x
  have hB (i j : Fin (Module.finrank ℝ E)) :
      g.inner x (B i) (B j) = if i = j then (1 : ℝ) else 0 :=
    smoothOrthoFrame_orthonormal_at_center g x i j
  rw [ricciTensor_eq_orthonormal_trace g x v w B hB]
  calc
    |∑ i, g.inner x (riemannOp (LeviCivita g) x (B i) v w) (B i)| ≤
        ∑ i, |g.inner x (riemannOp (LeviCivita g) x (B i) v w) (B i)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin (Module.finrank ℝ E),
        Real.sqrt (Tensor0SBundle.normSq0S g x 4 (metricRm04At g x)) := by
      apply Finset.sum_le_sum
      intro i _
      have hh := Tensor0SBundle.abs_apply_le_norm0S g x 4 (metricRm04At g x)
        (vec4 (B i) v w (B i))
      rw [DifferentialGeometry.PDE.RicciFlow.metricRm04At_inner] at hh
      simpa [vec4, Fin.prod_univ_four, hv, hw, hB, metricCov, LeviCivita] using hh
    _ = _ := by simp

variable [SigmaCompactSpace M]

/-- The soliton Hessian identity gives the true horizontal normal derivative in Qg. -/
theorem potentialUnitNormal_scaled_shrinker_identity
    {g : SmoothRiemannianMetric I M} {f : C^∞⟮I, M; ℝ⟯}
    (hn : normalizedGradientRicciSoliton g f) (Q : ℝ) (hQ : 0 < Q)
    (x : M) (hreg : metricScalarAt g x < f x) (v w : TangentSpace I x)
    (hw : mvfderiv I f x w = 0) :
    (scaleMetric Q hQ g).inner x
      ((LeviCivita (scaleMetric Q hQ g)).toFun
        (potentialUnitNormal (scaleMetric Q hQ g) f) x v) w =
      (Real.sqrt ((f x - metricScalarAt g x) / Q))⁻¹ *
        ((scaleMetric Q hQ g).inner x v w / (2 * Q) - ricciTensor g x v w) := by
  have hnorm : normGradSqFun (scaleMetric Q hQ g) f x =
      (f x - metricScalarAt g x) / Q := by
    rw [normGradSqFun_scaleMetric]
    have hh := hn.2.2 x
    rw [show normGradSqFun g f x = f x - metricScalarAt g x by linarith]
    ring
  rw [potentialUnitNormal_horizontal_derivative _ f.contMDiff x
    (hnorm ▸ div_pos (sub_pos.mpr hreg) hQ) v w hw, hnorm]
  congr 1
  rw [hessFun_scaleMetric]
  have hs := hn.2.1 x v w
  rw [scaleMetric_inner]
  change hessFun g f x v w = Q * g.inner x v w / (2 * Q) - _
  field_simp
  nlinarith

end Geometry
section Decay
variable {α : Type*} {l : Filter α} {S F A R : α → ℝ}

set_option backward.isDefEq.respectTransparency false in
/-- The inverse length of the scaled potential gradient tends to zero from S/F→0. -/
theorem inverse_sqrt_potential_ratio_tendsto_zero
    (hS : ∀ᶠ i in l, 0 < S i) (hF : ∀ᶠ i in l, S i < F i)
    (hratio : Tendsto (fun i => S i / F i) l (𝓝 0)) :
    Tendsto (fun i => (Real.sqrt ((F i - S i) / S i))⁻¹) l (𝓝 0) := by
  have hsmall : Tendsto (fun i => (S i / F i) / (1 - S i / F i)) l (𝓝 0) := by
    convert hratio.div (tendsto_const_nhds.sub hratio) (by norm_num : (1 : ℝ) - 0 ≠ 0) using 1
    simp only [sub_zero, zero_div]
  have hsqrt := hsmall.sqrt
  simp only [Real.sqrt_zero] at hsqrt
  apply hsqrt.congr'
  filter_upwards [hS, hF] with i hi hfi
  have hf : F i ≠ 0 := (hi.trans hfi).ne'
  have hd : F i - S i ≠ 0 := (sub_pos.mpr hfi).ne'
  rw [← Real.sqrt_inv]
  congr 1
  rw [inv_div]
  field_simp

set_option backward.isDefEq.respectTransparency false in
/-- Bounded normalized metric/Ricci components imply decay of the horizontal normal derivative.
The displayed expression is identified with the genuine derivative by the geometric theorem. -/
theorem horizontal_normal_component_tendsto_zero
    {m Cmetric Cric : ℝ} (hm : 0 < m) (hCm : 0 ≤ Cmetric)
    (hS : ∀ᶠ i in l, m ≤ S i) (hF : ∀ᶠ i in l, S i < F i)
    (hratio : Tendsto (fun i => S i / F i) l (𝓝 0))
    (hA : ∀ᶠ i in l, |A i| ≤ Cmetric) (hR : ∀ᶠ i in l, |R i| ≤ Cric) :
    Tendsto (fun i => (Real.sqrt ((F i - S i) / S i))⁻¹ *
      (A i / (2 * S i) - R i)) l (𝓝 0) := by
  have hpos : ∀ᶠ i in l, 0 < S i := hS.mono fun i hi => hm.trans_le hi
  have hz := inverse_sqrt_potential_ratio_tendsto_zero hpos hF hratio
  have hbound : ∀ᶠ i in l,
      |(Real.sqrt ((F i - S i) / S i))⁻¹ * (A i / (2 * S i) - R i)| ≤
        (Real.sqrt ((F i - S i) / S i))⁻¹ * (Cmetric / (2 * m) + Cric) := by
    filter_upwards [hS, hA, hR] with i hsi hai hri
    have hsi' : 0 < S i := hm.trans_le hsi
    rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
    apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (Real.sqrt_nonneg _))
    calc
      |A i / (2 * S i) - R i| ≤ |A i / (2 * S i)| + |R i| := abs_sub _ _
      _ = |A i| / (2 * S i) + |R i| := by
        rw [abs_div, abs_of_pos (mul_pos (by norm_num : (0 : ℝ) < 2) hsi')]
      _ ≤ Cmetric / (2 * S i) + Cric := add_le_add
        (div_le_div_of_nonneg_right hai (by positivity)) hri
      _ ≤ Cmetric / (2 * m) + Cric := add_le_add
        (div_le_div_of_nonneg_left hCm (by positivity : 0 < 2 * m)
          (mul_le_mul_of_nonneg_left hsi (by norm_num : (0 : ℝ) ≤ 2))) le_rfl
  apply squeeze_zero_norm' hbound
  simpa using hz.mul_const (Cmetric / (2 * m) + Cric)

end Decay
section GeometricDecay
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [SigmaCompactSpace M] {α : Type*} {l : Filter α}

/-- Actual horizontal components of the potential unit normal tend to zero in Sg.
The metric/Ricci bounds refer to the supplied tangent vectors in that scaled metric. -/
theorem potentialUnitNormal_scalar_scaled_components_tendsto_zero
    {g : SmoothRiemannianMetric I M} {f : C^∞⟮I, M; ℝ⟯}
    (hn : normalizedGradientRicciSoliton g f) (x : α → M)
    {m Cmetric Cric : ℝ} (hm : 0 < m) (hCm : 0 ≤ Cmetric)
    (hS : ∀ i, m ≤ metricScalarAt g (x i))
    (v w : ∀ i, TangentSpace I (x i))
    (hw : ∀ᶠ i in l, mvfderiv I f (x i) (w i) = 0)
    (hratio : Tendsto (fun i => metricScalarAt g (x i) / f (x i)) l (𝓝 0))
    (hA : ∀ᶠ i in l, |(scaleMetric (metricScalarAt g (x i))
      (hm.trans_le (hS i)) g).inner (x i) (v i) (w i)| ≤ Cmetric)
    (hR : ∀ᶠ i in l, |ricciTensor g (x i) (v i) (w i)| ≤ Cric) :
    Tendsto (fun i =>
      (scaleMetric (metricScalarAt g (x i)) (hm.trans_le (hS i)) g).inner (x i)
        ((LeviCivita (scaleMetric (metricScalarAt g (x i)) (hm.trans_le (hS i)) g)).toFun
          (potentialUnitNormal (scaleMetric (metricScalarAt g (x i))
            (hm.trans_le (hS i)) g) f) (x i) (v i)) (w i)) l (𝓝 0) := by
  have hfpos (i : α) : 0 < f (x i) := by
    have hnrm := hn.2.2 (x i)
    have hnonneg := normGradSqFun_nonneg g f (x i)
    have hspos := hm.trans_le (hS i)
    linarith
  have hreg : ∀ᶠ i in l, metricScalarAt g (x i) < f (x i) := by
    have he := hratio.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))
    filter_upwards [he] with i hi
    exact (div_lt_one (hfpos i)).mp hi
  have hc := horizontal_normal_component_tendsto_zero hm hCm
    (Filter.Eventually.of_forall hS) hreg hratio hA hR
  apply hc.congr'
  filter_upwards [hreg, hw] with i hri hwi
  exact (potentialUnitNormal_scaled_shrinker_identity hn _ (hm.trans_le (hS i))
    (x i) hri (v i) (w i) hwi).symm

/-- On scaled unit vectors an actual normalized Rm bound supplies both component bounds. -/
theorem potentialUnitNormal_scalar_scaled_unit_components_tendsto_zero
    [NeZero (Module.finrank ℝ E)]
    {g : SmoothRiemannianMetric I M} {f : C^∞⟮I, M; ℝ⟯}
    (hn : normalizedGradientRicciSoliton g f) (x : α → M)
    {m C : ℝ} (hm : 0 < m) (hS : ∀ i, m ≤ metricScalarAt g (x i))
    (v w : ∀ i, TangentSpace I (x i))
    (hw : ∀ᶠ i in l, mvfderiv I f (x i) (w i) = 0)
    (hratio : Tendsto (fun i => metricScalarAt g (x i) / f (x i)) l (𝓝 0))
    (hunit : ∀ᶠ i in l,
      (scaleMetric (metricScalarAt g (x i)) (hm.trans_le (hS i)) g).inner
        (x i) (v i) (v i) = 1 ∧
      (scaleMetric (metricScalarAt g (x i)) (hm.trans_le (hS i)) g).inner
        (x i) (w i) (w i) = 1)
    (hRm : ∀ᶠ i in l, Real.sqrt (Tensor0SBundle.normSq0S
      (scaleMetric (metricScalarAt g (x i)) (hm.trans_le (hS i)) g) (x i) 4
      (metricRm04At (scaleMetric (metricScalarAt g (x i))
        (hm.trans_le (hS i)) g) (x i))) ≤ C) :
    Tendsto (fun i =>
      (scaleMetric (metricScalarAt g (x i)) (hm.trans_le (hS i)) g).inner (x i)
        ((LeviCivita (scaleMetric (metricScalarAt g (x i)) (hm.trans_le (hS i)) g)).toFun
          (potentialUnitNormal (scaleMetric (metricScalarAt g (x i))
            (hm.trans_le (hS i)) g) f) (x i) (v i)) (w i)) l (𝓝 0) := by
  apply potentialUnitNormal_scalar_scaled_components_tendsto_zero hn x hm
    (Cmetric := 1) (Cric := (Module.finrank ℝ E : ℝ) * C) (by norm_num) hS v w hw hratio
  · filter_upwards [hunit] with i hi
    have hh := SmoothRiemannianMetric.abs_metric_inner_le_sqrt_metric_quadratic
      (scaleMetric (metricScalarAt g (x i)) (hm.trans_le (hS i)) g)
      (x i) (v i) (w i)
    simpa only [hi.1, hi.2, Real.sqrt_one, one_mul] using hh
  · filter_upwards [hunit, hRm] with i hi hri
    have hh := ricciTensor_abs_le_dim_mul_rmNorm_of_unit
      (scaleMetric (metricScalarAt g (x i)) (hm.trans_le (hS i)) g)
      (x i) (v i) (w i) hi.1 hi.2
    rw [ricciTensor_scaleMetric] at hh
    exact hh.trans (mul_le_mul_of_nonneg_left hri (Nat.cast_nonneg _))

end GeometricDecay
end RicciFlow.VolumeDichotomy
