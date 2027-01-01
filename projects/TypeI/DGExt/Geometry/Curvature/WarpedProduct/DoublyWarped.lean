module

public import DGExt.Geometry.Curvature.WarpedProduct.CylinderScalar
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.Calculus.Deriv.Inverse
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Doubly warped cylinder metrics `V(x) dx^2 + U(x) g_S`

This file formalizes the curved-product computations behind `lem:slow-reference`
(paper lines 5185--5270): diagonal Ricci curvature of the warped cylinder
`dx^2 + f(x)^2 g_S`, the arclength reduction of a doubly warped metric
`V(x) dx^2 + U(x) g_S` to a unit-speed warped cylinder, and the resulting exact
scalar and Ricci formulas.

The sphere factor carries `g_S = 2 g_{S^2(1)}`, the round metric of constant
scalar curvature `1`, as in `CylinderScalar.lean`.
-/

@[expose] public section

open Bundle Manifold Filter
open scoped Manifold ContDiff BigOperators RealInnerProductSpace Topology
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Metric
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Tensor.Coordinates

namespace DifferentialGeometry.Geometry.Curvature

noncomputable section

set_option backward.isDefEq.respectTransparency false

/-! ## Auxiliary curvature terms of the warped cylinder -/

private theorem doubly_euclidean_real_gradient (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f) (x : ℝ) :
    gradFun (euclideanMetric (E := ℝ)) f x = deriv f x := by
  have hh := gradFun_metricDual_mvfderiv (euclideanMetric (E := ℝ)) f x 1
  rw [mvfderiv_real_model_eq_fderiv,
    ((hf.differentiable (by simp)) x).hasDerivAt.hasFDerivAt.fderiv] at hh
  let b : ℝ := gradFun (euclideanMetric (E := ℝ)) f x
  erw [euclideanMetric_inner] at hh
  change inner ℝ b (1 : ℝ) = (1 : ℝ) * deriv f x at hh
  change b = deriv f x
  simpa only [RCLike.inner_apply, conj_trivial, mul_one, one_mul] using hh

private theorem doubly_euclidean_real_gradient_inner
    (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f) (x : ℝ) :
    (euclideanMetric (E := ℝ)).inner x
      (gradFun (euclideanMetric (E := ℝ)) f x)
      (gradFun (euclideanMetric (E := ℝ)) f x) = (deriv f x) ^ 2 := by
  rw [doubly_euclidean_real_gradient f hf x]
  erw [euclideanMetric_inner]
  change deriv f x * deriv f x = deriv f x ^ 2
  ring

private theorem doubly_euclidean_real_id_hessian (x : ℝ) :
    hessFun (euclideanMetric (E := ℝ)) id x = 0 := by
  apply Module.Basis.ext (centeredChartTangentBasis (I := 𝓘(ℝ, ℝ)) x)
  intro i
  apply Module.Basis.ext (centeredChartTangentBasis (I := 𝓘(ℝ, ℝ)) x)
  intro j
  rw [hessFun_basis_apply, chartHessianTensor_def, chartIteratedPartialDeriv_def]
  have he : scalarOnE (I := 𝓘(ℝ, ℝ)) x id = id := by
    funext y
    rw [scalarOnE_def, extChartAt_model_space_eq_id]
    rfl
  rw [he]
  simp_rw [chartChristoffel_euclideanMetric]
  have hd : partialDeriv (E := ℝ) j id = fun _ : ℝ => chartModelBasis ℝ j := by
    funext y
    simp [partialDeriv]
  rw [hd]
  simp [partialDeriv]

private theorem doubly_euclidean_real_hessian (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f)
    (x v w : ℝ) :
    hessFun (euclideanMetric (E := ℝ)) f x v w =
      deriv (deriv f) x * v * w := by
  have hh := hessFun_comp (euclideanMetric (E := ℝ)) hf
    (contMDiff_id (I := 𝓘(ℝ, ℝ))) x v w
  have hi (z : ℝ) : mvfderiv 𝓘(ℝ, ℝ) id x z = z := by
    erw [mvfderiv_real_model_eq_fderiv]
    change fderiv ℝ id x z = z
    simp
  have hz : hessFun (euclideanMetric (E := ℝ)) id x v w = 0 := by
    rw [doubly_euclidean_real_id_hessian]
    rfl
  rw [hi, hi, hz] at hh
  simpa only [id_eq, mul_zero, add_zero] using hh

private theorem doubly_euclidean_real_hessian_one_grad
    (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f) (x : ℝ) :
    (euclideanMetric (E := ℝ)).inner x (1 : ℝ)
      ((leviCivitaConnection (euclideanMetric (E := ℝ)))
        (gradFun (euclideanMetric (E := ℝ)) f) x 1) =
      deriv (deriv f) x := by
  erw [euclideanMetric.symm,
    ← hessFun_eq_cov_grad (euclideanMetric (E := ℝ)) hf.contMDiff x 1 1]
  have h := doubly_euclidean_real_hessian f hf x 1 1
  rw [mul_one, mul_one] at h
  exact h

private theorem doubly_warpedCylinderBase_vertical_term
    (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f) (hpos : ∀ x, 0 < f x)
    (x : ℝ) (p : WarpedCylinderSphere)
    (b : Module.Basis (Fin 2) ℝ (TangentSpace (𝓡 2) p))
    (hb : ∀ i j, cylinderSphereMetric.inner p (b i) (b j) = if i = j then (1 : ℝ) else 0)
    (s : ℝ) (hs : s = (f x)⁻¹) (a i : Fin 2) :
    metricRm04StandardAt (warpedCylinderBaseMetric f hf hpos) (x, p)
      (0, s • b a) (0, s • b i) (0, s • b i) (0, s • b a) =
    (1 / (f x)^2) * (metricRm04StandardAt cylinderSphereMetric p (b a) (b i) (b i) (b a)
      - (deriv f x)^2 + if a = i then (deriv f x)^2 else 0) := by
  change metricRm04StandardAt
    ((euclideanMetric (E := ℝ)).warpedProduct cylinderSphereMetric f hf.contMDiff hpos) (x, p)
      (0, s • b a) (0, s • b i) (0, s • b i) (0, s • b a) = _
  erw [metricRm04StandardAt_warpedProduct_vertical]
  dsimp only
  rw [metricRm04StandardAt_smul_four]
  have hss : cylinderSphereMetric.inner p (s • b i) (s • b i) = s ^ 2 := by
    simp [map_smul, hb i i, pow_two]
  have haa : cylinderSphereMetric.inner p (s • b a) (s • b a) = s ^ 2 := by
    simp [map_smul, hb a a, pow_two]
  have hai : cylinderSphereMetric.inner p (s • b a) (s • b i) =
      s ^ 2 * (if a = i then (1 : ℝ) else 0) := by
    simp [map_smul, hb a i, pow_two]
  have hgrad := doubly_euclidean_real_gradient_inner f hf x
  rw [hss, haa, hai, hgrad]
  rw [hs]
  field_simp [ne_of_gt (hpos x)]
  split_ifs <;> ring

private theorem doubly_warpedCylinderBase_mixed_term
    (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f) (hpos : ∀ x, 0 < f x)
    (x : ℝ) (p : WarpedCylinderSphere)
    (b : Module.Basis (Fin 2) ℝ (TangentSpace (𝓡 2) p))
    (hb : ∀ i j, cylinderSphereMetric.inner p (b i) (b j) = if i = j then (1 : ℝ) else 0)
    (s : ℝ) (hs : s = (f x)⁻¹) (i : Fin 2) :
    metricRm04StandardAt (warpedCylinderBaseMetric f hf hpos) (x, p)
      (1, 0) (0, s • b i) (0, s • b i) (1, 0) =
    -(deriv (deriv f) x) / f x := by
  change metricRm04StandardAt
    ((euclideanMetric (E := ℝ)).warpedProduct cylinderSphereMetric f hf.contMDiff hpos) (x, p)
      (1, 0) (0, s • b i) (0, s • b i) (1, 0) = _
  erw [metricRm04StandardAt_warpedProduct_mixed]
  dsimp only
  have hsi : cylinderSphereMetric.inner p (s • b i) (s • b i) = s ^ 2 := by
    simp [map_smul, hb i i, pow_two]
  have hhess := doubly_euclidean_real_hessian_one_grad f hf x
  rw [hsi, hhess]
  rw [hs]
  field_simp [ne_of_gt (hpos x)]

/-! ## The round sphere `g_S = 2 g_{S^2(1)}` has sectional curvature `1/2` -/

private theorem doubly_cylinderSphereMetric_rm_diag
    (p : WarpedCylinderSphere)
    (b : Module.Basis (Fin 2) ℝ (TangentSpace (𝓡 2) p))
    (hb : ∀ i j, cylinderSphereMetric.inner p (b i) (b j) = if i = j then (1 : ℝ) else 0)
    (a i : Fin 2) :
    metricRm04StandardAt cylinderSphereMetric p (b a) (b i) (b i) (b a) =
      if a = i then 0 else 1 / 2 := by
  have hbase : cylinderSphereMetric =
      scaleMetric 2 (by norm_num) (roundMetric (E := EuclideanSpace ℝ (Fin 3)) (n := 2)) := rfl
  rw [hbase, metricRmStandard_scale 2 (by norm_num)]
  rw [DifferentialGeometry.Geometry.roundMetric_sec_value]
  have hround : ∀ j k : Fin 2,
      (roundMetric (E := EuclideanSpace ℝ (Fin 3)) (n := 2)).inner p (b j) (b k) =
        (1 / 2 : ℝ) * (if j = k then (1 : ℝ) else 0) := by
    intro j k
    have h := hb j k
    rw [hbase, scaleMetric_inner] at h
    linarith
  rw [hround a a, hround i i, hround a i]
  by_cases hai : a = i
  · subst hai
    simp
  · simp [hai]

/-! ## An orthonormal three-frame -/

private theorem metricRicciAt_eq_sum_metricRm04_of_fin_three
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [CompleteSpace E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
    [BoundarylessManifold I M] [I.Boundaryless]
    (g : SmoothRiemannianMetric I M) (x : M)
    (B : Fin 3 → TangentSpace I x)
    (hB : ∀ i j, g.inner x (B i) (B j) = if i = j then (1 : ℝ) else 0)
    (hdim : Module.finrank ℝ E = 3)
    (v w : TangentSpace I x) :
    metricRicciAt g x (vec2 v w) =
      ∑ i : Fin 3, metricRm04StandardAt g x (B i) v w (B i) := by
  classical
  let e : Fin (Module.finrank ℝ E) ≃ Fin 3 := finCongr hdim
  let B' : Fin (Module.finrank ℝ E) → TangentSpace I x := fun i => B (e i)
  have hB' : ∀ i j, g.inner x (B' i) (B' j) = if i = j then (1 : ℝ) else 0 := by
    intro i j
    simp only [B']
    rw [hB]
    simp [e]
  have h := metricRicciAt_eq_sum_metricRm04_of_orthonormal g x B' hB' v w
  rw [h]
  exact Fintype.sum_equiv e
    (fun i => metricRm04StandardAt g x (B' i) v w (B' i))
    (fun j => metricRm04StandardAt g x (B j) v w (B j))
    (fun _ => rfl)

/-- The orthonormal frame `(∂_x, f(x)⁻¹ e_1, f(x)⁻¹ e_2)` of the warped product
`dx² + f(x)² g_S` on `ℝ × S²` (axial coordinate first). -/
noncomputable def warpedCylinderBaseFrame
    (x : ℝ) (p : WarpedCylinderSphere)
    (b : Module.Basis (Fin 2) ℝ (TangentSpace (𝓡 2) p)) (s : ℝ) :
    Fin 3 → TangentSpace WarpedCylinderBaseModel (x, p) :=
  fun i => if i = 0 then ((1 : ℝ), 0)
    else if i = 1 then ((0 : ℝ), s • b 0) else ((0 : ℝ), s • b 1)

@[simp] theorem warpedCylinderBaseFrame_zero
    (x : ℝ) (p : WarpedCylinderSphere)
    (b : Module.Basis (Fin 2) ℝ (TangentSpace (𝓡 2) p)) (s : ℝ) :
    warpedCylinderBaseFrame x p b s 0 =
      (show TangentSpace WarpedCylinderBaseModel (x, p) from ((1 : ℝ), 0)) := by
  simp [warpedCylinderBaseFrame]

@[simp] theorem warpedCylinderBaseFrame_one
    (x : ℝ) (p : WarpedCylinderSphere)
    (b : Module.Basis (Fin 2) ℝ (TangentSpace (𝓡 2) p)) (s : ℝ) :
    warpedCylinderBaseFrame x p b s 1 =
      (show TangentSpace WarpedCylinderBaseModel (x, p) from ((0 : ℝ), s • b 0)) := by
  simp [warpedCylinderBaseFrame]

@[simp] theorem warpedCylinderBaseFrame_two
    (x : ℝ) (p : WarpedCylinderSphere)
    (b : Module.Basis (Fin 2) ℝ (TangentSpace (𝓡 2) p)) (s : ℝ) :
    warpedCylinderBaseFrame x p b s 2 =
      (show TangentSpace WarpedCylinderBaseModel (x, p) from ((0 : ℝ), s • b 1)) := by
  simp [warpedCylinderBaseFrame]

/-- Orthonormality of `warpedCylinderBaseFrame` for `dx² + f(x)² g_S`. -/
theorem warpedCylinderBaseFrame_orthonormal
    (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f) (hpos : ∀ x, 0 < f x)
    (x : ℝ) (p : WarpedCylinderSphere)
    (b : Module.Basis (Fin 2) ℝ (TangentSpace (𝓡 2) p))
    (hb : ∀ i j, cylinderSphereMetric.inner p (b i) (b j) = if i = j then (1 : ℝ) else 0)
    (s : ℝ) (hs : s = (f x)⁻¹) :
    ∀ i j : Fin 3,
      (warpedCylinderBaseMetric f hf hpos).inner (x, p)
        (warpedCylinderBaseFrame x p b s i)
        (warpedCylinderBaseFrame x p b s j) =
        if i = j then (1 : ℝ) else 0 := by
  have hfs : f x * s = 1 := by
    rw [hs]
    field_simp [ne_of_gt (hpos x)]
  have hsq : f x ^ 2 * s ^ 2 = 1 := by nlinarith [hfs]
  have hv (i j : Fin 2) :
      (warpedCylinderBaseMetric f hf hpos).inner (x, p)
        (show TangentSpace WarpedCylinderBaseModel (x, p) from ((0 : ℝ), s • b i))
        (show TangentSpace WarpedCylinderBaseModel (x, p) from ((0 : ℝ), s • b j)) =
        if i = j then (1 : ℝ) else 0 := by
    rw [warpedCylinderBase_inner_pair]
    have hsp : cylinderSphereMetric.inner p (s • b i) (s • b j) =
        s ^ 2 * (if i = j then (1 : ℝ) else 0) := by
      simp [map_smul, hb i j, pow_two]
    rw [hsp]
    by_cases hij : i = j
    · subst hij
      simp only [ite_true]
      nlinarith [hsq]
    · simp only [hij, ite_false, mul_zero, zero_add]
  have he0 (i : Fin 2) :
      (warpedCylinderBaseMetric f hf hpos).inner (x, p)
        (show TangentSpace WarpedCylinderBaseModel (x, p) from ((1 : ℝ), 0))
        (show TangentSpace WarpedCylinderBaseModel (x, p) from ((0 : ℝ), s • b i)) = 0 := by
    rw [warpedCylinderBase_inner_pair]
    simp
  have h0e (i : Fin 2) :
      (warpedCylinderBaseMetric f hf hpos).inner (x, p)
        (show TangentSpace WarpedCylinderBaseModel (x, p) from ((0 : ℝ), s • b i))
        (show TangentSpace WarpedCylinderBaseModel (x, p) from ((1 : ℝ), 0)) = 0 := by
    rw [warpedCylinderBase_inner_pair]
    simp
  have h00 :
      (warpedCylinderBaseMetric f hf hpos).inner (x, p)
        (show TangentSpace WarpedCylinderBaseModel (x, p) from ((1 : ℝ), 0))
        (show TangentSpace WarpedCylinderBaseModel (x, p) from ((1 : ℝ), 0)) = 1 := by
    rw [warpedCylinderBase_inner_pair]
    simp
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [warpedCylinderBaseFrame, hv, he0, h0e, h00]

/-- The orthonormal frame `(∂_x, f(x)⁻¹ e_1, f(x)⁻¹ e_2)` of
`dx² + f(x)² g_S` on `S² × ℝ` (sphere coordinate first). -/
noncomputable def warpedCylinderFrame
    (f : ℝ → ℝ) (y : WarpedCylinderSphere) (x : ℝ)
    (b : Module.Basis (Fin 2) ℝ (TangentSpace (𝓡 2) y)) :
    Fin 3 → TangentSpace WarpedCylinderModel (y, x) :=
  fun i => if i = 0 then ((0 : TangentSpace (𝓡 2) y), (1 : ℝ))
    else if i = 1 then ((f x)⁻¹ • b 0, (0 : ℝ))
    else ((f x)⁻¹ • b 1, (0 : ℝ))

/-- Orthonormality of `warpedCylinderFrame` for `dx² + f(x)² g_S`. -/
theorem warpedCylinderMetric_inner
    (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f) (hpos : ∀ x, 0 < f x)
    (p : WarpedCylinder) (v w : TangentSpace WarpedCylinderModel p) :
    (warpedCylinderMetric f hf hpos).inner p v w =
      v.2 * w.2 + f p.2 ^ 2 * cylinderSphereMetric.inner p.1 v.1 w.1 := by
  rcases p with ⟨y, x⟩
  rw [warpedCylinderMetric, Diffeomorph.pullbackMetricCross_inner]
  rw [Diffeomorph.coe_prodComm]
  simp only [mfderiv_swap_warpedCylinder_apply]
  change ((euclideanMetric (E := ℝ)).warpedProduct cylinderSphereMetric f hf.contMDiff hpos).inner
    (x, y) (v.2, v.1) (w.2, w.1) = _
  erw [SmoothRiemannianMetric.warpedProduct_inner]
  erw [euclideanMetric_inner]
  simp only [RCLike.inner_apply, conj_trivial]
  ring

/-- Orthonormality of `warpedCylinderFrame` for `dx² + f(x)² g_S`. -/
theorem warpedCylinderFrame_orthonormal
    (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f) (hpos : ∀ x, 0 < f x)
    (y : WarpedCylinderSphere) (x : ℝ)
    (b : Module.Basis (Fin 2) ℝ (TangentSpace (𝓡 2) y))
    (hb : ∀ i j, cylinderSphereMetric.inner y (b i) (b j) = if i = j then (1 : ℝ) else 0) :
    ∀ i j : Fin 3,
      (warpedCylinderMetric f hf hpos).inner (y, x)
        (warpedCylinderFrame f y x b i)
        (warpedCylinderFrame f y x b j) =
        if i = j then (1 : ℝ) else 0 := by
  have hfne : f x ≠ 0 := ne_of_gt (hpos x)
  have hsq : f x ^ 2 * ((f x)⁻¹) ^ 2 = 1 := by
    rw [← mul_pow, mul_inv_cancel₀ hfne, one_pow]
  have hsq' : f x * f x * ((f x)⁻¹ * (f x)⁻¹) = 1 := by
    convert hsq using 2 <;> ring
  intro i j
  rw [warpedCylinderMetric_inner]
  fin_cases i <;> fin_cases j <;>
    simp [warpedCylinderFrame, map_smul, hb, pow_two, hsq']

/-! ## Diagonal Ricci curvature of the warped cylinder -/

private theorem doubly_warpedCylinderBase_ricci_radial
    (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f) (hpos : ∀ x, 0 < f x)
    (x : ℝ) (p : WarpedCylinderSphere)
    (b : Module.Basis (Fin 2) ℝ (TangentSpace (𝓡 2) p))
    (hb : ∀ i j, cylinderSphereMetric.inner p (b i) (b j) = if i = j then (1 : ℝ) else 0)
    (s : ℝ) (hs : s = (f x)⁻¹) :
    metricRicciAt (warpedCylinderBaseMetric f hf hpos) (x, p)
      (vec2 (show TangentSpace WarpedCylinderBaseModel (x, p) from ((1 : ℝ), 0))
        (show TangentSpace WarpedCylinderBaseModel (x, p) from ((1 : ℝ), 0))) =
      -2 * deriv (deriv f) x / f x := by
  have hON := warpedCylinderBaseFrame_orthonormal f hf hpos x p b hb s hs
  have hdim : Module.finrank ℝ (ℝ × EuclideanSpace ℝ (Fin 2)) = 3 := by
    simp
  rw [metricRicciAt_eq_sum_metricRm04_of_fin_three (warpedCylinderBaseMetric f hf hpos) (x, p)
    (warpedCylinderBaseFrame x p b s) hON hdim
    (show TangentSpace WarpedCylinderBaseModel (x, p) from ((1 : ℝ), 0))
    (show TangentSpace WarpedCylinderBaseModel (x, p) from ((1 : ℝ), 0))]
  simp only [Fin.sum_univ_three]
  have h0 : metricRm04StandardAt (warpedCylinderBaseMetric f hf hpos) (x, p)
      (warpedCylinderBaseFrame x p b s 0)
      (show TangentSpace WarpedCylinderBaseModel (x, p) from ((1 : ℝ), 0))
      (show TangentSpace WarpedCylinderBaseModel (x, p) from ((1 : ℝ), 0))
      (warpedCylinderBaseFrame x p b s 0) = 0 := by
    rw [warpedCylinderBaseFrame_zero]
    exact metricRm04StandardAt_self_eq_zero (warpedCylinderBaseMetric f hf hpos) (x, p) _
  have h1 : metricRm04StandardAt (warpedCylinderBaseMetric f hf hpos) (x, p)
      (warpedCylinderBaseFrame x p b s 1)
      (show TangentSpace WarpedCylinderBaseModel (x, p) from ((1 : ℝ), 0))
      (show TangentSpace WarpedCylinderBaseModel (x, p) from ((1 : ℝ), 0))
      (warpedCylinderBaseFrame x p b s 1) = -(deriv (deriv f) x) / f x := by
    rw [warpedCylinderBaseFrame_one]
    rw [metricRm04StandardAt_pair_swap (warpedCylinderBaseMetric f hf hpos) (x, p)
      ((0 : ℝ), s • b 0)
      (show TangentSpace WarpedCylinderBaseModel (x, p) from ((1 : ℝ), 0))
      (show TangentSpace WarpedCylinderBaseModel (x, p) from ((1 : ℝ), 0))
      ((0 : ℝ), s • b 0)]
    exact doubly_warpedCylinderBase_mixed_term f hf hpos x p b hb s hs 0
  have h2 : metricRm04StandardAt (warpedCylinderBaseMetric f hf hpos) (x, p)
      (warpedCylinderBaseFrame x p b s 2)
      (show TangentSpace WarpedCylinderBaseModel (x, p) from ((1 : ℝ), 0))
      (show TangentSpace WarpedCylinderBaseModel (x, p) from ((1 : ℝ), 0))
      (warpedCylinderBaseFrame x p b s 2) = -(deriv (deriv f) x) / f x := by
    rw [warpedCylinderBaseFrame_two]
    rw [metricRm04StandardAt_pair_swap (warpedCylinderBaseMetric f hf hpos) (x, p)
      ((0 : ℝ), s • b 1)
      (show TangentSpace WarpedCylinderBaseModel (x, p) from ((1 : ℝ), 0))
      (show TangentSpace WarpedCylinderBaseModel (x, p) from ((1 : ℝ), 0))
      ((0 : ℝ), s • b 1)]
    exact doubly_warpedCylinderBase_mixed_term f hf hpos x p b hb s hs 1
  rw [h0, h1, h2]
  ring

private theorem doubly_warpedCylinderBase_ricci_vertical_zero
    (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f) (hpos : ∀ x, 0 < f x)
    (x : ℝ) (p : WarpedCylinderSphere)
    (b : Module.Basis (Fin 2) ℝ (TangentSpace (𝓡 2) p))
    (hb : ∀ i j, cylinderSphereMetric.inner p (b i) (b j) = if i = j then (1 : ℝ) else 0)
    (s : ℝ) (hs : s = (f x)⁻¹) :
    metricRicciAt (warpedCylinderBaseMetric f hf hpos) (x, p)
      (vec2 (show TangentSpace WarpedCylinderBaseModel (x, p) from ((0 : ℝ), s • b 0))
        (show TangentSpace WarpedCylinderBaseModel (x, p) from ((0 : ℝ), s • b 0))) =
      1 / (2 * (f x)^2) - deriv (deriv f) x / f x - (deriv f x / f x)^2 := by
  have hON := warpedCylinderBaseFrame_orthonormal f hf hpos x p b hb s hs
  have hdim : Module.finrank ℝ (ℝ × EuclideanSpace ℝ (Fin 2)) = 3 := by simp
  rw [metricRicciAt_eq_sum_metricRm04_of_fin_three (warpedCylinderBaseMetric f hf hpos) (x, p)
    (warpedCylinderBaseFrame x p b s) hON hdim
    (show TangentSpace WarpedCylinderBaseModel (x, p) from ((0 : ℝ), s • b 0))
    (show TangentSpace WarpedCylinderBaseModel (x, p) from ((0 : ℝ), s • b 0))]
  simp only [Fin.sum_univ_three]
  have h0 : metricRm04StandardAt (warpedCylinderBaseMetric f hf hpos) (x, p)
      (warpedCylinderBaseFrame x p b s 0)
      (show TangentSpace WarpedCylinderBaseModel (x, p) from ((0 : ℝ), s • b 0))
      (show TangentSpace WarpedCylinderBaseModel (x, p) from ((0 : ℝ), s • b 0))
      (warpedCylinderBaseFrame x p b s 0) = -(deriv (deriv f) x) / f x := by
    rw [warpedCylinderBaseFrame_zero]
    exact doubly_warpedCylinderBase_mixed_term f hf hpos x p b hb s hs 0
  have h1 : metricRm04StandardAt (warpedCylinderBaseMetric f hf hpos) (x, p)
      (warpedCylinderBaseFrame x p b s 1)
      (show TangentSpace WarpedCylinderBaseModel (x, p) from ((0 : ℝ), s • b 0))
      (show TangentSpace WarpedCylinderBaseModel (x, p) from ((0 : ℝ), s • b 0))
      (warpedCylinderBaseFrame x p b s 1) = 0 := by
    rw [warpedCylinderBaseFrame_one]
    exact metricRm04StandardAt_self_eq_zero (warpedCylinderBaseMetric f hf hpos) (x, p) _
  have h2 : metricRm04StandardAt (warpedCylinderBaseMetric f hf hpos) (x, p)
      (warpedCylinderBaseFrame x p b s 2)
      (show TangentSpace WarpedCylinderBaseModel (x, p) from ((0 : ℝ), s • b 0))
      (show TangentSpace WarpedCylinderBaseModel (x, p) from ((0 : ℝ), s • b 0))
      (warpedCylinderBaseFrame x p b s 2) =
      (1 / (f x)^2) * ((1 : ℝ) / 2 - (deriv f x)^2) := by
    rw [warpedCylinderBaseFrame_two]
    rw [metricRm04StandardAt_pair_swap (warpedCylinderBaseMetric f hf hpos) (x, p)
      ((0 : ℝ), s • b 1) ((0 : ℝ), s • b 0) ((0 : ℝ), s • b 0) ((0 : ℝ), s • b 1)]
    rw [doubly_warpedCylinderBase_vertical_term f hf hpos x p b hb s hs 0 1]
    rw [doubly_cylinderSphereMetric_rm_diag p b hb 0 1]
    simp
  rw [h0, h1, h2]
  field_simp [ne_of_gt (hpos x)]
  ring

private theorem doubly_warpedCylinderBase_ricci_vertical_one
    (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f) (hpos : ∀ x, 0 < f x)
    (x : ℝ) (p : WarpedCylinderSphere)
    (b : Module.Basis (Fin 2) ℝ (TangentSpace (𝓡 2) p))
    (hb : ∀ i j, cylinderSphereMetric.inner p (b i) (b j) = if i = j then (1 : ℝ) else 0)
    (s : ℝ) (hs : s = (f x)⁻¹) :
    metricRicciAt (warpedCylinderBaseMetric f hf hpos) (x, p)
      (vec2 (show TangentSpace WarpedCylinderBaseModel (x, p) from ((0 : ℝ), s • b 1))
        (show TangentSpace WarpedCylinderBaseModel (x, p) from ((0 : ℝ), s • b 1))) =
      1 / (2 * (f x)^2) - deriv (deriv f) x / f x - (deriv f x / f x)^2 := by
  have hON := warpedCylinderBaseFrame_orthonormal f hf hpos x p b hb s hs
  have hdim : Module.finrank ℝ (ℝ × EuclideanSpace ℝ (Fin 2)) = 3 := by simp
  rw [metricRicciAt_eq_sum_metricRm04_of_fin_three (warpedCylinderBaseMetric f hf hpos) (x, p)
    (warpedCylinderBaseFrame x p b s) hON hdim
    (show TangentSpace WarpedCylinderBaseModel (x, p) from ((0 : ℝ), s • b 1))
    (show TangentSpace WarpedCylinderBaseModel (x, p) from ((0 : ℝ), s • b 1))]
  simp only [Fin.sum_univ_three]
  have h0 : metricRm04StandardAt (warpedCylinderBaseMetric f hf hpos) (x, p)
      (warpedCylinderBaseFrame x p b s 0)
      (show TangentSpace WarpedCylinderBaseModel (x, p) from ((0 : ℝ), s • b 1))
      (show TangentSpace WarpedCylinderBaseModel (x, p) from ((0 : ℝ), s • b 1))
      (warpedCylinderBaseFrame x p b s 0) = -(deriv (deriv f) x) / f x := by
    rw [warpedCylinderBaseFrame_zero]
    exact doubly_warpedCylinderBase_mixed_term f hf hpos x p b hb s hs 1
  have h1 : metricRm04StandardAt (warpedCylinderBaseMetric f hf hpos) (x, p)
      (warpedCylinderBaseFrame x p b s 1)
      (show TangentSpace WarpedCylinderBaseModel (x, p) from ((0 : ℝ), s • b 1))
      (show TangentSpace WarpedCylinderBaseModel (x, p) from ((0 : ℝ), s • b 1))
      (warpedCylinderBaseFrame x p b s 1) =
      (1 / (f x)^2) * ((1 : ℝ) / 2 - (deriv f x)^2) := by
    rw [warpedCylinderBaseFrame_one]
    rw [metricRm04StandardAt_pair_swap (warpedCylinderBaseMetric f hf hpos) (x, p)
      ((0 : ℝ), s • b 0) ((0 : ℝ), s • b 1) ((0 : ℝ), s • b 1) ((0 : ℝ), s • b 0)]
    rw [doubly_warpedCylinderBase_vertical_term f hf hpos x p b hb s hs 1 0]
    rw [doubly_cylinderSphereMetric_rm_diag p b hb 1 0]
    simp
  have h2 : metricRm04StandardAt (warpedCylinderBaseMetric f hf hpos) (x, p)
      (warpedCylinderBaseFrame x p b s 2)
      (show TangentSpace WarpedCylinderBaseModel (x, p) from ((0 : ℝ), s • b 1))
      (show TangentSpace WarpedCylinderBaseModel (x, p) from ((0 : ℝ), s • b 1))
      (warpedCylinderBaseFrame x p b s 2) = 0 := by
    rw [warpedCylinderBaseFrame_two]
    exact metricRm04StandardAt_self_eq_zero (warpedCylinderBaseMetric f hf hpos) (x, p) _
  rw [h0, h1, h2]
  field_simp [ne_of_gt (hpos x)]
  ring

private theorem doubly_warpedCylinderBase_ricci_vertical
    (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f) (hpos : ∀ x, 0 < f x)
    (x : ℝ) (p : WarpedCylinderSphere)
    (b : Module.Basis (Fin 2) ℝ (TangentSpace (𝓡 2) p))
    (hb : ∀ i j, cylinderSphereMetric.inner p (b i) (b j) = if i = j then (1 : ℝ) else 0)
    (s : ℝ) (hs : s = (f x)⁻¹) (a : Fin 2) :
    metricRicciAt (warpedCylinderBaseMetric f hf hpos) (x, p)
      (vec2 (show TangentSpace WarpedCylinderBaseModel (x, p) from ((0 : ℝ), s • b a))
        (show TangentSpace WarpedCylinderBaseModel (x, p) from ((0 : ℝ), s • b a))) =
      1 / (2 * (f x)^2) - deriv (deriv f) x / f x - (deriv f x / f x)^2 := by
  fin_cases a
  · exact doubly_warpedCylinderBase_ricci_vertical_zero f hf hpos x p b hb s hs
  · exact doubly_warpedCylinderBase_ricci_vertical_one f hf hpos x p b hb s hs

/-! ## Diagonal Ricci curvature of `dx^2 + f(x)^2 g_S` on `S^2 × R` -/

theorem metricRicciAt_warpedCylinderMetric_radial
    (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f) (hpos : ∀ x, 0 < f x)
    (y : WarpedCylinderSphere) (x : ℝ) :
    metricRicciAt (warpedCylinderMetric f hf hpos) (y, x)
      (vec2 (((0 : TangentSpace (𝓡 2) y), (1 : ℝ)) : TangentSpace WarpedCylinderModel (y, x))
        (((0 : TangentSpace (𝓡 2) y), (1 : ℝ)) : TangentSpace WarpedCylinderModel (y, x))) =
      -2 * deriv (deriv f) x / f x := by
  classical
  obtain ⟨b, hb⟩ := Tensor0SBundle.exists_orthonormal_basis (I := 𝓡 2) cylinderSphereMetric y
  have hdim : Module.finrank ℝ (TangentSpace (𝓡 2) y) = 2 := by
    change Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2
    exact finrank_euclideanSpace_fin
  let e : Fin (Module.finrank ℝ (TangentSpace (𝓡 2) y)) ≃ Fin 2 := finCongr hdim
  let b2 : Module.Basis (Fin 2) ℝ (TangentSpace (𝓡 2) y) := b.reindex e
  have hb2 : ∀ i j, cylinderSphereMetric.inner y (b2 i) (b2 j) =
      if i = j then (1 : ℝ) else 0 := by
    intro i j
    simp only [b2, Module.Basis.reindex_apply]
    simpa only [e.symm.injective.eq_iff] using hb (e.symm i) (e.symm j)
  rw [warpedCylinderMetric,
    DifferentialGeometry.metricRicciAt_apply_eq_ricciTensor,
    DifferentialGeometry.CheegerGromovCompactness.ricciTensor_cross]
  rw [Diffeomorph.coe_prodComm]
  simp only [mfderiv_swap_warpedCylinder_apply]
  rw [← DifferentialGeometry.metricRicciAt_apply_eq_ricciTensor]
  exact doubly_warpedCylinderBase_ricci_radial f hf hpos x y b2 hb2 (f x)⁻¹ rfl

theorem metricRicciAt_warpedCylinderMetric_vertical
    (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f) (hpos : ∀ x, 0 < f x)
    (y : WarpedCylinderSphere) (x : ℝ)
    (b : Module.Basis (Fin 2) ℝ (TangentSpace (𝓡 2) y))
    (hb : ∀ i j, cylinderSphereMetric.inner y (b i) (b j) = if i = j then (1 : ℝ) else 0)
    (a : Fin 2) :
    metricRicciAt (warpedCylinderMetric f hf hpos) (y, x)
      (vec2 (show TangentSpace WarpedCylinderModel (y, x) from ((f x)⁻¹ • b a, (0 : ℝ)))
        (show TangentSpace WarpedCylinderModel (y, x) from ((f x)⁻¹ • b a, (0 : ℝ)))) =
      1 / (2 * (f x)^2) - deriv (deriv f) x / f x - (deriv f x / f x)^2 := by
  classical
  rw [warpedCylinderMetric,
    DifferentialGeometry.metricRicciAt_apply_eq_ricciTensor,
    DifferentialGeometry.CheegerGromovCompactness.ricciTensor_cross]
  rw [Diffeomorph.coe_prodComm]
  simp only [mfderiv_swap_warpedCylinder_apply]
  rw [← DifferentialGeometry.metricRicciAt_apply_eq_ricciTensor]
  simp only [Prod.swap]
  exact doubly_warpedCylinderBase_ricci_vertical f hf hpos x y b hb (f x)⁻¹ rfl a

/-! ## The round cylinder: `Ric = (1/2) g_S` -/

theorem metricRicciAt_roundCylinderMetric
    (p : WarpedCylinder) (v w : TangentSpace WarpedCylinderModel p) :
    metricRicciAt (DifferentialGeometry.Geometry.Metric.roundCylinderMetric
      (E := EuclideanSpace ℝ (Fin 3)) (n := 2)) p (vec2 v w) =
      (1 / 2 : ℝ) * cylinderSphereMetric.inner p.1 v.1 w.1 := by
  rw [DifferentialGeometry.metricRicciAt_apply_eq_ricciTensor]
  rw [DifferentialGeometry.Geometry.Metric.roundCylinderMetric]
  rw [DifferentialGeometry.Geometry.Curvature.ricciTensor_cylinderMetric]
  rw [DifferentialGeometry.Geometry.Curvature.ricciTensor_scaleMetric]
  rw [DifferentialGeometry.Geometry.roundMetric_ricciTensor]
  rw [cylinderSphereMetric, scaleMetric_inner]
  norm_num
  ring

theorem metricRicciAt_roundCylinderMetric_radial (p : WarpedCylinder) :
    metricRicciAt (DifferentialGeometry.Geometry.Metric.roundCylinderMetric
      (E := EuclideanSpace ℝ (Fin 3)) (n := 2)) p
      (vec2 (show TangentSpace WarpedCylinderModel p from
          ((0 : TangentSpace (𝓡 2) p.1), (1 : ℝ)))
        (show TangentSpace WarpedCylinderModel p from
          ((0 : TangentSpace (𝓡 2) p.1), (1 : ℝ)))) = 0 := by
  rw [metricRicciAt_roundCylinderMetric]
  simp

theorem metricRicciAt_roundCylinderMetric_vertical
    (p : WarpedCylinder)
    (b : Module.Basis (Fin 2) ℝ (TangentSpace (𝓡 2) p.1))
    (hb : ∀ i j, cylinderSphereMetric.inner p.1 (b i) (b j) =
      if i = j then (1 : ℝ) else 0)
    (a : Fin 2) :
    metricRicciAt (DifferentialGeometry.Geometry.Metric.roundCylinderMetric
      (E := EuclideanSpace ℝ (Fin 3)) (n := 2)) p
      (vec2 (show TangentSpace WarpedCylinderModel p from (b a, (0 : ℝ)))
        (show TangentSpace WarpedCylinderModel p from (b a, (0 : ℝ)))) = 1 / 2 := by
  rw [metricRicciAt_roundCylinderMetric]
  rw [hb a a]
  norm_num

theorem metricRicciAt_roundCylinderMetric_mixed
    (p : WarpedCylinder)
    (b : Module.Basis (Fin 2) ℝ (TangentSpace (𝓡 2) p.1))
    (a : Fin 2) :
    metricRicciAt (DifferentialGeometry.Geometry.Metric.roundCylinderMetric
      (E := EuclideanSpace ℝ (Fin 3)) (n := 2)) p
      (vec2 (show TangentSpace WarpedCylinderModel p from (b a, (0 : ℝ)))
        (show TangentSpace WarpedCylinderModel p from
          ((0 : TangentSpace (𝓡 2) p.1), (1 : ℝ)))) = 0 := by
  rw [metricRicciAt_roundCylinderMetric]
  simp

/-! ## The arclength diffeomorphism `s(x) = ∫_0^x sqrt(V t) dt` -/

/-- The arclength coordinate of the doubly warped metric `V(x) dx^2 + U(x) g_S`,
namely `s(x) = ∫_0^x sqrt(V t) dt` (manuscript line 5180: `v = sqrt V`). -/
noncomputable def doublyWarpedArclength (V : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..x, Real.sqrt (V t)

theorem hasDerivAt_doublyWarpedArclength
    (V : ℝ → ℝ) (hV : ContDiff ℝ ∞ V) {cV : ℝ} (hcV : 0 < cV)
    (hVpos : ∀ x, cV ≤ V x) (x : ℝ) :
    HasDerivAt (doublyWarpedArclength V) (Real.sqrt (V x)) x := by
  have hcont : Continuous fun t : ℝ => Real.sqrt (V t) :=
    (hV.sqrt (fun t => ne_of_gt (lt_of_lt_of_le hcV (hVpos t)))).continuous
  exact (hcont.integral_hasStrictDerivAt 0 x).hasDerivAt

theorem deriv_doublyWarpedArclength
    (V : ℝ → ℝ) (hV : ContDiff ℝ ∞ V) {cV : ℝ} (hcV : 0 < cV)
    (hVpos : ∀ x, cV ≤ V x) (x : ℝ) :
    deriv (doublyWarpedArclength V) x = Real.sqrt (V x) :=
  (hasDerivAt_doublyWarpedArclength V hV hcV hVpos x).deriv

theorem contDiff_doublyWarpedArclength
    (V : ℝ → ℝ) (hV : ContDiff ℝ ∞ V) {cV : ℝ} (hcV : 0 < cV)
    (hVpos : ∀ x, cV ≤ V x) :
    ContDiff ℝ ∞ (doublyWarpedArclength V) := by
  have hdiff : Differentiable ℝ (doublyWarpedArclength V) := fun x =>
    (hasDerivAt_doublyWarpedArclength V hV hcV hVpos x).differentiableAt
  have hderiv : deriv (doublyWarpedArclength V) =
      fun x => Real.sqrt (V x) := by
    funext x
    exact deriv_doublyWarpedArclength V hV hcV hVpos x
  have hsmooth : ContDiff ℝ ∞ (fun x : ℝ => Real.sqrt (V x)) :=
    hV.sqrt (fun x => ne_of_gt (lt_of_lt_of_le hcV (hVpos x)))
  rw [contDiff_infty_iff_deriv]
  exact ⟨hdiff, by rw [hderiv]; exact hsmooth⟩

theorem strictMono_doublyWarpedArclength
    (V : ℝ → ℝ) (hV : ContDiff ℝ ∞ V) {cV : ℝ} (hcV : 0 < cV)
    (hVpos : ∀ x, cV ≤ V x) :
    StrictMono (doublyWarpedArclength V) := by
  refine strictMono_of_deriv_pos fun x => ?_
  rw [deriv_doublyWarpedArclength V hV hcV hVpos x]
  exact Real.sqrt_pos.mpr (lt_of_lt_of_le hcV (hVpos x))

private theorem integral_sqrt_ge
    (V : ℝ → ℝ) (hV : ContDiff ℝ ∞ V) {cV : ℝ} (hcV : 0 < cV)
    (hVpos : ∀ x, cV ≤ V x) {a b : ℝ} (hab : a ≤ b) :
    Real.sqrt cV * (b - a) ≤ ∫ t in a..b, Real.sqrt (V t) := by
  have hcont : Continuous fun t : ℝ => Real.sqrt (V t) :=
    (hV.sqrt (fun t => ne_of_gt (lt_of_lt_of_le hcV (hVpos t)))).continuous
  have hconst : Continuous fun _ : ℝ => Real.sqrt cV := continuous_const
  have h := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) hab
    (hconst.intervalIntegrable _ _) (hcont.intervalIntegrable _ _)
    (fun t _ => Real.sqrt_le_sqrt (hVpos t))
  simpa only [intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_comm] using h

theorem tendsto_atTop_doublyWarpedArclength
    (V : ℝ → ℝ) (hV : ContDiff ℝ ∞ V) {cV : ℝ} (hcV : 0 < cV)
    (hVpos : ∀ x, cV ≤ V x) :
    Tendsto (doublyWarpedArclength V) atTop atTop := by
  have hlin : Tendsto (fun x : ℝ => Real.sqrt cV * x) atTop atTop :=
    (tendsto_id.const_mul_atTop (Real.sqrt_pos.mpr hcV))
  refine Filter.tendsto_atTop_mono' atTop ?_ hlin
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
  simpa only [doublyWarpedArclength, sub_zero] using
    integral_sqrt_ge V hV hcV hVpos (a := (0 : ℝ)) (b := x) hx

theorem tendsto_atBot_doublyWarpedArclength
    (V : ℝ → ℝ) (hV : ContDiff ℝ ∞ V) {cV : ℝ} (hcV : 0 < cV)
    (hVpos : ∀ x, cV ≤ V x) :
    Tendsto (doublyWarpedArclength V) atBot atBot := by
  have hlin : Tendsto (fun x : ℝ => Real.sqrt cV * x) atBot atBot :=
    (tendsto_id.const_mul_atBot (Real.sqrt_pos.mpr hcV))
  refine Filter.tendsto_atBot_mono' atBot ?_ hlin
  filter_upwards [eventually_le_atBot (0 : ℝ)] with x hx
  have h := integral_sqrt_ge V hV hcV hVpos (a := x) (b := (0 : ℝ)) hx
  rw [doublyWarpedArclength, intervalIntegral.integral_symm]
  nlinarith

theorem surjective_doublyWarpedArclength
    (V : ℝ → ℝ) (hV : ContDiff ℝ ∞ V) {cV : ℝ} (hcV : 0 < cV)
    (hVpos : ∀ x, cV ≤ V x) :
    Function.Surjective (doublyWarpedArclength V) :=
  (contDiff_doublyWarpedArclength V hV hcV hVpos).continuous.surjective
    (tendsto_atTop_doublyWarpedArclength V hV hcV hVpos)
    (tendsto_atBot_doublyWarpedArclength V hV hcV hVpos)

/-- The increasing order isomorphism of `ℝ` induced by the arclength integral. -/
noncomputable def doublyWarpedArclengthOrderIso
    (V : ℝ → ℝ) (hV : ContDiff ℝ ∞ V) {cV : ℝ} (hcV : 0 < cV)
    (hVpos : ∀ x, cV ≤ V x) : ℝ ≃o ℝ :=
  StrictMono.orderIsoOfSurjective (doublyWarpedArclength V)
    (strictMono_doublyWarpedArclength V hV hcV hVpos)
    (surjective_doublyWarpedArclength V hV hcV hVpos)

@[simp] theorem doublyWarpedArclengthOrderIso_apply
    (V : ℝ → ℝ) (hV : ContDiff ℝ ∞ V) {cV : ℝ} (hcV : 0 < cV)
    (hVpos : ∀ x, cV ≤ V x) (x : ℝ) :
    doublyWarpedArclengthOrderIso V hV hcV hVpos x = doublyWarpedArclength V x :=
  rfl

/-- The arclength diffeomorphism `s(x) = ∫_0^x sqrt(V t) dt`; it is a `C^∞`
diffeomorphism of `ℝ` because `V >= cV > 0`. -/
noncomputable def doublyWarpedArclengthDiffeo
    (V : ℝ → ℝ) (hV : ContDiff ℝ ∞ V) {cV : ℝ} (hcV : 0 < cV)
    (hVpos : ∀ x, cV ≤ V x) :
    ℝ ≃ₘ⟮𝓘(ℝ, ℝ), 𝓘(ℝ, ℝ)⟯ ℝ := by
  let e := doublyWarpedArclengthOrderIso V hV hcV hVpos
  have hsmooth : ContDiff ℝ ∞ (e : ℝ → ℝ) := by
    rw [show (e : ℝ → ℝ) = doublyWarpedArclength V from
      funext (doublyWarpedArclengthOrderIso_apply V hV hcV hVpos)]
    exact contDiff_doublyWarpedArclength V hV hcV hVpos
  have hderiv (x : ℝ) : HasDerivAt (e : ℝ → ℝ) (Real.sqrt (V x)) x := by
    rw [show (e : ℝ → ℝ) = doublyWarpedArclength V from
      funext (doublyWarpedArclengthOrderIso_apply V hV hcV hVpos)]
    exact hasDerivAt_doublyWarpedArclength V hV hcV hVpos x
  have hne (x : ℝ) : Real.sqrt (V x) ≠ 0 :=
    ne_of_gt (Real.sqrt_pos.mpr (lt_of_lt_of_le hcV (hVpos x)))
  have hsymm : ContDiff ℝ ∞ (e.symm : ℝ → ℝ) :=
    Homeomorph.contDiff_symm_deriv e.toHomeomorph hne hderiv hsmooth
  exact
    { toEquiv := e.toEquiv
      contMDiff_toFun := hsmooth.contMDiff
      contMDiff_invFun := hsymm.contMDiff }

@[simp] theorem doublyWarpedArclengthDiffeo_apply
    (V : ℝ → ℝ) (hV : ContDiff ℝ ∞ V) {cV : ℝ} (hcV : 0 < cV)
    (hVpos : ∀ x, cV ≤ V x) (x : ℝ) :
    doublyWarpedArclengthDiffeo V hV hcV hVpos x = doublyWarpedArclength V x := by
  change doublyWarpedArclengthOrderIso V hV hcV hVpos x = doublyWarpedArclength V x
  exact doublyWarpedArclengthOrderIso_apply V hV hcV hVpos x

theorem deriv_doublyWarpedArclengthDiffeo
    (V : ℝ → ℝ) (hV : ContDiff ℝ ∞ V) {cV : ℝ} (hcV : 0 < cV)
    (hVpos : ∀ x, cV ≤ V x) (x : ℝ) :
    deriv (doublyWarpedArclengthDiffeo V hV hcV hVpos) x = Real.sqrt (V x) := by
  have hfun : (doublyWarpedArclengthDiffeo V hV hcV hVpos : ℝ → ℝ) =
      doublyWarpedArclength V :=
    funext (doublyWarpedArclengthDiffeo_apply V hV hcV hVpos)
  rw [hfun]
  exact deriv_doublyWarpedArclength V hV hcV hVpos x

theorem contDiff_doublyWarpedArclengthDiffeo
    (V : ℝ → ℝ) (hV : ContDiff ℝ ∞ V) {cV : ℝ} (hcV : 0 < cV)
    (hVpos : ∀ x, cV ≤ V x) :
    ContDiff ℝ ∞ (doublyWarpedArclengthDiffeo V hV hcV hVpos) := by
  have hfun : (doublyWarpedArclengthDiffeo V hV hcV hVpos : ℝ → ℝ) =
      doublyWarpedArclength V :=
    funext (doublyWarpedArclengthDiffeo_apply V hV hcV hVpos)
  rw [hfun]
  exact contDiff_doublyWarpedArclength V hV hcV hVpos

/-! ## The metric `dx^2 + U(x) g_S` and its inner product -/

theorem warpedCylinderMetricOfCoeff_inner
    (U : ℝ → ℝ) (hU : ContDiff ℝ ∞ U) (hpos : ∀ x, 0 < U x)
    (p : WarpedCylinder) (v w : TangentSpace WarpedCylinderModel p) :
    (warpedCylinderMetricOfCoeff U hU hpos).inner p v w =
      v.2 * w.2 + U p.2 * cylinderSphereMetric.inner p.1 v.1 w.1 := by
  rcases p with ⟨y, x⟩
  rw [warpedCylinderMetricOfCoeff]
  change (warpedCylinderMetric (fun x => Real.sqrt (U x))
      (hU.sqrt (fun x => ne_of_gt (hpos x)))
      (fun x => Real.sqrt_pos.mpr (hpos x))).inner (y, x) v w = _
  rw [warpedCylinderMetric, Diffeomorph.pullbackMetricCross_inner]
  rw [Diffeomorph.coe_prodComm]
  simp only [mfderiv_swap_warpedCylinder_apply]
  change ((euclideanMetric (E := ℝ)).warpedProduct cylinderSphereMetric
      (fun x : ℝ => Real.sqrt (U x))
      (hU.sqrt (fun x => ne_of_gt (hpos x))).contMDiff
      (fun x => Real.sqrt_pos.mpr (hpos x))).inner (x, y)
      (v.2, v.1) (w.2, w.1) = _
  erw [SmoothRiemannianMetric.warpedProduct_inner]
  erw [euclideanMetric_inner]
  rw [Real.sq_sqrt (le_of_lt (hpos x))]
  simp only [RCLike.inner_apply, conj_trivial]
  ring

/-! ## The arclength pullback metric `V dx^2 + U g_S` -/

private theorem mfderiv_id_prod_arclength_apply
    (s : ℝ → ℝ) (hs : Differentiable ℝ s)
    (y : WarpedCylinderSphere) (x : ℝ)
    (b : TangentSpace (𝓡 2) y) (a : ℝ) :
    mfderiv WarpedCylinderModel WarpedCylinderModel
      (fun p : WarpedCylinder => (p.1, s p.2)) (y, x)
      ((b, a) : EuclideanSpace ℝ (Fin 2) × ℝ) =
      ((b, deriv s x * a) : EuclideanSpace ℝ (Fin 2) × ℝ) := by
  have hfst : MDifferentiableAt WarpedCylinderModel (𝓡 2)
      (fun p : WarpedCylinder => p.1) (y, x) := mdifferentiableAt_fst
  have hsnd : MDifferentiableAt WarpedCylinderModel 𝓘(ℝ, ℝ)
      (fun p : WarpedCylinder => s p.2) (y, x) :=
    (hs x).mdifferentiableAt.comp (y, x) mdifferentiableAt_snd
  rw [mfderiv_prodMk hfst hsnd]
  rw [mfderiv_fst]
  have hcomp : mfderiv WarpedCylinderModel 𝓘(ℝ, ℝ)
      (fun p : WarpedCylinder => s p.2) (y, x) =
      (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) s x).comp
        (mfderiv WarpedCylinderModel 𝓘(ℝ, ℝ) (fun p : WarpedCylinder => p.2) (y, x)) :=
    mfderiv_comp (y, x) (hs x).mdifferentiableAt mdifferentiableAt_snd
  rw [hcomp, mfderiv_snd]
  have hder : (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) s x) a = deriv s x * a := by
    rw [mfderiv_eq_fderiv]
    change (NormedSpace.fromTangentSpace (𝕜 := ℝ) (s x)).symm
      ((fderiv ℝ s x) ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x) a)) = deriv s x * a
    rw [show (NormedSpace.fromTangentSpace (𝕜 := ℝ) x) a = a from rfl,
      show (NormedSpace.fromTangentSpace (𝕜 := ℝ) (s x)).symm ((fderiv ℝ s x) a) =
        (fderiv ℝ s x) a from rfl]
    rw [← fderiv_apply_one_eq_deriv (f := s) (x := x)]
    calc (fderiv ℝ s x) a = (fderiv ℝ s x) (a • (1 : ℝ)) := by
          rw [smul_eq_mul, mul_one]
      _ = a • (fderiv ℝ s x) (1 : ℝ) := ContinuousLinearMap.map_smul _ _ _
      _ = deriv s x * a := by rw [fderiv_apply_one_eq_deriv, smul_eq_mul]; ring
  change ((ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 2)) ℝ).prod
      ((mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) s x).comp
        (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 2)) ℝ))) (b, a) =
      (b, deriv s x * a)
  simp only [ContinuousLinearMap.prod_apply, ContinuousLinearMap.comp_apply]
  change (b, (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) s x) a) = (b, deriv s x * a)
  rw [hder]

/-- The doubly warped metric `V(x) dx^2 + U(x) g_S`, obtained by pulling back
`ds^2 + (U ∘ s⁻¹)(s) g_S` along the arclength coordinate `(id, s)`. -/
noncomputable def doublyWarpedCylinderMetric
    (V U : ℝ → ℝ) (hV : ContDiff ℝ ∞ V) (hU : ContDiff ℝ ∞ U)
    {cV : ℝ} (hcV : 0 < cV) (hVpos : ∀ x, cV ≤ V x) (hUpos : ∀ x, 0 < U x) :
    SmoothRiemannianMetric WarpedCylinderModel WarpedCylinder :=
  let s := doublyWarpedArclengthDiffeo V hV hcV hVpos
  let W : ℝ → ℝ := fun y => U (s.symm y)
  have hW : ContDiff ℝ ∞ W := hU.comp s.symm.contDiff
  have hWpos : ∀ y, 0 < W y := fun y => hUpos (s.symm y)
  Diffeomorph.pullbackMetricCross (warpedCylinderMetricOfCoeff W hW hWpos)
    ((Diffeomorph.refl (𝓡 2) WarpedCylinderSphere ∞).prodCongr s)

private theorem doublyWarpedCylinderMetric_eq_pullback
    (V U : ℝ → ℝ) (hV : ContDiff ℝ ∞ V) (hU : ContDiff ℝ ∞ U)
    {cV : ℝ} (hcV : 0 < cV) (hVpos : ∀ x, cV ≤ V x) (hUpos : ∀ x, 0 < U x) :
    doublyWarpedCylinderMetric V U hV hU hcV hVpos hUpos =
      let s := doublyWarpedArclengthDiffeo V hV hcV hVpos
      let W : ℝ → ℝ := fun y => U (s.symm y)
      have hW : ContDiff ℝ ∞ W := hU.comp s.symm.contDiff
      have hWpos : ∀ y, 0 < W y := fun y => hUpos (s.symm y)
      Diffeomorph.pullbackMetricCross (warpedCylinderMetricOfCoeff W hW hWpos)
        ((Diffeomorph.refl (𝓡 2) WarpedCylinderSphere ∞).prodCongr s) := rfl

theorem doublyWarpedCylinderMetric_inner
    (V U : ℝ → ℝ) (hV : ContDiff ℝ ∞ V) (hU : ContDiff ℝ ∞ U)
    {cV : ℝ} (hcV : 0 < cV) (hVpos : ∀ x, cV ≤ V x) (hUpos : ∀ x, 0 < U x)
    (p : WarpedCylinder) (v w : TangentSpace WarpedCylinderModel p) :
    (doublyWarpedCylinderMetric V U hV hU hcV hVpos hUpos).inner p v w =
      V p.2 * (v.2 * w.2) + U p.2 * cylinderSphereMetric.inner p.1 v.1 w.1 := by
  rcases p with ⟨y, x⟩
  obtain ⟨v1, v2⟩ := v
  obtain ⟨w1, w2⟩ := w
  let s := doublyWarpedArclengthDiffeo V hV hcV hVpos
  let W : ℝ → ℝ := fun y => U (s.symm y)
  have hW : ContDiff ℝ ∞ W := hU.comp s.symm.contDiff
  have hWpos : ∀ y, 0 < W y := fun y => hUpos (s.symm y)
  have hsdiff : Differentiable ℝ (s : ℝ → ℝ) :=
    (contDiff_doublyWarpedArclengthDiffeo V hV hcV hVpos).differentiable (by simp)
  have hWval : W (s x) = U x := by
    change U (s.symm (s x)) = U x
    rw [s.symm_apply_apply]
  have hsq : (Real.sqrt (V x)) ^ 2 = V x :=
    Real.sq_sqrt (le_of_lt (lt_of_lt_of_le hcV (hVpos x)))
  rw [doublyWarpedCylinderMetric_eq_pullback, Diffeomorph.pullbackMetricCross_inner]
  change (warpedCylinderMetricOfCoeff W hW hWpos).inner (y, s x)
    (mfderiv WarpedCylinderModel WarpedCylinderModel
      (fun p : WarpedCylinder => (p.1, s p.2)) (y, x) (v1, v2))
    (mfderiv WarpedCylinderModel WarpedCylinderModel
      (fun p : WarpedCylinder => (p.1, s p.2)) (y, x) (w1, w2)) =
    V x * (v2 * w2) + U x * cylinderSphereMetric.inner y v1 w1
  rw [mfderiv_id_prod_arclength_apply (s : ℝ → ℝ) hsdiff y x v1 v2,
    mfderiv_id_prod_arclength_apply (s : ℝ → ℝ) hsdiff y x w1 w2]
  rw [warpedCylinderMetricOfCoeff_inner]
  rw [show deriv (s : ℝ → ℝ) x = Real.sqrt (V x) from
    deriv_doublyWarpedArclengthDiffeo V hV hcV hVpos x, hWval]
  change (Real.sqrt (V x) * v2) * (Real.sqrt (V x) * w2) +
      U x * cylinderSphereMetric.inner y v1 w1 =
    V x * (v2 * w2) + U x * cylinderSphereMetric.inner y v1 w1
  rw [show (Real.sqrt (V x) * v2) * (Real.sqrt (V x) * w2) =
      (Real.sqrt (V x)) ^ 2 * (v2 * w2) by ring, hsq]

/-! ## Chain rule for the arclength inverse -/

private theorem doubly_deriv_sqrt_comp
    (V : ℝ → ℝ) (hV : ContDiff ℝ ∞ V) {cV : ℝ} (hcV : 0 < cV)
    (hVpos : ∀ x, cV ≤ V x) (x : ℝ) :
    deriv (fun y => Real.sqrt (V y)) x =
      deriv V x / (2 * Real.sqrt (V x)) :=
  deriv_sqrt ((hV.differentiable (by simp)) x)
    (ne_of_gt (lt_of_lt_of_le hcV (hVpos x)))

private theorem doubly_contDiff_arclength_symm
    (V : ℝ → ℝ) (hV : ContDiff ℝ ∞ V) {cV : ℝ} (hcV : 0 < cV)
    (hVpos : ∀ x, cV ≤ V x) :
    ContDiff ℝ ∞ ((doublyWarpedArclengthDiffeo V hV hcV hVpos).symm : ℝ → ℝ) := by
  let s := doublyWarpedArclengthDiffeo V hV hcV hVpos
  have hcont : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ (s.symm : ℝ → ℝ) := s.symm.contMDiff
  exact contMDiff_iff_contDiff.mp hcont

private theorem deriv_arclength_symm_apply
    (V : ℝ → ℝ) (hV : ContDiff ℝ ∞ V) {cV : ℝ} (hcV : 0 < cV)
    (hVpos : ∀ x, cV ≤ V x) (x : ℝ) :
    deriv (doublyWarpedArclengthDiffeo V hV hcV hVpos).symm
      ((doublyWarpedArclengthDiffeo V hV hcV hVpos) x) = 1 / Real.sqrt (V x) := by
  let s := doublyWarpedArclengthDiffeo V hV hcV hVpos
  have hne : deriv (s : ℝ → ℝ) x ≠ 0 := by
    rw [deriv_doublyWarpedArclengthDiffeo]
    exact ne_of_gt (Real.sqrt_pos.mpr (lt_of_lt_of_le hcV (hVpos x)))
  have hleft : ∀ᶠ y in 𝓝 (s x), s (s.symm y) = y :=
    Filter.Eventually.of_forall fun y => s.apply_symm_apply y
  have hder_s : HasDerivAt (s : ℝ → ℝ) (deriv (s : ℝ → ℝ) x) (s.symm (s x)) := by
    rw [s.symm_apply_apply]
    exact ((s.contMDiff.contDiff.differentiable (by simp) x).hasDerivAt)
  have h : HasDerivAt (s.symm : ℝ → ℝ) ((deriv (s : ℝ → ℝ) x)⁻¹) (s x) :=
    hder_s.of_local_left_inverse s.symm.continuous.continuousAt hne hleft
  rw [h.deriv, deriv_doublyWarpedArclengthDiffeo, inv_eq_one_div]

private theorem deriv_deriv_arclength_symm_apply
    (V : ℝ → ℝ) (hV : ContDiff ℝ ∞ V) {cV : ℝ} (hcV : 0 < cV)
    (hVpos : ∀ x, cV ≤ V x) (x : ℝ) :
    deriv (deriv (doublyWarpedArclengthDiffeo V hV hcV hVpos).symm)
      ((doublyWarpedArclengthDiffeo V hV hcV hVpos) x) =
      - deriv V x / (2 * (V x)^2) := by
  let s := doublyWarpedArclengthDiffeo V hV hcV hVpos
  have hsymm_diff : Differentiable ℝ (s.symm : ℝ → ℝ) :=
    (doubly_contDiff_arclength_symm V hV hcV hVpos).differentiable (by simp)
  have hsymm_deriv_at (y : ℝ) :
      HasDerivAt (s.symm : ℝ → ℝ) ((deriv (s : ℝ → ℝ) (s.symm y))⁻¹) y := by
    have hne : deriv (s : ℝ → ℝ) (s.symm y) ≠ 0 := by
      rw [deriv_doublyWarpedArclengthDiffeo]
      exact ne_of_gt (Real.sqrt_pos.mpr (lt_of_lt_of_le hcV (hVpos (s.symm y))))
    have hleft : ∀ᶠ z in 𝓝 y, s (s.symm z) = z :=
      Filter.Eventually.of_forall fun z => s.apply_symm_apply z
    exact (show HasDerivAt (s : ℝ → ℝ) (deriv (s : ℝ → ℝ) (s.symm y)) (s.symm y) from
      ((s.contMDiff.contDiff.differentiable (by simp) (s.symm y)).hasDerivAt)).of_local_left_inverse
      s.symm.continuous.continuousAt hne hleft
  have hderiv_formula : deriv (s.symm : ℝ → ℝ) =
      fun y => (deriv (s : ℝ → ℝ) (s.symm y))⁻¹ := by
    funext y
    exact (hsymm_deriv_at y).deriv
  have hA_diff : DifferentiableAt ℝ (fun y => deriv (s : ℝ → ℝ) (s.symm y)) (s x) := by
    have hds : ContDiff ℝ ∞ (deriv (s : ℝ → ℝ)) :=
      (contDiff_infty_iff_deriv.mp (s.contMDiff.contDiff)).2
    exact ((hds.comp (doubly_contDiff_arclength_symm V hV hcV hVpos)).differentiable
      (by simp) (s x))
  have hA_ne : deriv (s : ℝ → ℝ) (s.symm (s x)) ≠ 0 := by
    rw [s.symm_apply_apply, deriv_doublyWarpedArclengthDiffeo]
    exact ne_of_gt (Real.sqrt_pos.mpr (lt_of_lt_of_le hcV (hVpos x)))
  have hderA : deriv (fun y => deriv (s : ℝ → ℝ) (s.symm y)) (s x) =
      deriv V x / (2 * V x) := by
    have hcomp := deriv_comp (h := (s.symm : ℝ → ℝ)) (h₂ := deriv (s : ℝ → ℝ))
      (x := s x) (by
        rw [s.symm_apply_apply]
        exact (contDiff_infty_iff_deriv.mp (s.contMDiff.contDiff)).2.differentiable
          (by simp) x) (hsymm_diff (s x))
    simp only [Function.comp_def] at hcomp
    have hds : deriv (s : ℝ → ℝ) x = Real.sqrt (V x) :=
      deriv_doublyWarpedArclengthDiffeo V hV hcV hVpos x
    have hdsymm : deriv (s.symm : ℝ → ℝ) (s x) = 1 / Real.sqrt (V x) :=
      deriv_arclength_symm_apply V hV hcV hVpos x
    rw [hcomp, hdsymm, s.symm_apply_apply]
    rw [show deriv (deriv (s : ℝ → ℝ)) x = deriv (fun y => Real.sqrt (V y)) x from
      congrArg (fun g : ℝ → ℝ => deriv g x)
        (funext fun y => deriv_doublyWarpedArclengthDiffeo V hV hcV hVpos y)]
    rw [doubly_deriv_sqrt_comp V hV hcV hVpos]
    have hVne : V x ≠ 0 := ne_of_gt (lt_of_lt_of_le hcV (hVpos x))
    have hsq : (Real.sqrt (V x)) ^ 2 = V x :=
      Real.sq_sqrt (le_of_lt (lt_of_lt_of_le hcV (hVpos x)))
    field_simp [hVne, ne_of_gt (Real.sqrt_pos.mpr (lt_of_lt_of_le hcV (hVpos x)))]
    rw [hsq]
  have hds : deriv (s : ℝ → ℝ) x = Real.sqrt (V x) :=
    deriv_doublyWarpedArclengthDiffeo V hV hcV hVpos x
  rw [hderiv_formula, deriv_fun_inv'' hA_diff hA_ne, hderA]
  rw [s.symm_apply_apply, hds]
  have hsq : (Real.sqrt (V x)) ^ 2 = V x :=
    Real.sq_sqrt (le_of_lt (lt_of_lt_of_le hcV (hVpos x)))
  have hVne : V x ≠ 0 := ne_of_gt (lt_of_lt_of_le hcV (hVpos x))
  rw [hsq]
  field_simp [hVne]
  try ring

theorem deriv_sphericalCoeff_at
    (V U : ℝ → ℝ) (hV : ContDiff ℝ ∞ V) (hU : ContDiff ℝ ∞ U)
    {cV : ℝ} (hcV : 0 < cV) (hVpos : ∀ x, cV ≤ V x) (x : ℝ) :
    deriv (fun y => U ((doublyWarpedArclengthDiffeo V hV hcV hVpos).symm y))
      ((doublyWarpedArclengthDiffeo V hV hcV hVpos) x) =
      deriv U x / Real.sqrt (V x) := by
  let s := doublyWarpedArclengthDiffeo V hV hcV hVpos
  have hsymm_diff : Differentiable ℝ (s.symm : ℝ → ℝ) :=
    (doubly_contDiff_arclength_symm V hV hcV hVpos).differentiable (by simp)
  have hcomp := deriv_comp (h := (s.symm : ℝ → ℝ)) (h₂ := U) (x := s x)
    (by rw [s.symm_apply_apply]; exact (hU.differentiable (by simp)) x) (hsymm_diff (s x))
  simp only [Function.comp_def] at hcomp
  rw [s.symm_apply_apply, deriv_arclength_symm_apply] at hcomp
  change deriv (fun y => U (s.symm y)) (s x) = deriv U x / Real.sqrt (V x)
  rw [hcomp]
  ring

theorem deriv_deriv_sphericalCoeff_at
    (V U : ℝ → ℝ) (hV : ContDiff ℝ ∞ V) (hU : ContDiff ℝ ∞ U)
    {cV : ℝ} (hcV : 0 < cV) (hVpos : ∀ x, cV ≤ V x) (x : ℝ) :
    deriv (deriv (fun y => U ((doublyWarpedArclengthDiffeo V hV hcV hVpos).symm y)))
      ((doublyWarpedArclengthDiffeo V hV hcV hVpos) x) =
      deriv (deriv U) x / V x - deriv U x * deriv V x / (2 * (V x)^2) := by
  let s := doublyWarpedArclengthDiffeo V hV hcV hVpos
  have hsymm_diff : Differentiable ℝ (s.symm : ℝ → ℝ) :=
    (doubly_contDiff_arclength_symm V hV hcV hVpos).differentiable (by simp)
  have hderiv_formula : deriv (fun y => U (s.symm y)) =
      fun y => deriv U (s.symm y) * deriv (s.symm : ℝ → ℝ) y := by
    funext y
    exact deriv_comp (h := (s.symm : ℝ → ℝ)) (h₂ := U) (x := y)
      ((hU.differentiable (by simp)) (s.symm y)) (hsymm_diff y)
  rw [hderiv_formula]
  change deriv ((fun y => deriv U (s.symm y)) *
      (fun y => deriv (s.symm : ℝ → ℝ) y)) (s x) = _
  have h1 : DifferentiableAt ℝ (fun y => deriv U (s.symm y)) (s x) := by
    have hdU : ContDiff ℝ ∞ (deriv U) := (contDiff_infty_iff_deriv.mp hU).2
    exact ((hdU.comp (doubly_contDiff_arclength_symm V hV hcV hVpos)).differentiable
      (by simp) (s x))
  have h2 : DifferentiableAt ℝ (deriv (s.symm : ℝ → ℝ)) (s x) := by
    have hdsymm : ContDiff ℝ ∞ (deriv (s.symm : ℝ → ℝ)) :=
      (contDiff_infty_iff_deriv.mp (doubly_contDiff_arclength_symm V hV hcV hVpos)).2
    exact hdsymm.differentiable (by simp) (s x)
  rw [deriv_mul h1 h2]
  have hterm1 : deriv (fun y => deriv U (s.symm y)) (s x) =
      deriv (deriv U) x * (1 / Real.sqrt (V x)) := by
    have hcomp := deriv_comp (h := (s.symm : ℝ → ℝ)) (h₂ := deriv U) (x := s x)
      (((contDiff_infty_iff_deriv.mp hU).2.differentiable (by simp)) (s.symm (s x)))
      (hsymm_diff (s x))
    rw [s.symm_apply_apply, deriv_arclength_symm_apply] at hcomp
    exact hcomp
  rw [hterm1, deriv_deriv_arclength_symm_apply]
  rw [s.symm_apply_apply, deriv_arclength_symm_apply V hV hcV hVpos]
  have hVne : V x ≠ 0 := ne_of_gt (lt_of_lt_of_le hcV (hVpos x))
  have hsq : (Real.sqrt (V x)) ^ 2 = V x :=
    Real.sq_sqrt (le_of_lt (lt_of_lt_of_le hcV (hVpos x)))
  field_simp [hVne, ne_of_gt (Real.sqrt_pos.mpr (lt_of_lt_of_le hcV (hVpos x)))]
  rw [hsq]
  ring

/-! ## Exact scalar curvature of `V dx^2 + U g_S` -/

theorem metricScalarAt_doublyWarpedCylinderMetric_pullback
    (V U : ℝ → ℝ) (hV : ContDiff ℝ ∞ V) (hU : ContDiff ℝ ∞ U)
    {cV : ℝ} (hcV : 0 < cV) (hVpos : ∀ x, cV ≤ V x) (hUpos : ∀ x, 0 < U x)
    (p : WarpedCylinder) :
    metricScalarAt (doublyWarpedCylinderMetric V U hV hU hcV hVpos hUpos) p =
      let s := doublyWarpedArclengthDiffeo V hV hcV hVpos
      let W : ℝ → ℝ := fun y => U (s.symm y)
      have hW : ContDiff ℝ ∞ W := hU.comp s.symm.contDiff
      have hWpos : ∀ y, 0 < W y := fun y => hUpos (s.symm y)
      metricScalarAt (warpedCylinderMetricOfCoeff W hW hWpos) (p.1, s p.2) := by
  rw [doublyWarpedCylinderMetric_eq_pullback]
  exact DifferentialGeometry.CheegerGromovCompactness.metricScalar_cross _ _ _

theorem metricScalarAt_doublyWarpedCylinderMetric
    (V U : ℝ → ℝ) (hV : ContDiff ℝ ∞ V) (hU : ContDiff ℝ ∞ U)
    {cV : ℝ} (hcV : 0 < cV) (hVpos : ∀ x, cV ≤ V x) (hUpos : ∀ x, 0 < U x)
    (y : WarpedCylinderSphere) (x : ℝ) :
    metricScalarAt (doublyWarpedCylinderMetric V U hV hU hcV hVpos hUpos) (y, x) =
      1 / U x - 2 * deriv (deriv U) x / (V x * U x) +
        deriv U x * deriv V x / ((V x)^2 * U x) +
        (deriv U x) ^ 2 / (2 * V x * (U x) ^ 2) := by
  let s := doublyWarpedArclengthDiffeo V hV hcV hVpos
  let W : ℝ → ℝ := fun z => U (s.symm z)
  have hW : ContDiff ℝ ∞ W := hU.comp s.symm.contDiff
  have hWpos : ∀ z, 0 < W z := fun z => hUpos (s.symm z)
  have hWval : W (s x) = U x := by
    change U (s.symm (s x)) = U x
    rw [s.symm_apply_apply]
  have hW1 : deriv W (s x) = deriv U x / Real.sqrt (V x) :=
    deriv_sphericalCoeff_at V U hV hU hcV hVpos x
  have hW2 : deriv (deriv W) (s x) =
      deriv (deriv U) x / V x - deriv U x * deriv V x / (2 * (V x)^2) :=
    deriv_deriv_sphericalCoeff_at V U hV hU hcV hVpos x
  rw [metricScalarAt_doublyWarpedCylinderMetric_pullback]
  change metricScalarAt (warpedCylinderMetricOfCoeff W hW hWpos) (y, s x) = _
  rw [metricScalarAt_warpedCylinderMetricOfCoeff]
  rw [hWval, hW1, hW2]
  have hVne : V x ≠ 0 := ne_of_gt (lt_of_lt_of_le hcV (hVpos x))
  have hUne : U x ≠ 0 := ne_of_gt (hUpos x)
  have hsqrt_sq : (Real.sqrt (V x)) ^ 2 = V x :=
    Real.sq_sqrt (le_of_lt (lt_of_lt_of_le hcV (hVpos x)))
  field_simp [hVne, hUne]
  rw [hsqrt_sq]
  field_simp [hVne]
  ring

/-! ## Curvature of `ds^2 + W(s) g_S` in terms of `W` -/

theorem doubly_deriv_sqrt_comp_pointwise
    (W : ℝ → ℝ) (hW : ContDiff ℝ ∞ W) (hWpos : ∀ y, 0 < W y) (y : ℝ) :
    deriv (fun z => Real.sqrt (W z)) y = deriv W y / (2 * Real.sqrt (W y)) :=
  deriv_sqrt ((hW.differentiable (by simp)) y) (ne_of_gt (hWpos y))

private theorem doubly_deriv_deriv_sqrt_comp
    (W : ℝ → ℝ) (hW : ContDiff ℝ ∞ W) (hWpos : ∀ y, 0 < W y) (y : ℝ) :
    deriv (deriv (fun z => Real.sqrt (W z))) y =
      deriv (deriv W) y / (2 * Real.sqrt (W y)) -
        (deriv W y) ^ 2 / (4 * (Real.sqrt (W y)) ^ 3) := by
  have hd : deriv (fun z => Real.sqrt (W z)) =
      fun z => deriv W z / (2 * Real.sqrt (W z)) := by
    funext z
    exact doubly_deriv_sqrt_comp_pointwise W hW hWpos z
  rw [hd]
  have hnum : DifferentiableAt ℝ (fun z => deriv W z) y :=
    (contDiff_infty_iff_deriv.mp hW).2.differentiable (by simp) y
  have hsqrt : ContDiff ℝ ∞ (fun z => Real.sqrt (W z)) :=
    hW.sqrt (fun z => ne_of_gt (hWpos z))
  have hden : DifferentiableAt ℝ (fun z => 2 * Real.sqrt (W z)) y :=
    (contDiff_const.mul hsqrt).differentiable (by simp) y
  have hden_ne : (2 * Real.sqrt (W y)) ≠ 0 := by
    have : 0 < Real.sqrt (W y) := Real.sqrt_pos.mpr (hWpos y)
    positivity
  rw [deriv_fun_div hnum hden hden_ne]
  have hd2 : deriv (fun z => 2 * Real.sqrt (W z)) y =
      2 * (deriv W y / (2 * Real.sqrt (W y))) := by
    rw [deriv_const_mul (2 : ℝ) (hsqrt.differentiable (by simp) y)]
    exact congrArg (fun z => 2 * z)
      (doubly_deriv_sqrt_comp_pointwise W hW hWpos y)
  rw [hd2]
  have hsq : (Real.sqrt (W y)) ^ 2 = W y := Real.sq_sqrt (le_of_lt (hWpos y))
  field_simp [ne_of_gt (hWpos y)]
  ring

theorem radial_ricci_formula_of_sqrt
    (W : ℝ → ℝ) (hW : ContDiff ℝ ∞ W) (hWpos : ∀ y, 0 < W y) (y : ℝ) :
    -2 * deriv (deriv (fun z => Real.sqrt (W z))) y / Real.sqrt (W y) =
      - deriv (deriv W) y / W y + (deriv W y)^2 / (2 * (W y)^2) := by
  rw [doubly_deriv_deriv_sqrt_comp W hW hWpos]
  have hsq : (Real.sqrt (W y)) ^ 2 = W y := Real.sq_sqrt (le_of_lt (hWpos y))
  have hsqrt_ne : Real.sqrt (W y) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (hWpos y))
  have hcube : (Real.sqrt (W y)) ^ 3 = W y * Real.sqrt (W y) := by
    calc (Real.sqrt (W y)) ^ 3 = (Real.sqrt (W y)) ^ 2 * Real.sqrt (W y) := by ring
      _ = W y * Real.sqrt (W y) := by rw [hsq]
  rw [hcube]
  field_simp [ne_of_gt (hWpos y), hsqrt_ne]
  rw [hsq]
  ring

theorem vertical_ricci_formula_of_sqrt
    (W : ℝ → ℝ) (hW : ContDiff ℝ ∞ W) (hWpos : ∀ y, 0 < W y) (y : ℝ) :
    1 / (2 * (Real.sqrt (W y))^2) -
        deriv (deriv (fun z => Real.sqrt (W z))) y / Real.sqrt (W y) -
        (deriv (fun z => Real.sqrt (W z)) y / Real.sqrt (W y))^2 =
      (1 - deriv (deriv W) y) / (2 * W y) := by
  rw [doubly_deriv_deriv_sqrt_comp W hW hWpos,
    doubly_deriv_sqrt_comp_pointwise W hW hWpos]
  have hsq : (Real.sqrt (W y)) ^ 2 = W y := Real.sq_sqrt (le_of_lt (hWpos y))
  have hsqrt_ne : Real.sqrt (W y) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (hWpos y))
  have hcube : (Real.sqrt (W y)) ^ 3 = W y * Real.sqrt (W y) := by
    calc (Real.sqrt (W y)) ^ 3 = (Real.sqrt (W y)) ^ 2 * Real.sqrt (W y) := by ring
      _ = W y * Real.sqrt (W y) := by rw [hsq]
  rw [hcube, hsq]
  field_simp [ne_of_gt (hWpos y), hsqrt_ne]
  have hfour : (Real.sqrt (W y)) ^ 4 = (W y) ^ 2 := by
    calc (Real.sqrt (W y)) ^ 4 = ((Real.sqrt (W y)) ^ 2) ^ 2 := by ring
      _ = (W y) ^ 2 := by rw [hsq]
  rw [hfour, hsq]
  ring

theorem metricRicciAt_smul_pair
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [CompleteSpace E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
    [BoundarylessManifold I M] [I.Boundaryless]
    (g : SmoothRiemannianMetric I M) (x : M) (c : ℝ) (v : TangentSpace I x) :
    metricRicciAt g x (vec2 (c • v) (c • v)) =
      c ^ 2 * metricRicciAt g x (vec2 v v) := by
  rw [metricRicciAt_apply_eq_ricciTensor, metricRicciAt_apply_eq_ricciTensor]
  rw [ContinuousLinearMap.map_smul, ContinuousLinearMap.map_smul]
  simp only [smul_apply, smul_eq_mul]
  ring

/-! ## Exact Ricci curvature of `V dx^2 + U g_S` -/

theorem metricRicciAt_doublyWarpedCylinderMetric_pullback
    (V U : ℝ → ℝ) (hV : ContDiff ℝ ∞ V) (hU : ContDiff ℝ ∞ U)
    {cV : ℝ} (hcV : 0 < cV) (hVpos : ∀ x, cV ≤ V x) (hUpos : ∀ x, 0 < U x)
    (y : WarpedCylinderSphere) (x : ℝ)
    (v w : TangentSpace WarpedCylinderModel (y, x)) :
    metricRicciAt (doublyWarpedCylinderMetric V U hV hU hcV hVpos hUpos) (y, x)
        (vec2 v w) =
      let s := doublyWarpedArclengthDiffeo V hV hcV hVpos
      let W : ℝ → ℝ := fun z => U (s.symm z)
      have hW : ContDiff ℝ ∞ W := hU.comp s.symm.contDiff
      have hWpos : ∀ z, 0 < W z := fun z => hUpos (s.symm z)
      metricRicciAt (warpedCylinderMetricOfCoeff W hW hWpos) (y, s x)
        (vec2 (mfderiv WarpedCylinderModel WarpedCylinderModel
            (fun p : WarpedCylinder => (p.1, s p.2)) (y, x) v)
          (mfderiv WarpedCylinderModel WarpedCylinderModel
            (fun p : WarpedCylinder => (p.1, s p.2)) (y, x) w)) := by
  let s := doublyWarpedArclengthDiffeo V hV hcV hVpos
  let W : ℝ → ℝ := fun z => U (s.symm z)
  have hW : ContDiff ℝ ∞ W := hU.comp s.symm.contDiff
  have hWpos : ∀ z, 0 < W z := fun z => hUpos (s.symm z)
  rw [doublyWarpedCylinderMetric_eq_pullback]
  change metricRicciAt (Diffeomorph.pullbackMetricCross
      (warpedCylinderMetricOfCoeff W hW hWpos)
      ((Diffeomorph.refl (𝓡 2) WarpedCylinderSphere ∞).prodCongr s))
      (y, x) (vec2 v w) = _
  have hPhi : (⇑((Diffeomorph.refl (𝓡 2) WarpedCylinderSphere ∞).prodCongr s) :
      WarpedCylinder → WarpedCylinder) = fun p => (p.1, s p.2) := by
    rw [Diffeomorph.coe_prodCongr]
    rfl
  rw [← metricRicci_apply,
    DifferentialGeometry.CheegerGromovCompactness.metricRicci_cross,
    metricRicci_apply]
  rw [hPhi]
  congr 1
  funext q
  fin_cases q <;> rfl



/-! ## Exact diagonal Ricci curvature of `V dx^2 + U g_S` -/

private theorem mfderiv_id_prod_arclength_apply_arbitrary
    (s : ℝ ≃ₘ⟮𝓘(ℝ, ℝ), 𝓘(ℝ, ℝ)⟯ ℝ) (hs : Differentiable ℝ (s : ℝ → ℝ))
    (y : WarpedCylinderSphere) (x : ℝ)
    (v : TangentSpace WarpedCylinderModel (y, x)) :
    mfderiv WarpedCylinderModel WarpedCylinderModel
      (fun p : WarpedCylinder => (p.1, s p.2)) (y, x) v =
      (v.1, deriv s x * v.2) := by
  let v1 : EuclideanSpace ℝ (Fin 2) := v.1
  let v2 : ℝ := v.2
  have hv : v = (v1, v2) := by cases v; rfl
  rw [hv]
  change mfderiv WarpedCylinderModel WarpedCylinderModel
      (fun p : WarpedCylinder => (p.1, s p.2)) (y, x)
      ((v1, v2) : EuclideanSpace ℝ (Fin 2) × ℝ) =
      (v1, deriv s x * v2)
  have hfst : MDifferentiableAt WarpedCylinderModel (𝓡 2)
      (fun p : WarpedCylinder => p.1) (y, x) := mdifferentiableAt_fst
  have hsnd : MDifferentiableAt WarpedCylinderModel 𝓘(ℝ, ℝ)
      (fun p : WarpedCylinder => s p.2) (y, x) :=
    (hs x).mdifferentiableAt.comp (y, x) mdifferentiableAt_snd
  rw [mfderiv_prodMk hfst hsnd]
  rw [mfderiv_fst]
  have hcomp : mfderiv WarpedCylinderModel 𝓘(ℝ, ℝ)
      (fun p : WarpedCylinder => s p.2) (y, x) =
      (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) s x).comp
        (mfderiv WarpedCylinderModel 𝓘(ℝ, ℝ) (fun p : WarpedCylinder => p.2) (y, x)) :=
    mfderiv_comp (y, x) (hs x).mdifferentiableAt mdifferentiableAt_snd
  rw [hcomp, mfderiv_snd]
  change ((ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 2)) ℝ).prod
      ((mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) s x).comp
        (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 2)) ℝ))) (v1, v2) =
      (v1, deriv s x * v2)
  simp only [ContinuousLinearMap.prod_apply, ContinuousLinearMap.comp_apply]
  have hder : (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) s x) v2 = deriv s x * v2 := by
    rw [mfderiv_eq_fderiv]
    change (NormedSpace.fromTangentSpace (𝕜 := ℝ) (s x)).symm
      ((fderiv ℝ s x) ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x) v2)) = deriv s x * v2
    rw [show (NormedSpace.fromTangentSpace (𝕜 := ℝ) x) v2 = v2 from rfl,
      show (NormedSpace.fromTangentSpace (𝕜 := ℝ) (s x)).symm ((fderiv ℝ s x) v2) =
        (fderiv ℝ s x) v2 from rfl]
    rw [← fderiv_apply_one_eq_deriv (f := s) (x := x)]
    calc (fderiv ℝ s x) v2 = (fderiv ℝ s x) (v2 • (1 : ℝ)) := by
          rw [smul_eq_mul, mul_one]
      _ = v2 • (fderiv ℝ s x) (1 : ℝ) := ContinuousLinearMap.map_smul _ _ _
      _ = deriv s x * v2 := by rw [fderiv_apply_one_eq_deriv, smul_eq_mul]; ring
  change (v1, (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) s x) v2) = (v1, deriv s x * v2)
  rw [hder]

private theorem metricRicciAt_warpedCylinderMetricOfCoeff_radial
    (W : ℝ → ℝ) (hW : ContDiff ℝ ∞ W) (hWpos : ∀ z, 0 < W z)
    (y : WarpedCylinderSphere) (x : ℝ) (k : ℝ) :
    metricRicciAt (warpedCylinderMetricOfCoeff W hW hWpos) (y, x)
      (vec2 ((0 : EuclideanSpace ℝ (Fin 2)), k) ((0 : EuclideanSpace ℝ (Fin 2)), k)) =
      k^2 * (- deriv (deriv W) x / W x + (deriv W x)^2 / (2 * (W x)^2)) := by
  change metricRicciAt (warpedCylinderMetric (fun z => Real.sqrt (W z))
    (hW.sqrt (fun z => ne_of_gt (hWpos z)))
    (fun z => Real.sqrt_pos.mpr (hWpos z))) (y, x)
    (vec2 ((0 : EuclideanSpace ℝ (Fin 2)), k) ((0 : EuclideanSpace ℝ (Fin 2)), k)) = _
  have hu : ((0 : EuclideanSpace ℝ (Fin 2)), k) =
      k • ((0 : EuclideanSpace ℝ (Fin 2)), (1 : ℝ)) := by
    ext <;> simp
  rw [hu, metricRicciAt_smul_pair, metricRicciAt_warpedCylinderMetric_radial,
    radial_ricci_formula_of_sqrt W hW hWpos]

theorem metricRicciAt_doublyWarpedCylinderMetric_radial
    (V U : ℝ → ℝ) (hV : ContDiff ℝ ∞ V) (hU : ContDiff ℝ ∞ U)
    {cV : ℝ} (hcV : 0 < cV) (hVpos : ∀ x, cV ≤ V x) (hUpos : ∀ x, 0 < U x)
    (y : WarpedCylinderSphere) (x : ℝ) :
    metricRicciAt (doublyWarpedCylinderMetric V U hV hU hcV hVpos hUpos) (y, x)
      (vec2 (((0 : EuclideanSpace ℝ (Fin 2)), (1 : ℝ)) :
          TangentSpace WarpedCylinderModel (y, x))
        (((0 : EuclideanSpace ℝ (Fin 2)), (1 : ℝ)) :
          TangentSpace WarpedCylinderModel (y, x))) =
      - deriv (deriv U) x / U x +
        deriv U x * deriv V x / (2 * V x * U x) +
        (deriv U x) ^ 2 / (2 * (U x) ^ 2) := by
  let s := doublyWarpedArclengthDiffeo V hV hcV hVpos
  let W : ℝ → ℝ := fun z => U (s.symm z)
  have hW : ContDiff ℝ ∞ W := hU.comp s.symm.contDiff
  have hWpos : ∀ z, 0 < W z := fun z => hUpos (s.symm z)
  have hVx : 0 < V x := lt_of_lt_of_le hcV (hVpos x)
  have hsqV : (Real.sqrt (V x)) ^ 2 = V x := Real.sq_sqrt hVx.le
  have hWval : W (s x) = U x := by
    change U (s.symm (s x)) = U x
    rw [s.symm_apply_apply]
  have hsdiff : Differentiable ℝ (s : ℝ → ℝ) :=
    (contDiff_doublyWarpedArclengthDiffeo V hV hcV hVpos).differentiable (by simp)
  let v : TangentSpace WarpedCylinderModel (y, x) :=
    ((0 : EuclideanSpace ℝ (Fin 2)), (1 : ℝ))
  change (metricRicciAt (doublyWarpedCylinderMetric V U hV hU hcV hVpos hUpos) (y, x)
    (vec2 v v)) = _
  rw [metricRicciAt_doublyWarpedCylinderMetric_pullback]
  dsimp only
  rw [mfderiv_id_prod_arclength_apply_arbitrary
    (doublyWarpedArclengthDiffeo V hV hcV hVpos) hsdiff y x v]
  dsimp only [v]
  rw [deriv_doublyWarpedArclengthDiffeo]
  norm_num
  rw [metricRicciAt_warpedCylinderMetricOfCoeff_radial W hW hWpos y (s x) (Real.sqrt (V x))]
  rw [hsqV, hWval]
  rw [deriv_sphericalCoeff_at V U hV hU hcV hVpos x,
    deriv_deriv_sphericalCoeff_at V U hV hU hcV hVpos x]
  have hUne : U x ≠ 0 := ne_of_gt (hUpos x)
  have hsqrtV : Real.sqrt (V x) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hVx)
  field_simp [hVx.ne', hUne, hsqrtV]
  rw [hsqV]
  ring

private theorem metricRicciAt_warpedCylinderMetricOfCoeff_vertical
    (W : ℝ → ℝ) (hW : ContDiff ℝ ∞ W) (hWpos : ∀ z, 0 < W z)
    (y : WarpedCylinderSphere) (x : ℝ)
    (b : Module.Basis (Fin 2) ℝ (TangentSpace (𝓡 2) y))
    (hb : ∀ i j, cylinderSphereMetric.inner y (b i) (b j) =
      if i = j then (1 : ℝ) else 0)
    (a : Fin 2) :
    metricRicciAt (warpedCylinderMetricOfCoeff W hW hWpos) (y, x)
      (vec2 (((b a : EuclideanSpace ℝ (Fin 2)), (0 : ℝ)) : EuclideanSpace ℝ (Fin 2) × ℝ)
        (((b a : EuclideanSpace ℝ (Fin 2)), (0 : ℝ)) : EuclideanSpace ℝ (Fin 2) × ℝ)) =
      (1 - deriv (deriv W) x) / 2 := by
  change metricRicciAt (warpedCylinderMetric (fun z => Real.sqrt (W z))
    (hW.sqrt (fun z => ne_of_gt (hWpos z)))
    (fun z => Real.sqrt_pos.mpr (hWpos z))) (y, x)
    (vec2 (((b a : EuclideanSpace ℝ (Fin 2)), (0 : ℝ)) : EuclideanSpace ℝ (Fin 2) × ℝ)
      (((b a : EuclideanSpace ℝ (Fin 2)), (0 : ℝ)) : EuclideanSpace ℝ (Fin 2) × ℝ)) = _
  have hsqrt_pos : 0 < Real.sqrt (W x) := Real.sqrt_pos.mpr (hWpos x)
  have hsqrt_ne : Real.sqrt (W x) ≠ 0 := ne_of_gt hsqrt_pos
  let u : EuclideanSpace ℝ (Fin 2) × ℝ :=
    (((Real.sqrt (W x))⁻¹ • b a : EuclideanSpace ℝ (Fin 2)), (0 : ℝ))
  have hk : (((b a : EuclideanSpace ℝ (Fin 2)), (0 : ℝ)) :
      EuclideanSpace ℝ (Fin 2) × ℝ) = Real.sqrt (W x) • u := by
    apply Prod.ext
    · change b a = Real.sqrt (W x) • ((Real.sqrt (W x))⁻¹ • b a)
      rw [smul_smul, mul_inv_cancel₀ hsqrt_ne, one_smul]
    · simp [u]
  rw [hk, metricRicciAt_smul_pair,
    metricRicciAt_warpedCylinderMetric_vertical (b := b) (hb := hb) (a := a),
    vertical_ricci_formula_of_sqrt W hW hWpos]
  have hsq : (Real.sqrt (W x)) ^ 2 = W x := Real.sq_sqrt (hWpos x).le
  rw [hsq]
  field_simp [ne_of_gt (hWpos x)]

/-- Value on a `g_S`-unit vector `b a` (not on a unit vector of the full metric).
The full-metric unit vertical vector is `U^{-1/2} • b a`, so its Ricci value is this
expression divided by `U` (equivalently `(1 - U''/V + U'V'/(2V²))/(2U)`). -/
theorem metricRicciAt_doublyWarpedCylinderMetric_vertical
    (V U : ℝ → ℝ) (hV : ContDiff ℝ ∞ V) (hU : ContDiff ℝ ∞ U)
    {cV : ℝ} (hcV : 0 < cV) (hVpos : ∀ x, cV ≤ V x) (hUpos : ∀ x, 0 < U x)
    (y : WarpedCylinderSphere) (x : ℝ)
    (b : Module.Basis (Fin 2) ℝ (TangentSpace (𝓡 2) y))
    (hb : ∀ i j, cylinderSphereMetric.inner y (b i) (b j) =
      if i = j then (1 : ℝ) else 0)
    (a : Fin 2) :
    metricRicciAt (doublyWarpedCylinderMetric V U hV hU hcV hVpos hUpos) (y, x)
      (vec2 (((b a : EuclideanSpace ℝ (Fin 2)), (0 : ℝ)) : TangentSpace WarpedCylinderModel (y, x))
        (((b a : EuclideanSpace ℝ (Fin 2)), (0 : ℝ)) : TangentSpace WarpedCylinderModel (y, x))) =
      (1 - deriv (deriv U) x / V x +
        deriv U x * deriv V x / (2 * (V x)^2)) / 2 := by
  let s := doublyWarpedArclengthDiffeo V hV hcV hVpos
  let W : ℝ → ℝ := fun z => U (s.symm z)
  have hW : ContDiff ℝ ∞ W := hU.comp s.symm.contDiff
  have hWpos : ∀ z, 0 < W z := fun z => hUpos (s.symm z)
  have hWval : W (s x) = U x := by
    change U (s.symm (s x)) = U x
    rw [s.symm_apply_apply]
  have hsdiff : Differentiable ℝ (s : ℝ → ℝ) :=
    (contDiff_doublyWarpedArclengthDiffeo V hV hcV hVpos).differentiable (by simp)
  let v : TangentSpace WarpedCylinderModel (y, x) :=
    (((b a : EuclideanSpace ℝ (Fin 2)), (0 : ℝ)) : EuclideanSpace ℝ (Fin 2) × ℝ)
  change (metricRicciAt (doublyWarpedCylinderMetric V U hV hU hcV hVpos hUpos) (y, x)
    (vec2 v v)) = _
  rw [metricRicciAt_doublyWarpedCylinderMetric_pullback]
  dsimp only
  rw [mfderiv_id_prod_arclength_apply_arbitrary
    (doublyWarpedArclengthDiffeo V hV hcV hVpos) hsdiff y x v]
  simp only [v, mul_zero]
  rw [metricRicciAt_warpedCylinderMetricOfCoeff_vertical
    W hW hWpos y (s x) b hb a]
  rw [deriv_deriv_sphericalCoeff_at V U hV hU hcV hVpos x]
  have hVx : 0 < V x := lt_of_lt_of_le hcV (hVpos x)
  field_simp [hVx.ne']
  ring

/-! ## The slow-reference polynomial form `V = 1 + α x^2`, `U = 1 + β (x^2 - 2)` -/

/-- The polynomial radial coefficient `V = 1 + α x^2`, a polynomial model of the
slow-reference radial coefficient `v^2` of `paper/generic-type-i.tex` lines 5180--5183
(`v = sqrt V`); this is the ansatz requested by packet Goal 3, not the manuscript's
log-integral `slowReferenceV`. -/
noncomputable def slowReferencePolynomialV (α : ℝ) (x : ℝ) : ℝ := 1 + α * x ^ 2

/-- The polynomial spherical coefficient `U = 1 + β (x^2 - 2)`. At `λ = 1` and `β = a`
this is the manuscript coefficient `U = c_a + a x^2 = 1 + a(x^2 - 2)` of
`paper/generic-type-i.tex` lines 5180 and 4683; it is the ansatz requested by packet Goal 3,
not the full `slowReferenceU a λ x = c_a λ + a x^2`. -/
noncomputable def slowReferencePolynomialU (β : ℝ) (x : ℝ) : ℝ :=
  1 + β * (x ^ 2 - 2)

theorem contDiff_slowReferencePolynomialV (α : ℝ) :
    ContDiff ℝ ∞ (slowReferencePolynomialV α) := by
  unfold slowReferencePolynomialV
  fun_prop

theorem contDiff_slowReferencePolynomialU (β : ℝ) :
    ContDiff ℝ ∞ (slowReferencePolynomialU β) := by
  unfold slowReferencePolynomialU
  fun_prop

theorem deriv_slowReferencePolynomialV (α x : ℝ) :
    deriv (slowReferencePolynomialV α) x = 2 * α * x := by
  have hfun : slowReferencePolynomialV α = fun y => 1 + α * y ^ 2 := by
    funext y
    rfl
  rw [hfun, deriv_const_add, deriv_const_mul_field, deriv_pow_field]
  norm_num
  ring

theorem deriv_deriv_slowReferencePolynomialV (α x : ℝ) :
    deriv (deriv (slowReferencePolynomialV α)) x = 2 * α := by
  rw [show deriv (slowReferencePolynomialV α) = fun y => 2 * α * y from
    funext (deriv_slowReferencePolynomialV α)]
  exact deriv_const_mul_id (2 * α)

theorem deriv_slowReferencePolynomialU (β x : ℝ) :
    deriv (slowReferencePolynomialU β) x = 2 * β * x := by
  have hfun : slowReferencePolynomialU β = fun y => (1 - 2 * β) + β * y ^ 2 := by
    funext y
    unfold slowReferencePolynomialU
    ring
  rw [hfun, deriv_const_add, deriv_const_mul_field, deriv_pow_field]
  norm_num
  ring

theorem deriv_deriv_slowReferencePolynomialU (β x : ℝ) :
    deriv (deriv (slowReferencePolynomialU β)) x = 2 * β := by
  rw [show deriv (slowReferencePolynomialU β) = fun y => 2 * β * y from
    funext (deriv_slowReferencePolynomialU β)]
  exact deriv_const_mul_id (2 * β)

theorem positive_slowReferencePolynomialV {α : ℝ} (hα : 0 ≤ α) (x : ℝ) :
    0 < slowReferencePolynomialV α x := by
  unfold slowReferencePolynomialV
  nlinarith [sq_nonneg x, mul_nonneg hα (sq_nonneg x)]

theorem positive_slowReferencePolynomialU {β : ℝ} (hβ0 : 0 ≤ β) (hβ : β < 1 / 2)
    (x : ℝ) : 0 < slowReferencePolynomialU β x := by
  unfold slowReferencePolynomialU
  nlinarith [sq_nonneg x, mul_nonneg hβ0 (sq_nonneg x)]

/-- Exact scalar curvature of the polynomial slow-reference form. -/
theorem metricScalarAt_slowReferencePolynomial
    (α β : ℝ) (hα : 0 ≤ α) (hβ0 : 0 ≤ β) (hβ : β < 1 / 2)
    (y : WarpedCylinderSphere) (x : ℝ) :
    metricScalarAt (doublyWarpedCylinderMetric
      (slowReferencePolynomialV α) (slowReferencePolynomialU β)
      (contDiff_slowReferencePolynomialV α) (contDiff_slowReferencePolynomialU β)
      (cV := 1) zero_lt_one (fun z => by
        unfold slowReferencePolynomialV
        nlinarith [sq_nonneg z, mul_nonneg hα (sq_nonneg z)])
      (fun z => positive_slowReferencePolynomialU hβ0 hβ z)) (y, x) =
      1 / slowReferencePolynomialU β x -
        2 * (2 * β) / (slowReferencePolynomialV α x * slowReferencePolynomialU β x) +
        (2 * β * x) * (2 * α * x) /
          ((slowReferencePolynomialV α x)^2 * slowReferencePolynomialU β x) +
        (2 * β * x)^2 / (2 * slowReferencePolynomialV α x *
          (slowReferencePolynomialU β x)^2) := by
  rw [metricScalarAt_doublyWarpedCylinderMetric]
  rw [deriv_deriv_slowReferencePolynomialU,
    deriv_slowReferencePolynomialU, deriv_slowReferencePolynomialV]

/-- Exact radial Ricci curvature of the polynomial slow-reference form. -/
theorem metricRicciAt_slowReferencePolynomial_radial
    (α β : ℝ) (hα : 0 ≤ α) (hβ0 : 0 ≤ β) (hβ : β < 1 / 2)
    (y : WarpedCylinderSphere) (x : ℝ) :
    metricRicciAt (doublyWarpedCylinderMetric
      (slowReferencePolynomialV α) (slowReferencePolynomialU β)
      (contDiff_slowReferencePolynomialV α) (contDiff_slowReferencePolynomialU β)
      (cV := 1) zero_lt_one (fun z => by
        unfold slowReferencePolynomialV
        nlinarith [sq_nonneg z, mul_nonneg hα (sq_nonneg z)])
      (fun z => positive_slowReferencePolynomialU hβ0 hβ z)) (y, x)
      (vec2 (((0 : EuclideanSpace ℝ (Fin 2)), (1 : ℝ)) :
          TangentSpace WarpedCylinderModel (y, x))
        (((0 : EuclideanSpace ℝ (Fin 2)), (1 : ℝ)) :
          TangentSpace WarpedCylinderModel (y, x))) =
      - (2 * β) / slowReferencePolynomialU β x +
        (2 * β * x) * (2 * α * x) /
          (2 * slowReferencePolynomialV α x * slowReferencePolynomialU β x) +
        (2 * β * x)^2 / (2 * (slowReferencePolynomialU β x)^2) := by
  rw [metricRicciAt_doublyWarpedCylinderMetric_radial]
  rw [deriv_deriv_slowReferencePolynomialU,
    deriv_slowReferencePolynomialU, deriv_slowReferencePolynomialV]

/-- Exact spherical Ricci curvature (on a `g_S`-unit vector) of the polynomial form. -/
theorem metricRicciAt_slowReferencePolynomial_vertical
    (α β : ℝ) (hα : 0 ≤ α) (hβ0 : 0 ≤ β) (hβ : β < 1 / 2)
    (y : WarpedCylinderSphere) (x : ℝ)
    (b : Module.Basis (Fin 2) ℝ (TangentSpace (𝓡 2) y))
    (hb : ∀ i j, cylinderSphereMetric.inner y (b i) (b j) =
      if i = j then (1 : ℝ) else 0) (a : Fin 2) :
    metricRicciAt (doublyWarpedCylinderMetric
      (slowReferencePolynomialV α) (slowReferencePolynomialU β)
      (contDiff_slowReferencePolynomialV α) (contDiff_slowReferencePolynomialU β)
      (cV := 1) zero_lt_one (fun z => by
        unfold slowReferencePolynomialV
        nlinarith [sq_nonneg z, mul_nonneg hα (sq_nonneg z)])
      (fun z => positive_slowReferencePolynomialU hβ0 hβ z)) (y, x)
      (vec2 (((b a : EuclideanSpace ℝ (Fin 2)), (0 : ℝ)) :
          TangentSpace WarpedCylinderModel (y, x))
        (((b a : EuclideanSpace ℝ (Fin 2)), (0 : ℝ)) :
          TangentSpace WarpedCylinderModel (y, x))) =
      (1 - (2 * β) / slowReferencePolynomialV α x +
        (2 * β * x) * (2 * α * x) /
          (2 * (slowReferencePolynomialV α x)^2)) / 2 := by
  rw [metricRicciAt_doublyWarpedCylinderMetric_vertical (b := b) (hb := hb) (a := a)]
  rw [deriv_deriv_slowReferencePolynomialU, deriv_slowReferencePolynomialU,
    deriv_slowReferencePolynomialV]

/-! ### Ricci-flow error components

For a time-dependent family with radial coefficient `V_t(x)` and spherical coefficient
`U_t(x)`, the Ricci-flow error `∂_t g + 2 Ric(g)` has the diagonal components below.
These are the algebraic identities used in the proof of `lem:slow-reference`. -/

/-- Radial component `G_xx = ∂_t V + 2 Ric_xx` of the Ricci-flow error
`∂_t g + 2 Ric(g)` for `V dx² + U g_S` (manuscript lines 5194--5196 and 5210--5214). -/
noncomputable def doublyWarpedRicciFlowErrorRadial
    (V U Vt : ℝ → ℝ) (x : ℝ) : ℝ :=
  Vt x + 2 * (- deriv (deriv U) x / U x +
    deriv U x * deriv V x / (2 * V x * U x) +
    (deriv U x) ^ 2 / (2 * (U x) ^ 2))

/-- Spherical component `G|_TS² = ∂_t U + 2 Ric_ee` (relative to `g_S`) of the
Ricci-flow error for `V dx² + U g_S` (manuscript lines 5194--5196 and 5210--5216). -/
noncomputable def doublyWarpedRicciFlowErrorSpherical
    (V U Ut : ℝ → ℝ) (x : ℝ) : ℝ :=
  Ut x + 2 * ((1 - deriv (deriv U) x / V x +
    deriv U x * deriv V x / (2 * (V x)^2)) / 2)

/-! ## General component identities after the slow-reference `V_t` cancellation

The two theorems below are the general forms of the component identities in the proof of
`lem:slow-reference` (`paper/generic-type-i.tex` lines 5210--5216).  The first is the exact
radial cancellation `G_xx = 2(v_x/v) U_x/U` in the equivalent rational form
`V' U'/(V U)`; the second is the spherical component after substituting
`U_t = -c_a = -(1-2a)` and `U_{xx} = 2a`. -/

/-- If `V_t = 2U_{xx}/U - (U_x)^2/U^2`, then the radial Ricci-flow error is exactly
`V' U'/(V U) = 2(v_x/v)U_x/U` with `v = sqrt V`.  This is the cancellation displayed in
`paper/generic-type-i.tex` lines 5210--5214. -/
theorem doublyWarpedRicciFlowErrorRadial_eq_of_cancellation
    (V U Vt : ℝ → ℝ) (x : ℝ) (hV : V x ≠ 0) (hU : U x ≠ 0)
    (hVt : Vt x = 2 * deriv (deriv U) x / U x -
      (deriv U x) ^ 2 / (U x) ^ 2) :
    doublyWarpedRicciFlowErrorRadial V U Vt x =
      deriv V x * deriv U x / (V x * U x) := by
  unfold doublyWarpedRicciFlowErrorRadial
  rw [hVt]
  field_simp [hV, hU]
  ring

/-- If `U_t = -(1-2a)` and `U_{xx} = 2a`, then the spherical Ricci-flow error is
`2a(1 - 1/V) + U'V'/(2V^2)`, which is the component formula of
`paper/generic-type-i.tex` lines 5210--5216 in the variable `v = sqrt V`
(`U'V'/(2V^2) = v_x U_x/v^3`). -/
theorem doublyWarpedRicciFlowErrorSpherical_eq_of_cancellation
    (V U Ut : ℝ → ℝ) (a x : ℝ) (hV : V x ≠ 0)
    (hU2 : deriv (deriv U) x = 2 * a) (hUt : Ut x = -(1 - 2 * a)) :
    doublyWarpedRicciFlowErrorSpherical V U Ut x =
      2 * a * (1 - 1 / V x) + deriv U x * deriv V x / (2 * (V x)^2) := by
  unfold doublyWarpedRicciFlowErrorSpherical
  rw [hU2, hUt]
  field_simp [hV]
  ring

/-- Exact polynomial radial Ricci-flow error identity. -/
theorem doublyWarpedRicciFlowErrorRadial_slowReferencePolynomial
    (α β αt : ℝ) (x : ℝ) :
    doublyWarpedRicciFlowErrorRadial
      (slowReferencePolynomialV α) (slowReferencePolynomialU β)
      (fun z => αt * z ^ 2) x =
      αt * x ^ 2 + 2 * (- (2 * β) / slowReferencePolynomialU β x +
        (2 * β * x) * (2 * α * x) /
          (2 * slowReferencePolynomialV α x * slowReferencePolynomialU β x) +
        (2 * β * x)^2 / (2 * (slowReferencePolynomialU β x)^2)) := by
  unfold doublyWarpedRicciFlowErrorRadial
  rw [deriv_deriv_slowReferencePolynomialU,
    deriv_slowReferencePolynomialU, deriv_slowReferencePolynomialV]

/-- Exact polynomial spherical Ricci-flow error identity. -/
theorem doublyWarpedRicciFlowErrorSpherical_slowReferencePolynomial
    (α β βt : ℝ) (x : ℝ) :
    doublyWarpedRicciFlowErrorSpherical
      (slowReferencePolynomialV α) (slowReferencePolynomialU β)
      (fun z => βt * (z ^ 2 - 2)) x =
      βt * (x ^ 2 - 2) + (1 - (2 * β) / slowReferencePolynomialV α x +
        (2 * β * x) * (2 * α * x) /
          (2 * (slowReferencePolynomialV α x)^2)) := by
  unfold doublyWarpedRicciFlowErrorSpherical
  rw [deriv_deriv_slowReferencePolynomialU, deriv_slowReferencePolynomialU,
    deriv_slowReferencePolynomialV]
  ring

/-- At fixed polynomial coefficients, the radial Ricci-flow error is `2 Ric_xx`. -/
theorem doublyWarpedRicciFlowErrorRadial_slowReferencePolynomial_fixed
    (α β : ℝ) (hα : 0 ≤ α) (hβ0 : 0 ≤ β) (hβ : β < 1 / 2)
    (y : WarpedCylinderSphere) (x : ℝ) :
    doublyWarpedRicciFlowErrorRadial
      (slowReferencePolynomialV α) (slowReferencePolynomialU β) (fun _ => 0) x =
      2 * metricRicciAt (doublyWarpedCylinderMetric
        (slowReferencePolynomialV α) (slowReferencePolynomialU β)
        (contDiff_slowReferencePolynomialV α) (contDiff_slowReferencePolynomialU β)
        (cV := 1) zero_lt_one (fun z => by
          unfold slowReferencePolynomialV
          nlinarith [sq_nonneg z, mul_nonneg hα (sq_nonneg z)])
        (fun z => positive_slowReferencePolynomialU hβ0 hβ z)) (y, x)
        (vec2 (((0 : EuclideanSpace ℝ (Fin 2)), (1 : ℝ)) :
            TangentSpace WarpedCylinderModel (y, x))
          (((0 : EuclideanSpace ℝ (Fin 2)), (1 : ℝ)) :
            TangentSpace WarpedCylinderModel (y, x))) := by
  rw [metricRicciAt_slowReferencePolynomial_radial
    (hα := hα) (hβ0 := hβ0) (hβ := hβ) (y := y) (x := x)]
  unfold doublyWarpedRicciFlowErrorRadial
  rw [deriv_deriv_slowReferencePolynomialU,
    deriv_slowReferencePolynomialU, deriv_slowReferencePolynomialV]
  ring



/-- Exact radial Ricci-flow error on the axis `x = 0`. -/
theorem doublyWarpedRicciFlowErrorRadial_slowReferencePolynomial_axis
    (α β : ℝ) (hα : 0 ≤ α) (hβ0 : 0 ≤ β) (hβ : β < 1 / 2)
    (y : WarpedCylinderSphere) :
    doublyWarpedRicciFlowErrorRadial
      (slowReferencePolynomialV α) (slowReferencePolynomialU β) (fun _ => 0) 0 =
      - (4 * β) / (1 - 2 * β) := by
  rw [doublyWarpedRicciFlowErrorRadial_slowReferencePolynomial_fixed
    (hα := hα) (hβ0 := hβ0) (hβ := hβ) (y := y) (x := 0)]
  rw [metricRicciAt_slowReferencePolynomial_radial
    (hα := hα) (hβ0 := hβ0) (hβ := hβ) (y := y) (x := 0)]
  simp only [slowReferencePolynomialU, slowReferencePolynomialV]
  norm_num
  ring

/-- Quantitative `O(α,β)` bound on the axis: after subtracting the leading term
`-4β`, the radial Ricci-flow error is bounded by `16 (α² + β²)`. -/
theorem abs_doublyWarpedRicciFlowErrorRadial_slowReferencePolynomial_axis_sub_le
    (α β : ℝ) (hα : 0 ≤ α) (hβ0 : 0 ≤ β) (hβ : β ≤ 1 / 4)
    (y : WarpedCylinderSphere) :
    |doublyWarpedRicciFlowErrorRadial
        (slowReferencePolynomialV α) (slowReferencePolynomialU β) (fun _ => 0) 0 +
        4 * β| ≤ 16 * (α ^ 2 + β ^ 2) := by
  have hβhalf : β < (1 : ℝ) / 2 := by
    have hquarter : (1 : ℝ) / 4 < 1 / 2 := by norm_num
    linarith
  have haxis := doublyWarpedRicciFlowErrorRadial_slowReferencePolynomial_axis
    (hα := hα) (hβ0 := hβ0) (hβ := hβhalf) (y := y)
  rw [haxis]
  have hden : 0 < 1 - 2 * β := by linarith
  have hden' : 1 - β * 2 ≠ 0 := by linarith
  have hEq : - (4 * β) / (1 - 2 * β) + 4 * β =
      - (8 * β ^ 2) / (1 - 2 * β) := by
    field_simp [hden.ne', hden']
    ring
  rw [hEq, abs_div, abs_neg, abs_of_pos hden, abs_of_nonneg (by positivity : 0 ≤ 8 * β ^ 2)]
  have hbound : 8 * β ^ 2 / (1 - 2 * β) ≤ 16 * β ^ 2 := by
    rw [div_le_iff₀ hden]
    nlinarith [sq_nonneg β]
  have hsq : β ^ 2 ≤ α ^ 2 + β ^ 2 := by nlinarith [sq_nonneg α]
  nlinarith

/-- Uniform-in-`x` `O(α,β)` bound for the radial Ricci-flow error of the polynomial
slow-reference form at fixed coefficients: for all `x`,
`|G_xx| ≤ 24 β` when `0 ≤ α` and `0 ≤ β ≤ 1/4`. -/
theorem abs_doublyWarpedRicciFlowErrorRadial_slowReferencePolynomial_le
    (α β : ℝ) (hα : 0 ≤ α) (hβ0 : 0 ≤ β) (hβ : β ≤ 1 / 4)
    (y : WarpedCylinderSphere) (x : ℝ) :
    |doublyWarpedRicciFlowErrorRadial
      (slowReferencePolynomialV α) (slowReferencePolynomialU β) (fun _ => 0) x| ≤
      24 * β := by
  have hβhalf : β < (1 : ℝ) / 2 := by
    have hquarter : (1 : ℝ) / 4 < 1 / 2 := by norm_num
    linarith
  rw [doublyWarpedRicciFlowErrorRadial_slowReferencePolynomial_fixed
    (hα := hα) (hβ0 := hβ0) (hβ := hβhalf) (y := y) (x := x)]
  rw [metricRicciAt_slowReferencePolynomial_radial
    (hα := hα) (hβ0 := hβ0) (hβ := hβhalf) (y := y) (x := x)]
  have hU : (1 : ℝ) / 2 ≤ slowReferencePolynomialU β x := by
    unfold slowReferencePolynomialU
    nlinarith
  have hV : (1 : ℝ) ≤ slowReferencePolynomialV α x := by
    unfold slowReferencePolynomialV
    nlinarith [sq_nonneg x, mul_nonneg hα (sq_nonneg x)]
  have hUx : β * x ^ 2 ≤ slowReferencePolynomialU β x := by
    unfold slowReferencePolynomialU
    nlinarith
  have hVx : α * x ^ 2 ≤ slowReferencePolynomialV α x := by
    unfold slowReferencePolynomialV
    nlinarith
  have hUpos : 0 < slowReferencePolynomialU β x := by linarith
  have hVpos : 0 < slowReferencePolynomialV α x := by linarith
  have h1 : 4 * β / slowReferencePolynomialU β x ≤ 8 * β := by
    rw [div_le_iff₀ hUpos]
    nlinarith [hU]
  have h2a : 4 * α * β * x ^ 2 ≤ 4 * β * slowReferencePolynomialV α x := by
    nlinarith [mul_le_mul_of_nonneg_left hVx (by positivity : (0 : ℝ) ≤ 4 * β)]
  have h2b : 4 * β * slowReferencePolynomialV α x ≤
      8 * β * (slowReferencePolynomialV α x * slowReferencePolynomialU β x) := by
    have hm := mul_le_mul_of_nonneg_left hU
      (by positivity : (0 : ℝ) ≤ 4 * β * slowReferencePolynomialV α x)
    nlinarith [hm]
  have h2 : 4 * α * β * x ^ 2 /
      (slowReferencePolynomialV α x * slowReferencePolynomialU β x) ≤ 8 * β := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith [h2a, h2b]
  have h3a : 4 * β ^ 2 * x ^ 2 ≤ 4 * β * slowReferencePolynomialU β x := by
    nlinarith [mul_le_mul_of_nonneg_left hUx (by positivity : (0 : ℝ) ≤ 4 * β)]
  have h3b : 4 * β * slowReferencePolynomialU β x ≤
      8 * β * (slowReferencePolynomialU β x) ^ 2 := by
    have hm := mul_le_mul_of_nonneg_left hU
      (by positivity : (0 : ℝ) ≤ 4 * β * slowReferencePolynomialU β x)
    nlinarith [hm]
  have h3 : 4 * β ^ 2 * x ^ 2 / (slowReferencePolynomialU β x) ^ 2 ≤ 8 * β := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith [h3a, h3b]
  have h1neg : - (8 * β) ≤ - (4 * β) / slowReferencePolynomialU β x := by
    rw [show - (4 * β) / slowReferencePolynomialU β x =
      - (4 * β / slowReferencePolynomialU β x) by ring]
    linarith
  have h1nonpos : - (4 * β) / slowReferencePolynomialU β x ≤ 0 := by
    rw [show - (4 * β) / slowReferencePolynomialU β x =
      - (4 * β / slowReferencePolynomialU β x) by ring]
    have : 0 ≤ 4 * β / slowReferencePolynomialU β x := by positivity
    linarith
  have hpos : 0 ≤ 4 * α * β * x ^ 2 /
      (slowReferencePolynomialV α x * slowReferencePolynomialU β x) +
      4 * β ^ 2 * x ^ 2 / (slowReferencePolynomialU β x) ^ 2 :=
    add_nonneg (div_nonneg (by positivity) (by positivity))
      (div_nonneg (by positivity) (by positivity))
  have hEq : 2 * (- (2 * β) / slowReferencePolynomialU β x +
      (2 * β * x) * (2 * α * x) /
        (2 * slowReferencePolynomialV α x * slowReferencePolynomialU β x) +
      (2 * β * x) ^ 2 / (2 * (slowReferencePolynomialU β x) ^ 2)) =
      - (4 * β) / slowReferencePolynomialU β x +
        4 * α * β * x ^ 2 /
          (slowReferencePolynomialV α x * slowReferencePolynomialU β x) +
        4 * β ^ 2 * x ^ 2 / (slowReferencePolynomialU β x) ^ 2 := by
    ring
  rw [hEq]
  refine abs_le.mpr ⟨?_, ?_⟩
  · nlinarith [h1neg, hpos]
  · nlinarith [h1nonpos, h2, h3]


/-- Quantitative `O(s^{-2})` bound for the radial Ricci-flow error of the polynomial
slow-reference form at fixed positive coefficients: for `s ≥ 1`,
`|G_xx| ≤ 12/s²`. -/
theorem abs_doublyWarpedRicciFlowErrorRadial_slowReferencePolynomial_le_inv_sq
    (α β : ℝ) (hα : 0 < α) (hβ0 : 0 < β) (hβ : β ≤ 1 / 4)
    (y : WarpedCylinderSphere) {s : ℝ} (hs : 1 ≤ s) :
    |doublyWarpedRicciFlowErrorRadial
      (slowReferencePolynomialV α) (slowReferencePolynomialU β) (fun _ => 0) s| ≤
      12 / s ^ 2 := by
  have hβhalf : β < (1 : ℝ) / 2 := by
    have hquarter : (1 : ℝ) / 4 < 1 / 2 := by norm_num
    linarith
  rw [doublyWarpedRicciFlowErrorRadial_slowReferencePolynomial_fixed
    (hα := le_of_lt hα) (hβ0 := le_of_lt hβ0) (hβ := hβhalf) (y := y) (x := s)]
  rw [metricRicciAt_slowReferencePolynomial_radial
    (hα := le_of_lt hα) (hβ0 := le_of_lt hβ0) (hβ := hβhalf) (y := y) (x := s)]
  have hs0 : 0 < s := lt_of_lt_of_le zero_lt_one hs
  have hU : β * s ^ 2 ≤ slowReferencePolynomialU β s := by
    unfold slowReferencePolynomialU
    nlinarith
  have hV : α * s ^ 2 ≤ slowReferencePolynomialV α s := by
    unfold slowReferencePolynomialV
    nlinarith [sq_nonneg s]
  have hUpos : 0 < slowReferencePolynomialU β s := by
    unfold slowReferencePolynomialU
    nlinarith [sq_nonneg s]
  have hVpos : 0 < slowReferencePolynomialV α s := by
    unfold slowReferencePolynomialV
    positivity
  have h1 : 4 * β / slowReferencePolynomialU β s ≤ 4 / s ^ 2 := by
    rw [div_le_div_iff₀ hUpos (by positivity)]
    nlinarith [hU]
  have h2 : 4 * α * β * s ^ 2 /
      (slowReferencePolynomialV α s * slowReferencePolynomialU β s) ≤ 4 / s ^ 2 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hmul : (α * s ^ 2) * (β * s ^ 2) ≤
        slowReferencePolynomialV α s * slowReferencePolynomialU β s :=
      mul_le_mul hV hU (by positivity) hVpos.le
    nlinarith [hmul]
  have h3 : 4 * β ^ 2 * s ^ 2 / (slowReferencePolynomialU β s) ^ 2 ≤ 4 / s ^ 2 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hsq : (β * s ^ 2) ^ 2 ≤ (slowReferencePolynomialU β s) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hU 2
    nlinarith [hsq]
  have hEq : 2 * (- (2 * β) / slowReferencePolynomialU β s +
      (2 * β * s) * (2 * α * s) /
        (2 * slowReferencePolynomialV α s * slowReferencePolynomialU β s) +
      (2 * β * s) ^ 2 / (2 * (slowReferencePolynomialU β s) ^ 2)) =
      - (4 * β) / slowReferencePolynomialU β s +
        4 * α * β * s ^ 2 /
          (slowReferencePolynomialV α s * slowReferencePolynomialU β s) +
        4 * β ^ 2 * s ^ 2 / (slowReferencePolynomialU β s) ^ 2 := by
    ring
  rw [hEq]
  have h1neg : - (4 / s ^ 2) ≤ - (4 * β) / slowReferencePolynomialU β s := by
    rw [show - (4 * β) / slowReferencePolynomialU β s =
      - (4 * β / slowReferencePolynomialU β s) by ring]
    linarith
  have h1nonpos : - (4 * β) / slowReferencePolynomialU β s ≤ 0 := by
    rw [show - (4 * β) / slowReferencePolynomialU β s =
      - (4 * β / slowReferencePolynomialU β s) by ring]
    have : 0 ≤ 4 * β / slowReferencePolynomialU β s := by positivity
    linarith
  have hpos : 0 ≤ 4 * α * β * s ^ 2 /
      (slowReferencePolynomialV α s * slowReferencePolynomialU β s) +
      4 * β ^ 2 * s ^ 2 / (slowReferencePolynomialU β s) ^ 2 :=
    add_nonneg (div_nonneg (by positivity) (by positivity))
      (div_nonneg (by positivity) (by positivity))
  have h4 : 4 / s ^ 2 ≤ 12 / s ^ 2 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have h8 : 8 / s ^ 2 ≤ 12 / s ^ 2 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have hlow : - (4 / s ^ 2) ≤ - (4 * β) / slowReferencePolynomialU β s +
      4 * α * β * s ^ 2 /
        (slowReferencePolynomialV α s * slowReferencePolynomialU β s) +
      4 * β ^ 2 * s ^ 2 / (slowReferencePolynomialU β s) ^ 2 := by
    have h := add_le_add h1neg hpos
    simpa only [zero_add, add_zero, add_assoc, add_left_comm, add_comm] using h
  have hupper : - (4 * β) / slowReferencePolynomialU β s +
      4 * α * β * s ^ 2 /
        (slowReferencePolynomialV α s * slowReferencePolynomialU β s) +
      4 * β ^ 2 * s ^ 2 / (slowReferencePolynomialU β s) ^ 2 ≤ 8 / s ^ 2 := by
    have h := add_le_add (add_le_add h1nonpos h2) h3
    have hz : (0 : ℝ) + 4 / s ^ 2 + 4 / s ^ 2 = 8 / s ^ 2 := by ring
    simpa only [add_assoc, hz] using h
  refine abs_le.mpr ⟨?_, ?_⟩
  · have h4' : - (12 / s ^ 2) ≤ - (4 / s ^ 2) := by linarith
    linarith [hlow, h4']
  · linarith [hupper, h8]

end
end DifferentialGeometry.Geometry.Curvature
