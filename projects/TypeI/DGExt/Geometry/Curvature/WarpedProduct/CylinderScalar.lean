module

public import DifferentialGeometry.Geometry.Curvature.WarpedProduct.Vertical
public import DifferentialGeometry.Geometry.Curvature.WarpedProduct.Mixed
public import DifferentialGeometry.Geometry.Curvature.CurvatureOperator.ScalarPositivity
public import DifferentialGeometry.Geometry.Curvature.HighCurvatureModelWitnesses
public import DifferentialGeometry.Geometry.Metric.RoundCylinder
public import DifferentialGeometry.Geometry.Metric.Convergence.Naturality.PullbackCross
public import DifferentialGeometry.Topology.Manifold.ProductOrientation
public import DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.MetricComparison
public import DifferentialGeometry.Geometry.Connection.ChartBridge.Scalar.Hessian
public import DifferentialGeometry.Geometry.Connection.LeviCivita.Christoffel.Euclidean
public import DifferentialGeometry.Geometry.Operator.HessianComposition
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.Calculus.BumpFunction.Basic

/-!
# Scalar curvature of the warped cylinder `S² × ℝ`

This file formalizes the scalar curvature of the warped product metric
`dx² + f(x)² g_S` on `S² × ℝ`, where `g_S = 2 g_{S²(1)}` is the round metric of the
`√2`-sphere (constant scalar curvature `1`).  It is the model computation behind
`lem:slow-reference` (paper lines 5185--5250) and the axial scalar variation used in
`prop:test` (paper lines 16995--17036).

The main results are

* `metricScalarAt_warpedCylinderMetric`:
  `R(dx² + f² g_S) = 1/f² - 4 f''/f - 2 (f'/f)²`;
* `metricScalarAt_warpedCylinderMetricOfCoeff`:
  the same formula for `dx² + U g_S`, namely
  `1/U - 2 U''/U + (U')²/(2 U²)`;
* `metricScalarAt_cylinderAxialPath`: the pointwise scalar curvature along the
  axial path `U_t = 1 + (t/(1+t²)) u`.

The path `cylinderAxialPath` is a smooth reparametrization of the literal axial path
`1 + t u`, chosen so that the warp factor stays positive for every real `t`; its
derivative at `t = 0` is the same as that of the literal path.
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

/-- The unit round two-sphere `S²` used as the fiber. -/
abbrev WarpedCylinderSphere := Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1
/-- Model space `ℝ × S²`, with the axial coordinate first. -/
abbrev WarpedCylinderBaseModel := 𝓘(ℝ, ℝ).prod (𝓡 2)
/-- The base-first product `ℝ × S²`. -/
abbrev WarpedCylinderBase := ℝ × WarpedCylinderSphere

/-- The metric `g_S = 2 g_{S²(1)}` on the unit sphere; its scalar curvature is `1`. -/
noncomputable def cylinderSphereMetric : SmoothRiemannianMetric (𝓡 2) WarpedCylinderSphere :=
  scaleMetric 2 (by norm_num) (roundMetric (E := EuclideanSpace ℝ (Fin 3)) (n := 2))

theorem metricScalarAt_cylinderSphereMetric (p : WarpedCylinderSphere) :
    metricScalarAt cylinderSphereMetric p = 1 := by
  rw [cylinderSphereMetric, metricScalarAt_scaleMetric,
    metricScalarAt_roundMetric_eq (n := 2) (by norm_num)]
  norm_num

/-- The warped product `dx² + f(x)² g_S` on `ℝ × S²`. -/
noncomputable def warpedCylinderBaseMetric (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f)
    (hpos : ∀ x, 0 < f x) :
    SmoothRiemannianMetric WarpedCylinderBaseModel WarpedCylinderBase :=
  (euclideanMetric (E := ℝ)).warpedProduct cylinderSphereMetric f hf.contMDiff hpos

theorem warpedCylinderBase_inner_pair
    (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f) (hpos : ∀ x, 0 < f x)
    (x : ℝ) (p : WarpedCylinderSphere) (a b : ℝ)
    (u v : TangentSpace (𝓡 2) p) :
    (warpedCylinderBaseMetric f hf hpos).inner (x, p) ((a, u)) ((b, v)) =
      a * b + f x ^ 2 * cylinderSphereMetric.inner p u v := by
  change ((euclideanMetric (E := ℝ)).warpedProduct cylinderSphereMetric f hf.contMDiff hpos).inner
    (x, p) ((a, u)) ((b, v)) = _
  erw [SmoothRiemannianMetric.warpedProduct_inner]
  simp [euclideanMetric_inner]
  ring

private theorem euclidean_real_gradient (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f) (x : ℝ) :
    gradFun (euclideanMetric (E := ℝ)) f x = deriv f x := by
  have hh := gradFun_metricDual_mvfderiv (euclideanMetric (E := ℝ)) f x 1
  rw [mvfderiv_real_model_eq_fderiv,
    ((hf.differentiable (by simp)) x).hasDerivAt.hasFDerivAt.fderiv] at hh
  let b : ℝ := gradFun (euclideanMetric (E := ℝ)) f x
  erw [euclideanMetric_inner] at hh
  change inner ℝ b (1 : ℝ) = (1 : ℝ) * deriv f x at hh
  change b = deriv f x
  simpa only [RCLike.inner_apply, conj_trivial, mul_one, one_mul] using hh

private theorem euclidean_real_gradient_inner (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f) (x : ℝ) :
    (euclideanMetric (E := ℝ)).inner x
      (gradFun (euclideanMetric (E := ℝ)) f x)
      (gradFun (euclideanMetric (E := ℝ)) f x) = (deriv f x) ^ 2 := by
  rw [euclidean_real_gradient f hf x]
  erw [euclideanMetric_inner]
  change deriv f x * deriv f x = deriv f x ^ 2
  ring

private theorem euclidean_real_id_hessian (x : ℝ) :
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

private theorem euclidean_real_hessian (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f)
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
    rw [euclidean_real_id_hessian]
    rfl
  rw [hi, hi, hz] at hh
  simpa only [id_eq, mul_zero, add_zero] using hh

private theorem euclidean_real_hessian_one_grad (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f) (x : ℝ) :
    (euclideanMetric (E := ℝ)).inner x (1 : ℝ)
      ((leviCivitaConnection (euclideanMetric (E := ℝ)))
        (gradFun (euclideanMetric (E := ℝ)) f) x 1) =
      deriv (deriv f) x := by
  erw [euclideanMetric.symm,
    ← hessFun_eq_cov_grad (euclideanMetric (E := ℝ)) hf.contMDiff x 1 1]
  have h := euclidean_real_hessian f hf x 1 1
  rw [mul_one, mul_one] at h
  exact h

theorem metricRm04StandardAt_smul_four
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] [T2Space M]
    (g : SmoothRiemannianMetric I M) (z : M)
    (c : ℝ) (u v w t : TangentSpace I z) :
    metricRm04StandardAt g z (c • u) (c • v) (c • w) (c • t) =
      c ^ 4 * metricRm04StandardAt g z u v w t := by
  simp only [metricRm04StandardAt, tensor04StandardAt]
  have h := ContinuousMultilinearMap.map_smul_univ (metricRm04At g z)
    (fun _ : Fin 4 => c) (vec4 u v w t)
  have hvec : vec4 (c • u) (c • v) (c • w) (c • t) =
      fun i : Fin 4 => if i = 0 then c • u else if i = 1 then c • v else
        if i = 2 then c • w else c • t := rfl
  have hfun : (fun i : Fin 4 => c • vec4 u v w t i) =
      fun i : Fin 4 => if i = 0 then c • u else if i = 1 then c • v else
        if i = 2 then c • w else c • t := by
    funext i
    fin_cases i <;> rfl
  have hprod : (∏ _ : Fin 4, c) = c ^ 4 := by
    simp [Finset.prod_const, Finset.card_univ]
  rw [hprod, smul_eq_mul] at h
  rw [hvec, ← hfun]
  exact h

theorem metricRm04StandardAt_self_eq_zero
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] [T2Space M]
    (g : SmoothRiemannianMetric I M) (z : M) (v : TangentSpace I z) :
    metricRm04StandardAt g z v v v v = 0 := by
  have hR : IsAlgCurvForm (metricRm04StandardAt g z) := by
    exact mem_algebraicCurvatureTensorSubmodule.mp
      (metricRm04At_mem_algebraicCurvatureTensorSubmodule g z)
  have h := hR.anti_first v v v v
  linarith

theorem metricRm04StandardAt_pair_swap
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] [T2Space M]
    (g : SmoothRiemannianMetric I M) (z : M) (a b c d : TangentSpace I z) :
    metricRm04StandardAt g z a b c d = metricRm04StandardAt g z c d a b := by
  have hR : IsAlgCurvForm (metricRm04StandardAt g z) := by
    exact mem_algebraicCurvatureTensorSubmodule.mp
      (metricRm04At_mem_algebraicCurvatureTensorSubmodule g z)
  exact hR.pair_swap a b c d

private theorem warpedCylinderBase_vertical_term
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
  have hgrad := euclidean_real_gradient_inner f hf x
  rw [hss, haa, hai, hgrad]
  rw [hs]
  field_simp [ne_of_gt (hpos x)]
  split_ifs <;> ring

private theorem warpedCylinderBase_mixed_term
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
  have hhess := euclidean_real_hessian_one_grad f hf x
  rw [hsi, hhess]
  rw [hs]
  field_simp [ne_of_gt (hpos x)]

private theorem warpedCylinderBase_scalar_sum
    (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f) (hpos : ∀ x, 0 < f x)
    (x : ℝ) (p : WarpedCylinderSphere)
    (b2 : Module.Basis (Fin 2) ℝ (TangentSpace (𝓡 2) p))
    (hb2 : ∀ i j, cylinderSphereMetric.inner p (b2 i) (b2 j) =
      if i = j then (1 : ℝ) else 0)
    (s : ℝ) (hs : s = (f x)⁻¹)
    (full : Module.Basis (Fin 1 ⊕ Fin 2) ℝ
      (TangentSpace WarpedCylinderBaseModel (x, p)))
    (h0 : full (Sum.inl 0) =
      (show TangentSpace WarpedCylinderBaseModel (x, p) from
        ((1 : ℝ), (0 : TangentSpace (𝓡 2) p))))
    (h1 : full (Sum.inr 0) =
      (show TangentSpace WarpedCylinderBaseModel (x, p) from
        ((0 : ℝ), s • b2 0)))
    (h2 : full (Sum.inr 1) =
      (show TangentSpace WarpedCylinderBaseModel (x, p) from
        ((0 : ℝ), s • b2 1)))
    (hON : ∀ i j : Fin 1 ⊕ Fin 2,
      (warpedCylinderBaseMetric f hf hpos).inner (x, p) (full i) (full j) =
        if i = j then (1 : ℝ) else 0) :
    metricScalarAt (warpedCylinderBaseMetric f hf hpos) (x, p) =
      1 / (f x)^2 - 4 * deriv (deriv f) x / f x -
        2 * (deriv f x / f x)^2 := by
  let G := warpedCylinderBaseMetric f hf hpos
  have hON' : ∀ i j : Fin 1 ⊕ Fin 2,
      G.inner (x, p) (full i) (full j) = if i = j then (1 : ℝ) else 0 := by
    simpa only [G] using hON
  change metricScalarAt G (x, p) = _
  rw [metricScalarAt_eq_sum_metricRm04_orthonormal G (x, p) full hON']
  change (∑ i : Fin 1 ⊕ Fin 2, ∑ a : Fin 1 ⊕ Fin 2,
    metricRm04StandardAt G (x, p) (full a) (full i) (full i) (full a)) = _
  let e0 : TangentSpace WarpedCylinderBaseModel (x, p) := (1, 0)
  let v : Fin 2 → TangentSpace WarpedCylinderBaseModel (x, p) := fun i => (0, s • b2 i)
  have hsplit : (∑ i : Fin 1 ⊕ Fin 2, ∑ a : Fin 1 ⊕ Fin 2,
      metricRm04StandardAt G (x, p) (full a) (full i) (full i) (full a)) =
      metricRm04StandardAt G (x, p) e0 e0 e0 e0 +
        (∑ i : Fin 2, metricRm04StandardAt G (x, p) (v i) e0 e0 (v i)) +
        (∑ i : Fin 2, metricRm04StandardAt G (x, p) e0 (v i) (v i) e0) +
        (∑ i : Fin 2, ∑ a : Fin 2,
          metricRm04StandardAt G (x, p) (v a) (v i) (v i) (v a)) := by
    simp only [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_two,
      h0, h1, h2, e0, v]
    ring
  have hzero0 : metricRm04StandardAt G (x, p) e0 e0 e0 e0 = 0 :=
    metricRm04StandardAt_self_eq_zero G (x, p) e0
  have hmixed (i : Fin 2) :
      metricRm04StandardAt G (x, p) e0 (v i) (v i) e0 =
        -(deriv (deriv f) x) / f x := by
    have h := warpedCylinderBase_mixed_term f hf hpos x p b2 hb2 s hs i
    dsimp only [G, e0, v]
    exact h
  have hmixed_rev (i : Fin 2) :
      metricRm04StandardAt G (x, p) (v i) e0 e0 (v i) =
        -(deriv (deriv f) x) / f x := by
    rw [metricRm04StandardAt_pair_swap G (x, p) (v i) e0 e0 (v i)]
    exact hmixed i
  have hMsum1 : (∑ i : Fin 2,
      metricRm04StandardAt G (x, p) (v i) e0 e0 (v i)) =
      -2 * deriv (deriv f) x / f x := by
    simp only [Fin.sum_univ_two]
    rw [hmixed_rev 0, hmixed_rev 1]
    ring
  have hMsum2 : (∑ i : Fin 2,
      metricRm04StandardAt G (x, p) e0 (v i) (v i) e0) =
      -2 * deriv (deriv f) x / f x := by
    simp only [Fin.sum_univ_two]
    rw [hmixed 0, hmixed 1]
    ring
  have hVterm (a i : Fin 2) :
      metricRm04StandardAt G (x, p) (v a) (v i) (v i) (v a) =
      (1 / (f x)^2) * (metricRm04StandardAt cylinderSphereMetric p (b2 a) (b2 i)
        (b2 i) (b2 a) - (deriv f x)^2 + if a = i then (deriv f x)^2 else 0) := by
    have h := warpedCylinderBase_vertical_term f hf hpos x p b2 hb2 s hs a i
    dsimp only [G, v]
    exact h
  have hsphere : metricScalarAt cylinderSphereMetric p =
      ∑ i : Fin 2, ∑ a : Fin 2,
        metricRm04StandardAt cylinderSphereMetric p (b2 a) (b2 i) (b2 i) (b2 a) :=
    metricScalarAt_eq_sum_metricRm04_orthonormal cylinderSphereMetric p b2 hb2
  have hVdiag (i : Fin 2) :
      metricRm04StandardAt cylinderSphereMetric p (b2 i) (b2 i) (b2 i) (b2 i) = 0 :=
    metricRm04StandardAt_self_eq_zero cylinderSphereMetric p (b2 i)
  have hVsum : (∑ i : Fin 2, ∑ a : Fin 2,
      metricRm04StandardAt G (x, p) (v a) (v i) (v i) (v a)) =
      (1 / (f x)^2) * (metricScalarAt cylinderSphereMetric p - 2 * (deriv f x)^2) := by
    simp only [Fin.sum_univ_two, hVterm, hVdiag]
    rw [hsphere]
    have h10 : (1 : Fin 2) ≠ 0 := by decide
    have h01 : (0 : Fin 2) ≠ 1 := by decide
    simp only [Fin.sum_univ_two, hVdiag, ite_true, ite_eq_right h10, ite_eq_right h01]
    ring
  rw [hsplit, hzero0, hMsum1, hMsum2, hVsum, metricScalarAt_cylinderSphereMetric]
  field_simp [ne_of_gt (hpos x)]
  ring



theorem metricScalarAt_warpedCylinderBaseMetric
    (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f) (hpos : ∀ x, 0 < f x)
    (x : ℝ) (p : WarpedCylinderSphere) :
    metricScalarAt (warpedCylinderBaseMetric f hf hpos) (x, p) =
      1 / (f x)^2 - 4 * deriv (deriv f) x / f x - 2 * (deriv f x / f x)^2 := by
  classical
  let G := warpedCylinderBaseMetric f hf hpos
  let s : ℝ := (f x)⁻¹
  obtain ⟨b, hb⟩ := Tensor0SBundle.exists_orthonormal_basis (I := 𝓡 2) cylinderSphereMetric p
  have hdim : Module.finrank ℝ (TangentSpace (𝓡 2) p) = 2 := by
    change Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2
    exact finrank_euclideanSpace_fin
  let e : Fin (Module.finrank ℝ (TangentSpace (𝓡 2) p)) ≃ Fin 2 := finCongr hdim
  let b2 : Module.Basis (Fin 2) ℝ (TangentSpace (𝓡 2) p) := b.reindex e
  have hb2 : ∀ i j, cylinderSphereMetric.inner p (b2 i) (b2 j) = if i = j then (1 : ℝ) else 0 := by
    intro i j
    simp only [b2, Module.Basis.reindex_apply]
    simpa only [e.symm.injective.eq_iff] using hb (e.symm i) (e.symm j)
  have hs : s = (f x)⁻¹ := rfl
  let bS : Module.Basis (Fin 2) ℝ (TangentSpace (𝓡 2) p) :=
    b2.map (ContinuousLinearEquiv.smulLeft (R₁ := ℝ) (M₁ := TangentSpace (𝓡 2) p)
      (Units.mk0 s (inv_ne_zero (ne_of_gt (hpos x))))).toLinearEquiv
  let full : Module.Basis (Fin 1 ⊕ Fin 2) ℝ
      (TangentSpace WarpedCylinderBaseModel (x, p)) :=
    (Module.Basis.singleton (Fin 1) ℝ).prod bS
  have h0 : full (Sum.inl 0) =
      (show TangentSpace WarpedCylinderBaseModel (x, p) from
        ((1 : ℝ), (0 : TangentSpace (𝓡 2) p))) := by
    change ((Module.Basis.singleton (Fin 1) ℝ).prod bS) (Sum.inl 0) = _
    apply Prod.ext
    · rw [Module.Basis.prod_apply_inl_fst]
      simp
    · rw [Module.Basis.prod_apply_inl_snd]
  have h1 : full (Sum.inr 0) =
      (show TangentSpace WarpedCylinderBaseModel (x, p) from
        ((0 : ℝ), s • b2 0)) := by
    change ((Module.Basis.singleton (Fin 1) ℝ).prod bS) (Sum.inr 0) = _
    apply Prod.ext
    · rw [Module.Basis.prod_apply_inr_fst]
    · rw [Module.Basis.prod_apply_inr_snd]
      simp [bS, Module.Basis.map_apply]
  have h2 : full (Sum.inr 1) =
      (show TangentSpace WarpedCylinderBaseModel (x, p) from
        ((0 : ℝ), s • b2 1)) := by
    change ((Module.Basis.singleton (Fin 1) ℝ).prod bS) (Sum.inr 1) = _
    apply Prod.ext
    · rw [Module.Basis.prod_apply_inr_fst]
    · rw [Module.Basis.prod_apply_inr_snd]
      simp [bS, Module.Basis.map_apply]
  have hfst0 : (full (Sum.inl 0)).1 = (1 : ℝ) := by
    change (((Module.Basis.singleton (Fin 1) ℝ).prod bS) (Sum.inl 0)).1 = 1
    rw [Module.Basis.prod_apply_inl_fst]
    simp
  have hsnd0 : (full (Sum.inl 0)).2 = (0 : TangentSpace (𝓡 2) p) := by
    change (((Module.Basis.singleton (Fin 1) ℝ).prod bS) (Sum.inl 0)).2 = 0
    rw [Module.Basis.prod_apply_inl_snd]
  have hfst1 : (full (Sum.inr 0)).1 = (0 : ℝ) := by
    change (((Module.Basis.singleton (Fin 1) ℝ).prod bS) (Sum.inr 0)).1 = 0
    rw [Module.Basis.prod_apply_inr_fst]
  have hsnd1 : (full (Sum.inr 0)).2 = s • b2 0 := by
    change (((Module.Basis.singleton (Fin 1) ℝ).prod bS) (Sum.inr 0)).2 = s • b2 0
    rw [Module.Basis.prod_apply_inr_snd]
    simp [bS, Module.Basis.map_apply]
  have hfst2 : (full (Sum.inr 1)).1 = (0 : ℝ) := by
    change (((Module.Basis.singleton (Fin 1) ℝ).prod bS) (Sum.inr 1)).1 = 0
    rw [Module.Basis.prod_apply_inr_fst]
  have hsnd2 : (full (Sum.inr 1)).2 = s • b2 1 := by
    change (((Module.Basis.singleton (Fin 1) ℝ).prod bS) (Sum.inr 1)).2 = s • b2 1
    rw [Module.Basis.prod_apply_inr_snd]
    simp [bS, Module.Basis.map_apply]
  have hfs : f x * s = 1 := by
    rw [hs]
    field_simp [ne_of_gt (hpos x)]
  have hnorm : ‖(1 : ℝ)‖ = 1 := by simp
  have hinner_one : ⟪(1 : ℝ), (1 : ℝ)⟫ = 1 := by simp
  have h00 : cylinderSphereMetric.inner p (b2 0) (b2 0) = 1 := by
    simpa using hb2 0 0
  have h11 : cylinderSphereMetric.inner p (b2 1) (b2 1) = 1 := by
    simpa using hb2 1 1
  have h01 : cylinderSphereMetric.inner p (b2 0) (b2 1) = 0 := by
    simpa using hb2 0 1
  have h10 : cylinderSphereMetric.inner p (b2 1) (b2 0) = 0 := by
    simpa using hb2 1 0
  have hsq : f x ^ 2 * s ^ 2 = 1 := by nlinarith [hfs]
  have hON : ∀ i j : Fin 1 ⊕ Fin 2,
      G.inner (x, p) (full i) (full j) = if i = j then (1 : ℝ) else 0 := by
    intro i j
    rcases i with i | i <;> rcases j with j | j <;>
      fin_cases i <;> fin_cases j
    all_goals
      dsimp only
      first
      | rw [ite_eq_left rfl]
      | rw [ite_eq_right (by decide)]
      simp only [Fin.zero_eta, Fin.mk_one]
      try rw [h0]
      try rw [h1]
      try rw [h2]
      try rw [h0]
      try rw [h1]
      try rw [h2]
      dsimp only [G]
      rw [warpedCylinderBase_inner_pair]
      try simp only [map_smul, smul_eq_mul]
      try exact hsq
      try field_simp [ne_of_gt (hpos x)]
      try rw [hinner_one]
      try rw [h00]
      try rw [h11]
      try rw [h01]
      try rw [h10]
      try simp only [h00, h11, h01, h10]
      try simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        Fin.isValue, smul_apply, smul_eq_mul, zero_add]
      try norm_num
      try tauto
      try rw [norm_zero]
      try rw [h00]
      try rw [h01]
      try rw [h10]
      try rw [h11]
      try ring_nf
      try exact hsq
  exact warpedCylinderBase_scalar_sum f hf hpos x p b2 hb2 s hs full h0 h1 h2 hON


/-- Model space `S² × ℝ`, the model of `CylModel` in the manuscript library. -/
abbrev WarpedCylinderModel := (𝓡 2).prod 𝓘(ℝ, ℝ)
/-- The cylinder `S² × ℝ`, the model of `Cyl` in the manuscript library. -/
abbrev WarpedCylinder := WarpedCylinderSphere × ℝ

/-- The warped product `dx² + f(x)² g_S` on `S² × ℝ`. -/
noncomputable def warpedCylinderMetric (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f)
    (hpos : ∀ x, 0 < f x) :
    SmoothRiemannianMetric WarpedCylinderModel WarpedCylinder :=
  Diffeomorph.pullbackMetricCross (warpedCylinderBaseMetric f hf hpos)
    (Diffeomorph.prodComm (𝓡 2) 𝓘(ℝ, ℝ) WarpedCylinderSphere ℝ ∞)

theorem metricScalarAt_warpedCylinderMetric
    (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f) (hpos : ∀ x, 0 < f x)
    (p : WarpedCylinder) :
    metricScalarAt (warpedCylinderMetric f hf hpos) p =
      1 / (f p.2)^2 - 4 * deriv (deriv f) p.2 / f p.2 -
        2 * (deriv f p.2 / f p.2)^2 := by
  obtain ⟨y, x⟩ := p
  rw [warpedCylinderMetric,
    DifferentialGeometry.CheegerGromovCompactness.metricScalar_cross
      (warpedCylinderBaseMetric f hf hpos)
      (Diffeomorph.prodComm (𝓡 2) 𝓘(ℝ, ℝ) WarpedCylinderSphere ℝ ∞)]
  simpa using metricScalarAt_warpedCylinderBaseMetric f hf hpos x y

theorem metricScalarAt_warpedCylinderMetric_one (p : WarpedCylinder) :
    metricScalarAt (warpedCylinderMetric (fun _ : ℝ => 1) contDiff_const
      (fun _ => zero_lt_one)) p = 1 := by
  rw [metricScalarAt_warpedCylinderMetric]
  norm_num

end
end DifferentialGeometry.Geometry.Curvature

namespace DifferentialGeometry.Geometry.Curvature

noncomputable section
set_option backward.isDefEq.respectTransparency false

private theorem deriv_sqrt_comp (U : ℝ → ℝ) (hU : ContDiff ℝ ∞ U)
    (hpos : ∀ x, 0 < U x) (x : ℝ) :
    deriv (fun y => Real.sqrt (U y)) x =
      deriv U x / (2 * Real.sqrt (U x)) := by
  exact deriv_sqrt ((hU.differentiable (by simp)) x) (ne_of_gt (hpos x))

private theorem deriv_deriv_sqrt_comp (U : ℝ → ℝ) (hU : ContDiff ℝ ∞ U)
    (hpos : ∀ x, 0 < U x) (x : ℝ) :
    deriv (deriv (fun y => Real.sqrt (U y))) x =
      deriv (deriv U) x / (2 * Real.sqrt (U x)) -
        (deriv U x) ^ 2 / (4 * (Real.sqrt (U x)) ^ 3) := by
  have hd : deriv (fun y => Real.sqrt (U y)) =
      fun y => deriv U y / (2 * Real.sqrt (U y)) := by
    funext y
    exact deriv_sqrt_comp U hU hpos y
  rw [hd]
  have hnum : DifferentiableAt ℝ (fun y => deriv U y) x :=
    (contDiff_infty_iff_deriv.mp hU).2.differentiable (by simp) x
  have hsqrt : ContDiff ℝ ∞ (fun y => Real.sqrt (U y)) :=
    hU.sqrt (fun y => ne_of_gt (hpos y))
  have hden : DifferentiableAt ℝ (fun y => 2 * Real.sqrt (U y)) x :=
    (contDiff_const.mul hsqrt).differentiable (by simp) x
  have hden_ne : (2 * Real.sqrt (U x)) ≠ 0 := by
    have : 0 < Real.sqrt (U x) := Real.sqrt_pos.mpr (hpos x)
    positivity
  rw [deriv_fun_div hnum hden hden_ne]
  have hd2 : deriv (fun y => 2 * Real.sqrt (U y)) x =
      2 * (deriv U x / (2 * Real.sqrt (U x))) := by
    rw [deriv_const_mul (2 : ℝ) (hsqrt.differentiable (by simp) x)]
    exact congrArg (fun z => 2 * z) (deriv_sqrt_comp U hU hpos x)
  rw [hd2]
  have hsq : (Real.sqrt (U x)) ^ 2 = U x := Real.sq_sqrt (le_of_lt (hpos x))
  field_simp [ne_of_gt (hpos x)]
  ring

end
end DifferentialGeometry.Geometry.Curvature

namespace DifferentialGeometry.Geometry.Curvature

noncomputable section
set_option backward.isDefEq.respectTransparency false

/-- The warped metric `dx² + U(x) g_S`, with warp `√U`. -/
noncomputable def warpedCylinderMetricOfCoeff (U : ℝ → ℝ) (hU : ContDiff ℝ ∞ U)
    (hpos : ∀ x, 0 < U x) :
    SmoothRiemannianMetric WarpedCylinderModel WarpedCylinder :=
  warpedCylinderMetric (fun x => Real.sqrt (U x))
    (hU.sqrt (fun x => ne_of_gt (hpos x)))
    (fun x => Real.sqrt_pos.mpr (hpos x))

theorem metricScalarAt_warpedCylinderMetricOfCoeff
    (U : ℝ → ℝ) (hU : ContDiff ℝ ∞ U) (hpos : ∀ x, 0 < U x)
    (p : WarpedCylinder) :
    metricScalarAt (warpedCylinderMetricOfCoeff U hU hpos) p =
      1 / U p.2 - 2 * deriv (deriv U) p.2 / U p.2 +
        (deriv U p.2) ^ 2 / (2 * (U p.2) ^ 2) := by
  obtain ⟨y, x⟩ := p
  rw [warpedCylinderMetricOfCoeff, metricScalarAt_warpedCylinderMetric]
  dsimp only
  rw [deriv_sqrt_comp U hU hpos x, deriv_deriv_sqrt_comp U hU hpos x]
  have hsq : (Real.sqrt (U x)) ^ 2 = U x := Real.sq_sqrt (le_of_lt (hpos x))
  have hsqrt_ne : Real.sqrt (U x) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (hpos x))
  rw [hsq]
  field_simp [hsqrt_ne, ne_of_gt (hpos x)]
  have hsq4 : (Real.sqrt (U x)) ^ 4 = (U x) ^ 2 := by
    nlinarith [hsq]
  rw [hsq4, hsq]
  ring

end
end DifferentialGeometry.Geometry.Curvature

namespace DifferentialGeometry.Geometry.Curvature

noncomputable section
set_option backward.isDefEq.respectTransparency false

/-- Smooth bounded reparametrization `t / (1 + t²)`, with derivative `1` at `0`. -/
noncomputable def cylinderAxialScale (t : ℝ) : ℝ := t / (1 + t ^ 2)

theorem cylinderAxialScale_abs_le_half (t : ℝ) : |cylinderAxialScale t| ≤ 1 / 2 := by
  rw [cylinderAxialScale, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 1 + t ^ 2)]
  rw [div_le_iff₀ (by positivity : (0 : ℝ) < 1 + t ^ 2)]
  have h : 0 ≤ (|t| - 1) ^ 2 := sq_nonneg _
  have habs : |t| ^ 2 = t ^ 2 := sq_abs t
  nlinarith [abs_nonneg t]

theorem hasDerivAt_cylinderAxialScale : HasDerivAt cylinderAxialScale 1 0 := by
  have hsq : HasDerivAt (fun t : ℝ => t ^ 2) (2 * (0 : ℝ) ^ 1 * 1) 0 :=
    (hasDerivAt_id (0 : ℝ)).pow 2
  have hden : HasDerivAt (fun t : ℝ => 1 + t ^ 2) (0 + 2 * (0 : ℝ) ^ 1 * 1) 0 :=
    (hasDerivAt_const (0 : ℝ) (1 : ℝ)).add hsq
  have hden0 : HasDerivAt (fun t : ℝ => 1 + t ^ 2) 0 0 := by
    simpa using hden
  have h := (hasDerivAt_id (0 : ℝ)).div hden0 (by norm_num : (1 + (0 : ℝ) ^ 2) ≠ 0)
  convert h using 1
  · rfl
  · norm_num

/-- The axial path `dx² + (1 + cylinderAxialScale t * u(x)) g_S`. -/
noncomputable def cylinderAxialPath (u : ℝ → ℝ) (hu : ContDiff ℝ ∞ u)
    (hu_bdd : ∀ x, |u x| ≤ 1) (t : ℝ) :
    SmoothRiemannianMetric WarpedCylinderModel WarpedCylinder :=
  warpedCylinderMetricOfCoeff (fun x => 1 + cylinderAxialScale t * u x)
    (contDiff_const.add (contDiff_const.mul hu))
    (fun x => by
      have hc : |cylinderAxialScale t| ≤ 1 / 2 := cylinderAxialScale_abs_le_half t
      have hu' : |u x| ≤ 1 := hu_bdd x
      have hcu : |cylinderAxialScale t * u x| ≤ 1 / 2 := by
        rw [abs_mul]
        nlinarith [abs_nonneg (cylinderAxialScale t), abs_nonneg (u x)]
      nlinarith [neg_abs_le (cylinderAxialScale t * u x)])

end
end DifferentialGeometry.Geometry.Curvature

namespace DifferentialGeometry.Geometry.Curvature

noncomputable section
set_option backward.isDefEq.respectTransparency false

private theorem deriv_axialU (u : ℝ → ℝ) (hu : ContDiff ℝ ∞ u) (c x : ℝ) :
    deriv (fun y => 1 + c * u y) x = c * deriv u x := by
  rw [deriv_const_add, deriv_const_mul]
  exact (hu.differentiable (by simp) x)

private theorem deriv_deriv_axialU (u : ℝ → ℝ) (hu : ContDiff ℝ ∞ u) (c x : ℝ) :
    deriv (deriv (fun y => 1 + c * u y)) x = c * deriv (deriv u) x := by
  have hd : deriv (fun y => 1 + c * u y) = fun y => c * deriv u y := by
    funext y
    exact deriv_axialU u hu c y
  rw [hd, deriv_const_mul]
  exact ((contDiff_infty_iff_deriv.mp hu).2.differentiable (by simp) x)

theorem metricScalarAt_cylinderAxialPath
    (u : ℝ → ℝ) (hu : ContDiff ℝ ∞ u) (hu_bdd : ∀ x, |u x| ≤ 1)
    (y : WarpedCylinderSphere) (x t : ℝ) :
    metricScalarAt (cylinderAxialPath u hu hu_bdd t) (y, x) =
      1 / (1 + cylinderAxialScale t * u x) -
        2 * (cylinderAxialScale t * deriv (deriv u) x) /
          (1 + cylinderAxialScale t * u x) +
        (cylinderAxialScale t * deriv u x) ^ 2 /
          (2 * (1 + cylinderAxialScale t * u x) ^ 2) := by
  rw [cylinderAxialPath, metricScalarAt_warpedCylinderMetricOfCoeff]
  dsimp only
  rw [deriv_axialU u hu (cylinderAxialScale t) x,
    deriv_deriv_axialU u hu (cylinderAxialScale t) x]

end
end DifferentialGeometry.Geometry.Curvature

namespace DifferentialGeometry.Geometry.Curvature

noncomputable section
set_option backward.isDefEq.respectTransparency false


/-- The derivative at `0` of the real scalar expression along `1 + c(t) u`. -/
theorem hasDerivAt_axialExpression
    (c : ℝ → ℝ) (u du ddu : ℝ) (hc : HasDerivAt c 1 0) (hc0 : c 0 = 0) :
    HasDerivAt (fun t : ℝ =>
      1 / (1 + c t * u) - 2 * (c t * ddu) / (1 + c t * u) +
        (c t * du) ^ 2 / (2 * (1 + c t * u) ^ 2))
      (-u - 2 * ddu) 0 := by
  have hU : HasDerivAt (fun t : ℝ => 1 + c t * u) u 0 := by
    have h := (hasDerivAt_const (0 : ℝ) (1 : ℝ)).add (hc.mul_const u)
    convert h using 1
    ring
  have hU' : HasDerivAt (fun t : ℝ => c t * du) du 0 := by
    convert hc.mul_const du using 1
    ring
  have hU'' : HasDerivAt (fun t : ℝ => c t * ddu) ddu 0 := by
    convert hc.mul_const ddu using 1
    ring
  have hU0 : (1 + c 0 * u) ≠ 0 := by rw [hc0]; norm_num
  have h1 : HasDerivAt (fun t : ℝ => 1 / (1 + c t * u)) (-u) 0 := by
    have h := hU.inv hU0
    have hfun : (fun t : ℝ => 1 / (1 + c t * u)) =
        (fun t : ℝ => (1 + c t * u)⁻¹) := by
      funext t
      rw [one_div]
    rw [hfun]
    convert h using 1
    rw [hc0]
    norm_num
  have h2 : HasDerivAt (fun t : ℝ => -2 * (c t * ddu) / (1 + c t * u)) (-2 * ddu) 0 := by
    have hnum : HasDerivAt (fun t : ℝ => -2 * (c t * ddu)) (-2 * ddu) 0 := by
      convert hU''.const_mul (-2) using 1
    have h := hnum.div hU hU0
    convert h using 1
    rw [hc0]
    norm_num
  have h3 : HasDerivAt (fun t : ℝ => (c t * du) ^ 2 / (2 * (1 + c t * u) ^ 2)) 0 0 := by
    have hnum : HasDerivAt (fun t : ℝ => (c t * du) ^ 2) 0 0 := by
      have h := hU'.pow 2
      convert h using 1
      rw [hc0]
      norm_num
    have hden : HasDerivAt (fun t : ℝ => 2 * (1 + c t * u) ^ 2) (4 * u) 0 := by
      have h := hU.pow 2
      convert h.const_mul 2 using 1
      rw [hc0]
      norm_num
      ring
    have hden0 : (2 * (1 + c 0 * u) ^ 2) ≠ 0 := by rw [hc0]; norm_num
    have h := hnum.div hden hden0
    convert h using 1
    rw [hc0]
    norm_num
  have h := (h1.add h2).add h3
  convert h using 1
  · funext t
    simp only [Pi.add_apply]
    simp [mul_comm, mul_assoc]
    ring
  · ring

theorem hasDerivAt_metricScalarAt_cylinderAxialPath
    (u : ℝ → ℝ) (hu : ContDiff ℝ ∞ u) (hu_bdd : ∀ x, |u x| ≤ 1)
    (y : WarpedCylinderSphere) (x : ℝ) :
    HasDerivAt (fun t => metricScalarAt (cylinderAxialPath u hu hu_bdd t) (y, x))
      (-u x - 2 * deriv (deriv u) x) 0 := by
  have hc0 : cylinderAxialScale 0 = 0 := by norm_num [cylinderAxialScale]
  have hfun : (fun t => metricScalarAt (cylinderAxialPath u hu hu_bdd t) (y, x)) =
      fun t : ℝ =>
        1 / (1 + cylinderAxialScale t * u x) -
          2 * (cylinderAxialScale t * deriv (deriv u) x) /
            (1 + cylinderAxialScale t * u x) +
          (cylinderAxialScale t * deriv u x) ^ 2 /
            (2 * (1 + cylinderAxialScale t * u x) ^ 2) := by
    funext t
    rw [metricScalarAt_cylinderAxialPath]
  rw [hfun]
  exact hasDerivAt_axialExpression cylinderAxialScale (u x) (deriv u x)
    (deriv (deriv u) x) hasDerivAt_cylinderAxialScale hc0


/-- The bounded axial scale `t / (1 + C² t²)` for a bound `C > 0`. -/
noncomputable def cylinderAxialScaleC (C t : ℝ) : ℝ := t / (1 + C ^ 2 * t ^ 2)

theorem cylinderAxialScaleC_abs_le (C t : ℝ) (hC : 0 < C) :
    |cylinderAxialScaleC C t| ≤ 1 / (2 * C) := by
  rw [cylinderAxialScaleC, abs_div,
    abs_of_pos (by positivity : (0 : ℝ) < 1 + C ^ 2 * t ^ 2)]
  rw [div_le_iff₀ (by positivity : (0 : ℝ) < 1 + C ^ 2 * t ^ 2)]
  have h : 0 ≤ (C * |t| - 1) ^ 2 := sq_nonneg _
  have habs : |t| ^ 2 = t ^ 2 := sq_abs t
  have h2 : 2 * C * |t| ≤ 1 + C ^ 2 * t ^ 2 := by
    nlinarith [abs_nonneg t]
  have h2C : (0 : ℝ) < 2 * C := by positivity
  field_simp [h2C.ne']
  nlinarith

theorem hasDerivAt_cylinderAxialScaleC (C : ℝ) (_hC : 0 < C) :
    HasDerivAt (cylinderAxialScaleC C) 1 0 := by
  have hsq : HasDerivAt (fun t : ℝ => t ^ 2) 0 0 := by
    have h := (hasDerivAt_id (0 : ℝ)).pow 2
    convert h using 1
    · funext t
      rfl
    · norm_num
  have hden : HasDerivAt (fun t : ℝ => 1 + C ^ 2 * t ^ 2) 0 0 := by
    have h := (hasDerivAt_const (0 : ℝ) (1 : ℝ)).add (hsq.const_mul (C ^ 2))
    convert h using 1
    ring
  have h := (hasDerivAt_id (0 : ℝ)).div hden
    (by norm_num : (1 + C ^ 2 * (0 : ℝ) ^ 2) ≠ 0)
  convert h using 1
  · rfl
  · norm_num

/-- The axial path `dx² + (1 + cylinderAxialScaleC C t * u(x)) g_S`. -/
noncomputable def cylinderAxialPathC (u : ℝ → ℝ) (hu : ContDiff ℝ ∞ u)
    (C : ℝ) (hC : 0 < C) (hu_bdd : ∀ x, |u x| ≤ C) (t : ℝ) :
    SmoothRiemannianMetric WarpedCylinderModel WarpedCylinder :=
  warpedCylinderMetricOfCoeff (fun x => 1 + cylinderAxialScaleC C t * u x)
    (contDiff_const.add (contDiff_const.mul hu))
    (fun x => by
      have hc : |cylinderAxialScaleC C t| ≤ 1 / (2 * C) :=
        cylinderAxialScaleC_abs_le C t hC
      have hu' : |u x| ≤ C := hu_bdd x
      have hcu : |cylinderAxialScaleC C t * u x| ≤ 1 / 2 := by
        rw [abs_mul]
        have hcC : (1 / (2 * C)) * C = 1 / 2 := by
          field_simp [ne_of_gt hC]
        nlinarith [abs_nonneg (cylinderAxialScaleC C t), abs_nonneg (u x)]
      nlinarith [neg_abs_le (cylinderAxialScaleC C t * u x)])

theorem metricScalarAt_cylinderAxialPathC
    (u : ℝ → ℝ) (hu : ContDiff ℝ ∞ u) (C : ℝ) (hC : 0 < C)
    (hu_bdd : ∀ x, |u x| ≤ C) (y : WarpedCylinderSphere) (x t : ℝ) :
    metricScalarAt (cylinderAxialPathC u hu C hC hu_bdd t) (y, x) =
      1 / (1 + cylinderAxialScaleC C t * u x) -
        2 * (cylinderAxialScaleC C t * deriv (deriv u) x) /
          (1 + cylinderAxialScaleC C t * u x) +
        (cylinderAxialScaleC C t * deriv u x) ^ 2 /
          (2 * (1 + cylinderAxialScaleC C t * u x) ^ 2) := by
  rw [cylinderAxialPathC, metricScalarAt_warpedCylinderMetricOfCoeff]
  dsimp only
  rw [deriv_axialU u hu (cylinderAxialScaleC C t) x,
    deriv_deriv_axialU u hu (cylinderAxialScaleC C t) x]

theorem hasDerivAt_metricScalarAt_cylinderAxialPathC
    (u : ℝ → ℝ) (hu : ContDiff ℝ ∞ u) (C : ℝ) (hC : 0 < C)
    (hu_bdd : ∀ x, |u x| ≤ C) (y : WarpedCylinderSphere) (x : ℝ) :
    HasDerivAt (fun t => metricScalarAt (cylinderAxialPathC u hu C hC hu_bdd t) (y, x))
      (-u x - 2 * deriv (deriv u) x) 0 := by
  have hc0 : cylinderAxialScaleC C 0 = 0 := by norm_num [cylinderAxialScaleC]
  have hfun : (fun t => metricScalarAt (cylinderAxialPathC u hu C hC hu_bdd t) (y, x)) =
      fun t : ℝ =>
        1 / (1 + cylinderAxialScaleC C t * u x) -
          2 * (cylinderAxialScaleC C t * deriv (deriv u) x) /
            (1 + cylinderAxialScaleC C t * u x) +
          (cylinderAxialScaleC C t * deriv u x) ^ 2 /
            (2 * (1 + cylinderAxialScaleC C t * u x) ^ 2) := by
    funext t
    rw [metricScalarAt_cylinderAxialPathC]
  rw [hfun]
  exact hasDerivAt_axialExpression (cylinderAxialScaleC C) (u x) (deriv u x)
    (deriv (deriv u) x) (hasDerivAt_cylinderAxialScaleC C hC) hc0


/-- A smooth cutoff supported in `|t| < 1/(2C)`, equal to `1` for `|t| ≤ 1/(4C)`. -/
noncomputable def axialBump (C : ℝ) (hC : 0 < C) : ContDiffBump (0 : ℝ) where
  rIn := 1 / (4 * C)
  rOut := 1 / (2 * C)
  rIn_pos := by positivity
  rIn_lt_rOut := by
    have h4 : (0 : ℝ) < 4 * C := by positivity
    have h2 : (0 : ℝ) < 2 * C := by positivity
    rw [div_lt_div_iff₀ h4 h2]
    nlinarith

theorem axialBump_zero (C : ℝ) (hC : 0 < C) : axialBump C hC 0 = 1 := by
  apply ContDiffBump.one_of_mem_closedBall
  have h0 : (0 : ℝ) ≤ (axialBump C hC).rIn := (axialBump C hC).rIn_pos.le
  simpa [Metric.mem_closedBall] using h0

theorem axialBump_abs_mul_le (C : ℝ) (hC : 0 < C) (t : ℝ) :
    |t * axialBump C hC t| ≤ 1 / (2 * C) := by
  let φ := axialBump C hC
  change |t * φ t| ≤ 1 / (2 * C)
  have hrOut : φ.rOut = 1 / (2 * C) := rfl
  by_cases ht : |t| ≤ φ.rOut
  · rw [hrOut] at ht
    rw [abs_mul, abs_of_nonneg φ.nonneg]
    have hle1 : φ t ≤ 1 := φ.le_one
    nlinarith [abs_nonneg t]
  · have hge : φ.rOut ≤ |t| := by linarith
    have hzero : φ t = 0 := φ.zero_of_le_dist (by simpa [Real.dist_eq] using hge)
    rw [hzero, mul_zero, abs_zero]
    positivity

theorem hasDerivAt_t_mul_axialBump (C : ℝ) (hC : 0 < C) :
    HasDerivAt (fun t : ℝ => t * axialBump C hC t) 1 0 := by
  have hφ : DifferentiableAt ℝ (fun t : ℝ => axialBump C hC t) 0 :=
    (axialBump C hC).contDiff.differentiable (by decide : (∞ : WithTop ℕ∞) ≠ 0) 0
  have h := (hasDerivAt_id (0 : ℝ)).mul hφ.hasDerivAt
  have hφ0 : axialBump C hC 0 = 1 := axialBump_zero C hC
  convert h using 1
  · funext t
    rfl
  · rw [hφ0]
    simp

/-- The literal axial path, clamped outside the small interval `|t| < 1/(2C)`. -/
noncomputable def literalAxialPath (u : ℝ → ℝ) (hu : ContDiff ℝ ∞ u)
    (C : ℝ) (hC : 0 < C) (hu_bdd : ∀ x, |u x| ≤ C) (t : ℝ) :
    SmoothRiemannianMetric WarpedCylinderModel WarpedCylinder :=
  warpedCylinderMetricOfCoeff (fun x => 1 + (t * axialBump C hC t) * u x)
    (contDiff_const.add (contDiff_const.mul hu))
    (fun x => by
      have hclamp : |t * axialBump C hC t| ≤ 1 / (2 * C) :=
        axialBump_abs_mul_le C hC t
      have hu' : |u x| ≤ C := hu_bdd x
      have hcu : |(t * axialBump C hC t) * u x| ≤ 1 / 2 := by
        rw [abs_mul]
        have hcC : (1 / (2 * C)) * C = 1 / 2 := by field_simp [ne_of_gt hC]
        nlinarith [abs_nonneg (t * axialBump C hC t), abs_nonneg (u x)]
      nlinarith [neg_abs_le ((t * axialBump C hC t) * u x)])

theorem metricScalarAt_literalAxialPath
    (u : ℝ → ℝ) (hu : ContDiff ℝ ∞ u) (C : ℝ) (hC : 0 < C)
    (hu_bdd : ∀ x, |u x| ≤ C) (y : WarpedCylinderSphere) (x t : ℝ) :
    metricScalarAt (literalAxialPath u hu C hC hu_bdd t) (y, x) =
      1 / (1 + (t * axialBump C hC t) * u x) -
        2 * ((t * axialBump C hC t) * deriv (deriv u) x) /
          (1 + (t * axialBump C hC t) * u x) +
        ((t * axialBump C hC t) * deriv u x) ^ 2 /
          (2 * (1 + (t * axialBump C hC t) * u x) ^ 2) := by
  rw [literalAxialPath, metricScalarAt_warpedCylinderMetricOfCoeff]
  dsimp only
  rw [deriv_axialU u hu (t * axialBump C hC t) x,
    deriv_deriv_axialU u hu (t * axialBump C hC t) x]

theorem hasDerivAt_metricScalarAt_literalAxialPath
    (u : ℝ → ℝ) (hu : ContDiff ℝ ∞ u) (C : ℝ) (hC : 0 < C)
    (hu_bdd : ∀ x, |u x| ≤ C) (y : WarpedCylinderSphere) (x : ℝ) :
    HasDerivAt (fun t => metricScalarAt (literalAxialPath u hu C hC hu_bdd t) (y, x))
      (-u x - 2 * deriv (deriv u) x) 0 := by
  have hc0 : (0 : ℝ) * axialBump C hC 0 = 0 := by simp
  have hfun : (fun t => metricScalarAt (literalAxialPath u hu C hC hu_bdd t) (y, x)) =
      fun t : ℝ =>
        1 / (1 + (t * axialBump C hC t) * u x) -
          2 * ((t * axialBump C hC t) * deriv (deriv u) x) /
            (1 + (t * axialBump C hC t) * u x) +
          ((t * axialBump C hC t) * deriv u x) ^ 2 /
            (2 * (1 + (t * axialBump C hC t) * u x) ^ 2) := by
    funext t
    rw [metricScalarAt_literalAxialPath]
  rw [hfun]
  exact hasDerivAt_axialExpression (fun t => t * axialBump C hC t) (u x)
    (deriv u x) (deriv (deriv u) x) (hasDerivAt_t_mul_axialBump C hC) hc0

theorem literalAxialPath_coeff_eventuallyEq
    (u : ℝ → ℝ) (_hu : ContDiff ℝ ∞ u) (C : ℝ) (hC : 0 < C)
    (_hu_bdd : ∀ x, |u x| ≤ C) :
    ∀ᶠ t in 𝓝 (0 : ℝ), ∀ x, 1 + (t * axialBump C hC t) * u x = 1 + t * u x := by
  have hball : (0 : ℝ) ∈ Metric.ball (0 : ℝ) (axialBump C hC).rIn := by
    have hr : (0 : ℝ) < (axialBump C hC).rIn := (axialBump C hC).rIn_pos
    simpa [Metric.mem_ball] using hr
  filter_upwards [(axialBump C hC).eventuallyEq_one_of_mem_ball hball] with t ht x
  have ht' : axialBump C hC t = 1 := by simpa using ht
  rw [ht']
  ring


theorem mfderiv_swap_warpedCylinder (y : WarpedCylinderSphere) (x : ℝ) :
    mfderiv WarpedCylinderModel WarpedCylinderBaseModel
      (Prod.swap : WarpedCylinder → WarpedCylinderBase) (y, x) =
      (ContinuousLinearMap.snd ℝ (TangentSpace (𝓡 2) y) ℝ).prod
        (ContinuousLinearMap.fst ℝ (TangentSpace (𝓡 2) y) ℝ) := by
  exact (mfderiv_prodMk mdifferentiableAt_snd mdifferentiableAt_fst).trans
    (by rw [mfderiv_snd, mfderiv_fst]; rfl)

theorem mfderiv_swap_warpedCylinder_apply (y : WarpedCylinderSphere) (x : ℝ)
    (v : TangentSpace WarpedCylinderModel (y, x)) :
    mfderiv WarpedCylinderModel WarpedCylinderBaseModel
      (Prod.swap : WarpedCylinder → WarpedCylinderBase) (y, x) v = (v.2, v.1) := by
  have h := congrArg
    (fun L : TangentSpace WarpedCylinderModel (y, x) →L[ℝ]
        TangentSpace WarpedCylinderBaseModel (y, x).swap => L v)
    (mfderiv_swap_warpedCylinder y x)
  change mfderiv WarpedCylinderModel WarpedCylinderBaseModel
    (Prod.swap : WarpedCylinder → WarpedCylinderBase) (y, x) v =
      (((ContinuousLinearMap.snd ℝ (TangentSpace (𝓡 2) y) ℝ).prod
        (ContinuousLinearMap.fst ℝ (TangentSpace (𝓡 2) y) ℝ)) v) at h
  rw [show (((ContinuousLinearMap.snd ℝ (TangentSpace (𝓡 2) y) ℝ).prod
        (ContinuousLinearMap.fst ℝ (TangentSpace (𝓡 2) y) ℝ)) v) = (v.2, v.1) from rfl] at h
  exact h

theorem warpedCylinderMetric_one_inner_eq_roundCylinderMetric
    (p : WarpedCylinder) (v w : TangentSpace WarpedCylinderModel p) :
    (warpedCylinderMetric (fun _ : ℝ => 1) contDiff_const (fun _ => zero_lt_one)).inner p v w =
      (DifferentialGeometry.Geometry.Metric.roundCylinderMetric
        (E := EuclideanSpace ℝ (Fin 3)) (n := 2)).inner p v w := by
  rcases p with ⟨y, x⟩
  rw [warpedCylinderMetric, Diffeomorph.pullbackMetricCross_inner]
  change ((euclideanMetric (E := ℝ)).warpedProduct cylinderSphereMetric
      (fun _ : ℝ => 1) contMDiff_const (fun _ => zero_lt_one)).inner (x, y)
      (mfderiv WarpedCylinderModel WarpedCylinderBaseModel
        (Prod.swap : WarpedCylinder → WarpedCylinderBase) (y, x) v)
      (mfderiv WarpedCylinderModel WarpedCylinderBaseModel
        (Prod.swap : WarpedCylinder → WarpedCylinderBase) (y, x) w) = _
  rw [mfderiv_swap_warpedCylinder_apply, mfderiv_swap_warpedCylinder_apply]
  erw [SmoothRiemannianMetric.warpedProduct_inner]
  erw [DifferentialGeometry.Geometry.Metric.roundCylinderMetric_inner]
  rw [cylinderSphereMetric, scaleMetric_inner, roundMetric_inner]
  simp [euclideanMetric_inner]
  ring

theorem warpedCylinderMetric_one_eq_roundCylinderMetric :
    warpedCylinderMetric (fun _ : ℝ => 1) contDiff_const (fun _ => zero_lt_one) =
      DifferentialGeometry.Geometry.Metric.roundCylinderMetric
        (E := EuclideanSpace ℝ (Fin 3)) (n := 2) := by
  apply SmoothRiemannianMetric.ext_inner
  intro p v w
  exact warpedCylinderMetric_one_inner_eq_roundCylinderMetric p v w

theorem metricScalarAt_roundCylinderMetric (p : WarpedCylinder) :
    metricScalarAt (DifferentialGeometry.Geometry.Metric.roundCylinderMetric
      (E := EuclideanSpace ℝ (Fin 3)) (n := 2)) p = 1 := by
  rw [DifferentialGeometry.Geometry.Curvature.metricScalarAt_roundCylinder]
  norm_num

theorem metricScalarAt_warpedCylinderMetric_one_eq_roundCylinder
    (p : WarpedCylinder) :
    metricScalarAt (warpedCylinderMetric (fun _ : ℝ => 1) contDiff_const
      (fun _ => zero_lt_one)) p =
      metricScalarAt (DifferentialGeometry.Geometry.Metric.roundCylinderMetric
        (E := EuclideanSpace ℝ (Fin 3)) (n := 2)) p := by
  rw [metricScalarAt_warpedCylinderMetric_one, metricScalarAt_roundCylinderMetric]



theorem metricRicciAt_eq_sum_metricRm04_of_orthonormal
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [CompleteSpace E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
    [BoundarylessManifold I M] [I.Boundaryless]
    (g : SmoothRiemannianMetric I M) (x : M)
    (B : Fin (Module.finrank ℝ E) → TangentSpace I x)
    (hB : ∀ i j, g.inner x (B i) (B j) = if i = j then (1 : ℝ) else 0)
    (v w : TangentSpace I x) :
    metricRicciAt g x (vec2 v w) =
      ∑ i, metricRm04StandardAt g x (B i) v w (B i) := by
  rw [metricRicciAt_apply_eq_ricciTensor]
  rw [ricciTensor_eq_orthonormal_trace (I := I) g x v w B hB]
  refine Finset.sum_congr rfl ?_
  intro i _
  exact (g.symm x (B i) (riemannOp (cov := leviCivitaConnection (I := I) g) x (B i) v w)).symm.trans
    (eq_inner_riem (I := I) g x (B i) v w (B i)).symm

end
end DifferentialGeometry.Geometry.Curvature
