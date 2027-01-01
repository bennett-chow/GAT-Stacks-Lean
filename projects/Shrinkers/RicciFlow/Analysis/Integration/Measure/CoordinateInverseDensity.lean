/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Analysis.Integration.Measure.Parametric.Density
import RicciFlow.Geometry.Operator.Gradient.CoordinateLocalDiffeomorph

/-! # Density of the actual coordinate inverse

The coordinate inverse is precomposed with `toEuclidean`, which carries
`chartModelBasis E` to the standard coordinate basis. Its parametric density
is reciprocal to the square root of the original gradient Gram determinant.
This is the pointwise normalization needed after `eq_nab_w_bound` and in
`Cl_m_12` of Bamler III, arXiv:2009.03243v2, `Lem_lower_bound_WW`.
-/

set_option autoImplicit false
noncomputable section
open Manifold DifferentialGeometry DifferentialGeometry.Geometry.Operator
  DifferentialGeometry.Tensor.Coordinates
open scoped Manifold ContDiff BigOperators

namespace DifferentialGeometry.Integral.Measure

private theorem dual_gram_det_mul {V ι : Type*} [AddCommGroup V] [Module ℝ V]
    [Fintype ι] [DecidableEq ι] (b : Module.Basis ι ℝ V)
    (B : LinearMap.BilinForm ℝ V) (hs : B.IsSymm) (v : ι → V)
    (hd : ∀ i j, B (v i) (b j) = if i = j then 1 else 0) :
    (Matrix.of fun i j => B (b i) (b j)).det *
      (Matrix.of fun i j => B (v i) (v j)).det = 1 := by
  have hr (i j : ι) : B (v i) (v j) = b.repr (v j) i := by
    calc
      B (v i) (v j) = B (v i) (∑ k, b.repr (v j) k • b k) :=
        congrArg (B (v i)) (b.sum_repr (v j)).symm
      _ = b.repr (v j) i := by
        simp only [map_sum, map_smul, smul_eq_mul, hd]
        simp
  have hm : (Matrix.of fun i j => B (b i) (b j)) *
      (Matrix.of fun i j => B (v i) (v j)) = 1 := by
    ext i j
    rw [Matrix.mul_apply]
    simp_rw [Matrix.of_apply, hr]
    calc
      ∑ k, B (b i) (b k) * b.repr (v j) k =
          B (b i) (∑ k, b.repr (v j) k • b k) := by
        simp only [map_sum, map_smul, smul_eq_mul, mul_comm]
      _ = B (b i) (v j) := by rw [b.sum_repr]
      _ = B (v j) (b i) := hs.eq _ _
      _ = (1 : Matrix ι ι ℝ) i j := by simp only [hd, Matrix.one_apply, eq_comm]
  rw [← Matrix.det_mul, hm, Matrix.det_one]

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

private theorem inverse_coordinate_duality
    (g : SmoothRiemannianMetric I M) (y : Fin (Module.finrank ℝ E) → M → ℝ)
    (hy : ∀ i, ContMDiff I 𝓘(ℝ) ∞ (y i)) {p : M}
    (h : IsLocalDiffeomorphAt I 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) ∞
      (fun q => WithLp.toLp 2 (fun i => y i q)) p) {x : E}
    (hx : toEuclidean (E := E) x ∈ h.localInverse.source)
    (i j : Fin (Module.finrank ℝ E)) :
    let Ψ : E → M := fun z => h.localInverse (toEuclidean (E := E) z)
    g.inner (Ψ x) (gradientFun g (y i) (Ψ x))
      (mfderiv 𝓘(ℝ, E) I Ψ x (chartModelBasis E j)) = if i = j then 1 else 0 := by
  let Ψ : E → M := fun z => h.localInverse (toEuclidean (E := E) z)
  let T := toEuclidean (E := E)
  have hΨ : MDifferentiableAt 𝓘(ℝ, E) I Ψ x :=
    ((h.localInverse.contMDiffOn_toFun.contMDiffAt
      (h.localInverse.open_source.mem_nhds hx)).mdifferentiableAt (by simp)).comp x
      ((T.toContinuousLinearMap.contMDiff (n := ∞)).mdifferentiable (by simp) x)
  let L := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin (Module.finrank ℝ E) => ℝ)
  let P : E →L[ℝ] ℝ :=
    ((ContinuousLinearMap.proj i).comp L.toContinuousLinearMap).comp T.toContinuousLinearMap
  have heq : (fun z => y i (Ψ z)) =ᶠ[nhds x] P := by
    filter_upwards [T.continuous.continuousAt.preimage_mem_nhds
      (h.localInverse.open_source.mem_nhds hx)] with z hz
    exact congrArg (fun v : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) => v i)
      (h.localInverse_right_inv hz)
  have hc := mvfderiv_comp_apply x ((hy i).mdifferentiable (by simp) (Ψ x)) hΨ
    (chartModelBasis E j)
  rw [mvfderiv_eq_fderiv] at hc
  change fderiv ℝ (fun z => y i (Ψ z)) x (chartModelBasis E j) = _ at hc
  rw [heq.fderiv_eq, P.fderiv] at hc
  change g.inner (Ψ x) (gradientFun g (y i) (Ψ x))
    (mfderiv 𝓘(ℝ, E) I Ψ x (chartModelBasis E j)) = _
  rw [inner_gradientFun, ← hc]
  simp [P, T, L, chartModelBasis_apply]

/-- The density of the actual coordinate inverse, normalized by `toEuclidean`,
multiplied by the square root of the original gradient Gram determinant is one. -/
theorem coordinateLocalInverse_paramDensity_mul_sqrt_gram_det
    (g : SmoothRiemannianMetric I M) (y : Fin (Module.finrank ℝ E) → M → ℝ)
    (hy : ∀ i, ContMDiff I 𝓘(ℝ) ∞ (y i)) {p : M}
    (h : IsLocalDiffeomorphAt I 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) ∞
      (fun q => WithLp.toLp 2 (fun i => y i q)) p) {x : E}
    (hx : toEuclidean (E := E) x ∈ h.localInverse.source) :
    let Ψ : E → M := fun z => h.localInverse (toEuclidean (E := E) z)
    let G : Matrix (Fin (Module.finrank ℝ E)) (Fin (Module.finrank ℝ E)) ℝ :=
      fun i j => g.inner (Ψ x) (gradientFun g (y i) (Ψ x)) (gradientFun g (y j) (Ψ x))
    paramDensity (I := I) g Ψ x * Real.sqrt G.det = 1 := by
  let T := toEuclidean (E := E)
  let Ψ : E → M := fun z => h.localInverse (T z)
  have hInv := PartialDiffeomorph.isLocalDiffeomorphAt _ _ _ h.localInverse hx
  have hT : MDifferentiableAt 𝓘(ℝ, E)
      𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) T x :=
    (T.toContinuousLinearMap.contMDiff (n := ∞)).mdifferentiable (by simp) x
  have hΨ : MDifferentiableAt 𝓘(ℝ, E) I Ψ x :=
    (hInv.mdifferentiableAt (by simp)).comp x hT
  let e : E ≃L[ℝ] TangentSpace I (Ψ x) :=
    T.trans (hInv.mfderivToContinuousLinearEquiv (by simp))
  let b := (chartModelBasis E).map e.toLinearEquiv
  have he (i : Fin (Module.finrank ℝ E)) :
      b i = mfderiv 𝓘(ℝ, E) I Ψ x (chartModelBasis E i) := by
    change e (chartModelBasis E i) = _
    rw [show Ψ = h.localInverse ∘ T from rfl,
      mfderiv_comp x (hInv.mdifferentiableAt (by simp)) hT, mfderiv_eq_fderiv]
    change e (chartModelBasis E i) =
      mfderiv _ I h.localInverse (T x) (fderiv ℝ T x (chartModelBasis E i))
    rw [T.fderiv]
    rfl
  let v := fun i => gradientFun g (y i) (Ψ x)
  let G : Matrix (Fin (Module.finrank ℝ E)) (Fin (Module.finrank ℝ E)) ℝ :=
    fun i j => g.inner (Ψ x) (v i) (v j)
  have hd (i j : Fin (Module.finrank ℝ E)) :
      (g.inner (Ψ x)).toBilinForm (v i) (b j) = if i = j then 1 else 0 := by
    rw [ContinuousLinearMap.toBilinForm_apply, he]
    exact inverse_coordinate_duality g y hy h hx i j
  have hdet : (paramGramMatrix g Ψ x).det * G.det = 1 := by
    have hh := dual_gram_det_mul b (g.inner (Ψ x)).toBilinForm
      ⟨fun u v => g.symm (Ψ x) u v⟩ v hd
    have hH : (Matrix.of fun i j => (g.inner (Ψ x)).toBilinForm (b i) (b j)) =
        paramGramMatrix g Ψ x := by
      ext i j
      simp only [Matrix.of_apply, ContinuousLinearMap.toBilinForm_apply, he,
        paramGramMatrix_apply]
    have hG : (Matrix.of fun i j => (g.inner (Ψ x)).toBilinForm (v i) (v j)) = G := rfl
    rw [hH, hG] at hh
    exact hh
  have hchart : Ψ x ∈ (trivializationAt E (TangentSpace I) (Ψ x)).baseSet := by
    rw [trivializationAt_baseSet_eq_chartAt_source]
    exact mem_chart_source _ _
  have hnonneg : 0 ≤ (paramGramMatrix g Ψ x).det := by
    rw [paramGramMatrix_det_eq_sq_det_mul g Ψ hΨ (Ψ x) hchart]
    exact mul_nonneg (sq_nonneg _) (chartGramMatrix_det_pos g (Ψ x) hchart).le
  change Real.sqrt (paramGramMatrix g Ψ x).det * Real.sqrt G.det = 1
  rw [← Real.sqrt_mul hnonneg, hdet, Real.sqrt_one]

end DifferentialGeometry.Integral.Measure
