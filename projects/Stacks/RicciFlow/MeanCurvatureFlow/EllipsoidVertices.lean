/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import RicciFlow.MeanCurvatureFlow.MeanCurvatureVector
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! # Mean curvature at the vertices of an ellipsoid of revolution

Source: Differential Geometry Stacks Project, Mean Curvature Flow, Huisken's theorem
(`/threetheorems/mean-curvature-flow/huisken/#example`): the ellipsoid speeds
`-a' = 2a / b²` at the tips and `-b' = b / a² + 1 / b` at the equator.

The ellipsoid is `(x₀² + x₁²) / b² + x₂² / a² = 1` in `ℝ³`: its axis of revolution is `e₂`,
with semi-axis `a`, and its equatorial radius is `b`. With the mean curvature vector
`H = Σᵢⱼ gⁱʲ A(∂ᵢ, ∂ⱼ)` of `MeanCurvatureVector` (trace, no factor `1/m`), we compute:

* at the equator point `(b, 0, 0)`, in the chart
  `F(θ, φ) = (b cos θ cos φ, b cos θ sin φ, a sin θ)`: `H = -(b / a² + 1 / b) e₀`;
* at the tip `(0, 0, a)`, in the graph chart `F(x, y) = (x, y, a √(1 - (x² + y²) / b²))`:
  `H = -(2a / b²) e₂`.

The tip identity is proved for the explicit map with no restriction on `a, b`. Its ellipsoid
interpretation needs `a, b > 0`, and the graph describes the ellipsoid over `x² + y² < b²`. At
`b = 0` Lean's division convention makes the chart the plane `z = a`, and at `a = 0` it is the
plane `z = 0`; these are separate flat examples. Tangent data alone cannot give `H`: the caps
`z = a - λ(x² + y²)/2` share value and differential at the top but have `H = -2λ e₂`.

The meridian curvature at the equator is `b / a²` (not `a / b²`). For `a = b` both give
`|H| = 2 / a`, the round sphere. For `a > b > 0` the tip speed over `a` exceeds the equator speed
over `b` by `1/b² - 1/a² > 0`, so the aspect ratio `a / b` initially decreases; this says nothing
about whether the flow stays in the ellipsoid family.

The second derivatives are computed along coordinate lines: for a `C²` map, `D²F(x)(u, u)` is
the second derivative of `t ↦ F(x + t u)` at `0`.
-/

namespace RicciFlow.MeanCurvatureFlow.EllipsoidVertices

open RicciFlow.MeanCurvatureFlow.MeanCurvatureVector Filter Topology

/-- The equator chart `F(θ, φ) = (b cos θ cos φ, b cos θ sin φ, a sin θ)` of the ellipsoid
`(x₀² + x₁²) / b² + x₂² / a² = 1`. At `(0, 0)` it passes through the equator point `(b, 0, 0)`. -/
noncomputable def equatorChart (a b : ℝ) (p : ℝ × ℝ) : EuclideanSpace ℝ (Fin 3) :=
  (b * Real.cos p.1 * Real.cos p.2) • EuclideanSpace.single 0 1 +
    (b * Real.cos p.1 * Real.sin p.2) • EuclideanSpace.single 1 1 +
    (a * Real.sin p.1) • EuclideanSpace.single 2 1

/-- The graph chart `F(x, y) = (x, y, a √(1 - (x² + y²) / b²))` of the upper half of the
ellipsoid `(x₀² + x₁²) / b² + x₂² / a² = 1` (for `a, b > 0`, over `x² + y² < b²`). At `(0, 0)`
it passes through the tip `(0, 0, a)`. -/
noncomputable def tipChart (a b : ℝ) (p : ℝ × ℝ) : EuclideanSpace ℝ (Fin 3) :=
  p.1 • EuclideanSpace.single 0 1 + p.2 • EuclideanSpace.single 1 1 +
    (a * Real.sqrt (1 - (p.1 ^ 2 + p.2 ^ 2) / b ^ 2)) • EuclideanSpace.single 2 1

section Helpers

variable {D E : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

omit [FiniteDimensional ℝ D] in
private theorem hasDerivAt_line {F : D → E} {x u : D} {t : ℝ}
    (hF : DifferentiableAt ℝ F (x + t • u)) :
    HasDerivAt (fun s : ℝ => F (x + s • u)) (fderiv ℝ F (x + t • u) u) t := by
  have hc : HasDerivAt (fun s : ℝ => x + s • u) u t := by
    simpa using ((hasDerivAt_id t).smul_const u).const_add x
  exact hF.hasFDerivAt.comp_hasDerivAt t hc

omit [FiniteDimensional ℝ D] in
private theorem fderiv_apply_eq {F : D → E} {x u : D} {v : E} (hF : DifferentiableAt ℝ F x)
    (h : HasDerivAt (fun s : ℝ => F (x + s • u)) v 0) : fderiv ℝ F x u = v := by
  have := hasDerivAt_line (t := 0) (u := u) (by simpa using hF)
  simpa using this.unique h

omit [FiniteDimensional ℝ D] in
private theorem sndFDeriv_apply_self_eq {F : D → E} {x : D} (hF : ContDiffAt ℝ 2 F x) (u : D)
    {γ' : ℝ → E} {v : E}
    (h1 : ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt (fun s : ℝ => F (x + s • u)) (γ' t) t)
    (h2 : HasDerivAt γ' v 0) : fderiv ℝ (fderiv ℝ F) x u u = v := by
  have hev : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ F y :=
    (hF.eventually (by simp)).mono fun y hy => hy.differentiableAt (by simp)
  have hc : Tendsto (fun t : ℝ => x + t • u) (𝓝 0) (𝓝 x) := by
    have : Continuous (fun t : ℝ => x + t • u) := by fun_prop
    simpa using this.tendsto 0
  have hev' : (fun t : ℝ => fderiv ℝ F (x + t • u) u) =ᶠ[𝓝 0] γ' :=
    (h1.and (hc.eventually hev)).mono fun t ht => (hasDerivAt_line ht.2).unique ht.1
  have hA : HasDerivAt (fun t : ℝ => fderiv ℝ F (x + t • u) u) v 0 :=
    h2.congr_of_eventuallyEq hev'
  have hL : DifferentiableAt ℝ (fderiv ℝ F) x :=
    (hF.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hc0 : HasDerivAt (fun s : ℝ => x + s • u) u 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const u).const_add x
  have hB := (hL.hasFDerivAt.clm_apply (hasFDerivAt_const u x)).comp_hasDerivAt_of_eq 0 hc0
    (by simp)
  have := hB.unique hA
  simpa using this

private theorem normalPart_eq_self {F : D → E} {x : D} {w : E} (hw : w ∈ (tangentSpace F x)ᗮ) :
    normalPart F x w = w := by
  rw [normalPart, (Submodule.starProjection_apply_eq_zero_iff _).mpr hw, sub_zero]

private theorem mem_orthogonal_of_prod {F : ℝ × ℝ → E} {w : E}
    (h0 : @inner ℝ E _ (fderiv ℝ F 0 (1, 0)) w = 0)
    (h1 : @inner ℝ E _ (fderiv ℝ F 0 (0, 1)) w = 0) : w ∈ (tangentSpace F 0)ᗮ := by
  rw [Submodule.mem_orthogonal]
  rintro y ⟨z, rfl⟩
  have hz : z = z.1 • ((1 : ℝ), (0 : ℝ)) + z.2 • ((0 : ℝ), (1 : ℝ)) := by
    ext <;> simp
  simp only [ContinuousLinearMap.coe_coe]
  rw [hz, map_add, map_smul, map_smul, inner_add_left, real_inner_smul_left,
    real_inner_smul_left, h0, h1]
  ring

end Helpers

local notation "e" i => EuclideanSpace.single (i : Fin 3) (1 : ℝ)

private theorem equator_line0 (a b : ℝ) :
    (fun s : ℝ => equatorChart a b (0 + s • ((1 : ℝ), (0 : ℝ)))) =
      fun s => (b * Real.cos s) • (e 0) + (a * Real.sin s) • (e 2) := by
  funext s
  simp [equatorChart]

private theorem equator_line1 (a b : ℝ) :
    (fun s : ℝ => equatorChart a b (0 + s • ((0 : ℝ), (1 : ℝ)))) =
      fun s => (b * Real.cos s) • (e 0) + (b * Real.sin s) • (e 1) := by
  funext s
  simp [equatorChart]

private theorem equator_contDiff (a b : ℝ) : ContDiff ℝ 2 (equatorChart a b) := by
  unfold equatorChart
  fun_prop

private theorem equator_d0 (a b : ℝ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => equatorChart a b (0 + s • ((1 : ℝ), (0 : ℝ))))
      ((b * -Real.sin t) • (e 0) + (a * Real.cos t) • (e 2)) t := by
  rw [equator_line0]
  exact (((Real.hasDerivAt_cos t).const_mul b).smul_const _).add
    (((Real.hasDerivAt_sin t).const_mul a).smul_const _)

private theorem equator_d1 (a b : ℝ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => equatorChart a b (0 + s • ((0 : ℝ), (1 : ℝ))))
      ((b * -Real.sin t) • (e 0) + (b * Real.cos t) • (e 1)) t := by
  rw [equator_line1]
  exact (((Real.hasDerivAt_cos t).const_mul b).smul_const _).add
    (((Real.hasDerivAt_sin t).const_mul b).smul_const _)

private theorem equator_dd0 (a b : ℝ) :
    fderiv ℝ (fderiv ℝ (equatorChart a b)) 0 ((1 : ℝ), (0 : ℝ)) ((1 : ℝ), (0 : ℝ)) =
      (-b) • (e 0) := by
  refine sndFDeriv_apply_self_eq (equator_contDiff a b).contDiffAt _
    (Eventually.of_forall fun t => equator_d0 a b t) ?_
  refine ((((Real.hasDerivAt_sin 0).neg.const_mul b).smul_const (e 0)).add
    (((Real.hasDerivAt_cos 0).const_mul a).smul_const (e 2))).congr_deriv ?_
  simp

private theorem equator_dd1 (a b : ℝ) :
    fderiv ℝ (fderiv ℝ (equatorChart a b)) 0 ((0 : ℝ), (1 : ℝ)) ((0 : ℝ), (1 : ℝ)) =
      (-b) • (e 0) := by
  refine sndFDeriv_apply_self_eq (equator_contDiff a b).contDiffAt _
    (Eventually.of_forall fun t => equator_d1 a b t) ?_
  refine ((((Real.hasDerivAt_sin 0).neg.const_mul b).smul_const (e 0)).add
    (((Real.hasDerivAt_cos 0).const_mul b).smul_const (e 1))).congr_deriv ?_
  simp

private theorem equator_fd0 (a b : ℝ) :
    fderiv ℝ (equatorChart a b) 0 ((1 : ℝ), (0 : ℝ)) = a • (e 2) := by
  have := fderiv_apply_eq ((equator_contDiff a b).differentiable (by simp) 0) (equator_d0 a b 0)
  simpa using this

private theorem equator_fd1 (a b : ℝ) :
    fderiv ℝ (equatorChart a b) 0 ((0 : ℝ), (1 : ℝ)) = b • (e 1) := by
  have := fderiv_apply_eq ((equator_contDiff a b).differentiable (by simp) 0) (equator_d1 a b 0)
  simpa using this

/-- **Equator of the ellipsoid.** At the equator point `(b, 0, 0)`, the mean curvature vector is
`H = -(b / a² + 1 / b) e₀`: the meridian ellipse has curvature `b / a²` there and the
equatorial circle has curvature `1 / b`. `H` is the unnormalized trace of `A` and points inward.
Proof: in the basis `(a⁻¹, 0), (0, b⁻¹)` the images `dF` are `e₂, e₁` (orthonormal), and
`D²F` on `(1, 0)` and `(0, 1)` is `-b e₀`, normal to the tangent plane. `a ≠ 0` and `b ≠ 0`
make this basis exist (the chart is an immersion at `0`); the result holds for every basis `c`. -/
theorem meanCurvatureVector_equatorChart {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0)
    (c : Module.Basis (Fin 2) ℝ (ℝ × ℝ)) :
    meanCurvatureVector (equatorChart a b) 0 c =
      -(b / a ^ 2 + 1 / b) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) := by
  have hw : ∀ i, IsUnit (![a⁻¹, b⁻¹] i) := by
    intro i; fin_cases i <;> simp [ha, hb]
  let c' := (Module.Basis.finTwoProd ℝ).isUnitSMul hw
  have hc0 : c' 0 = a⁻¹ • ((1 : ℝ), (0 : ℝ)) := by
    simp [c', Module.Basis.isUnitSMul_apply]
  have hc1 : c' 1 = b⁻¹ • ((0 : ℝ), (1 : ℝ)) := by
    simp [c', Module.Basis.isUnitSMul_apply]
  have hd0 : fderiv ℝ (equatorChart a b) 0 (c' 0) = e 2 := by
    rw [hc0, map_smul, equator_fd0, smul_smul, inv_mul_cancel₀ ha, one_smul]
  have hd1 : fderiv ℝ (equatorChart a b) 0 (c' 1) = e 1 := by
    rw [hc1, map_smul, equator_fd1, smul_smul, inv_mul_cancel₀ hb, one_smul]
  have hon : Orthonormal ℝ fun i => fderiv ℝ (equatorChart a b) 0 (c' i) := by
    rw [orthonormal_iff_ite]
    intro i j
    fin_cases i <;> fin_cases j <;> simp [hd0, hd1, EuclideanSpace.inner_single_right]
  have hperp : (e 0) ∈ (tangentSpace (equatorChart a b) 0)ᗮ :=
    mem_orthogonal_of_prod (by simp [equator_fd0, EuclideanSpace.inner_single_right])
      (by simp [equator_fd1, EuclideanSpace.inner_single_right])
  rw [meanCurvatureVector_basis_indep _ _ c c', meanCurvatureVector_eq_sum_of_orthonormal _ _ _ hon,
    Fin.sum_univ_two, secondFundamentalForm, secondFundamentalForm, hc0, hc1]
  simp only [map_smul, smul_apply, equator_dd0, equator_dd1]
  rw [normalPart_eq_self (Submodule.smul_mem _ _ (Submodule.smul_mem _ _
      (Submodule.smul_mem _ _ hperp))),
    normalPart_eq_self (Submodule.smul_mem _ _ (Submodule.smul_mem _ _
      (Submodule.smul_mem _ _ hperp)))]
  simp only [smul_smul, ← add_smul]
  congr 1
  field_simp
  ring

private theorem tip_line0 (a b : ℝ) :
    (fun s : ℝ => tipChart a b (0 + s • ((1 : ℝ), (0 : ℝ)))) =
      fun s => s • (e 0) + (a * Real.sqrt (1 - s ^ 2 / b ^ 2)) • (e 2) := by
  funext s
  simp [tipChart]

private theorem tip_line1 (a b : ℝ) :
    (fun s : ℝ => tipChart a b (0 + s • ((0 : ℝ), (1 : ℝ)))) =
      fun s => s • (e 1) + (a * Real.sqrt (1 - s ^ 2 / b ^ 2)) • (e 2) := by
  funext s
  simp [tipChart]

private theorem tip_contDiffAt (a b : ℝ) : ContDiffAt ℝ 2 (tipChart a b) 0 := by
  unfold tipChart
  have : ContDiffAt ℝ 2 (fun p : ℝ × ℝ => Real.sqrt (1 - (p.1 ^ 2 + p.2 ^ 2) / b ^ 2)) 0 :=
    ContDiffAt.sqrt (by fun_prop) (by simp)
  fun_prop

private theorem tip_hg (b t : ℝ) :
    HasDerivAt (fun s : ℝ => 1 - s ^ 2 / b ^ 2) (-(2 * t / b ^ 2)) t := by
  have := ((hasDerivAt_pow 2 t).div_const (b ^ 2)).const_sub 1
  convert this using 1
  simp

private theorem tip_prof (a b t : ℝ) (ht : 0 < 1 - t ^ 2 / b ^ 2) :
    HasDerivAt (fun s : ℝ => a * Real.sqrt (1 - s ^ 2 / b ^ 2))
      (a * (-(2 * t / b ^ 2) / (2 * Real.sqrt (1 - t ^ 2 / b ^ 2)))) t :=
  ((tip_hg b t).sqrt ht.ne').const_mul a

private theorem tip_prof2 (a b : ℝ) :
    HasDerivAt (fun t : ℝ => a * (-(2 * t / b ^ 2) / (2 * Real.sqrt (1 - t ^ 2 / b ^ 2))))
      (-(a / b ^ 2)) 0 := by
  have hn : HasDerivAt (fun t : ℝ => -(2 * t / b ^ 2)) (-(2 * 1 / b ^ 2)) 0 :=
    (((hasDerivAt_id (0 : ℝ)).const_mul 2).div_const (b ^ 2)).neg
  have hd : HasDerivAt (fun t : ℝ => 2 * Real.sqrt (1 - t ^ 2 / b ^ 2))
      (2 * (-(2 * 0 / b ^ 2) / (2 * Real.sqrt (1 - 0 ^ 2 / b ^ 2)))) 0 :=
    ((tip_hg b 0).sqrt (by simp)).const_mul 2
  refine ((hn.div hd (by simp)).const_mul a).congr_deriv ?_
  simp
  ring

private theorem tip_ev (b : ℝ) : ∀ᶠ t in 𝓝 (0 : ℝ), 0 < 1 - t ^ 2 / b ^ 2 := by
  have hcont : Continuous (fun t : ℝ => 1 - t ^ 2 / b ^ 2) := by fun_prop
  exact (hcont.tendsto 0).eventually (lt_mem_nhds (by simp))

private theorem tip_dd0 (a b : ℝ) :
    fderiv ℝ (fderiv ℝ (tipChart a b)) 0 ((1 : ℝ), (0 : ℝ)) ((1 : ℝ), (0 : ℝ)) =
      (-(a / b ^ 2)) • (e 2) := by
  refine sndFDeriv_apply_self_eq (tip_contDiffAt a b) _ (γ' := fun t => (1 : ℝ) • (e 0) +
      (a * (-(2 * t / b ^ 2) / (2 * Real.sqrt (1 - t ^ 2 / b ^ 2)))) • (e 2))
    ((tip_ev b).mono fun t ht => ?_) ?_
  · rw [tip_line0]
    exact ((hasDerivAt_id t).smul_const (e 0)).add ((tip_prof a b t ht).smul_const (e 2))
  · refine (((tip_prof2 a b).smul_const (e 2)).const_add ((1 : ℝ) • (e 0))).congr_deriv ?_
    simp

private theorem tip_dd1 (a b : ℝ) :
    fderiv ℝ (fderiv ℝ (tipChart a b)) 0 ((0 : ℝ), (1 : ℝ)) ((0 : ℝ), (1 : ℝ)) =
      (-(a / b ^ 2)) • (e 2) := by
  refine sndFDeriv_apply_self_eq (tip_contDiffAt a b) _ (γ' := fun t => (1 : ℝ) • (e 1) +
      (a * (-(2 * t / b ^ 2) / (2 * Real.sqrt (1 - t ^ 2 / b ^ 2)))) • (e 2))
    ((tip_ev b).mono fun t ht => ?_) ?_
  · rw [tip_line1]
    exact ((hasDerivAt_id t).smul_const (e 1)).add ((tip_prof a b t ht).smul_const (e 2))
  · refine (((tip_prof2 a b).smul_const (e 2)).const_add ((1 : ℝ) • (e 1))).congr_deriv ?_
    simp

private theorem tip_fd0 (a b : ℝ) : fderiv ℝ (tipChart a b) 0 ((1 : ℝ), (0 : ℝ)) = e 0 := by
  have h : HasDerivAt (fun s : ℝ => tipChart a b (0 + s • ((1 : ℝ), (0 : ℝ)))) (e 0) 0 := by
    rw [tip_line0]
    refine (((hasDerivAt_id (0 : ℝ)).smul_const (e 0)).add
      ((tip_prof a b 0 (by simp)).smul_const (e 2))).congr_deriv ?_
    simp
  exact fderiv_apply_eq ((tip_contDiffAt a b).differentiableAt (by simp)) h

private theorem tip_fd1 (a b : ℝ) : fderiv ℝ (tipChart a b) 0 ((0 : ℝ), (1 : ℝ)) = e 1 := by
  have h : HasDerivAt (fun s : ℝ => tipChart a b (0 + s • ((0 : ℝ), (1 : ℝ)))) (e 1) 0 := by
    rw [tip_line1]
    refine (((hasDerivAt_id (0 : ℝ)).smul_const (e 1)).add
      ((tip_prof a b 0 (by simp)).smul_const (e 2))).congr_deriv ?_
    simp
  exact fderiv_apply_eq ((tip_contDiffAt a b).differentiableAt (by simp)) h

/-- **Tip of the ellipsoid.** At the tip `(0, 0, a)`, the mean curvature vector is
`H = -(2a / b²) e₂`: both principal curvatures equal `a / b²`, the curvature of the meridian
ellipse at the end of its axis of length `a`. `H` points inward (down when `a > 0`). The graph
chart has `dF(1,0) = e₀`, `dF(0,1) = e₁` and second derivatives `-(a / b²) e₂`. No hypothesis is
needed: for `a = 0` or `b = 0` the chart is a flat plane and both sides are `0` (`x / 0 = 0`). -/
theorem meanCurvatureVector_tipChart (a b : ℝ) (c : Module.Basis (Fin 2) ℝ (ℝ × ℝ)) :
    meanCurvatureVector (tipChart a b) 0 c =
      -(2 * a / b ^ 2) • EuclideanSpace.single (2 : Fin 3) (1 : ℝ) := by
  have hon : Orthonormal ℝ fun i => fderiv ℝ (tipChart a b) 0 (Module.Basis.finTwoProd ℝ i) := by
    rw [orthonormal_iff_ite]
    intro i j
    fin_cases i <;> fin_cases j <;> simp [tip_fd0, tip_fd1, EuclideanSpace.inner_single_right]
  have hperp : (e 2) ∈ (tangentSpace (tipChart a b) 0)ᗮ :=
    mem_orthogonal_of_prod (by simp [tip_fd0, EuclideanSpace.inner_single_right])
      (by simp [tip_fd1, EuclideanSpace.inner_single_right])
  rw [meanCurvatureVector_basis_indep _ _ c (Module.Basis.finTwoProd ℝ),
    meanCurvatureVector_eq_sum_of_orthonormal _ _ _ hon, Fin.sum_univ_two,
    secondFundamentalForm, secondFundamentalForm, Module.Basis.finTwoProd_zero,
    Module.Basis.finTwoProd_one, tip_dd0, tip_dd1,
    normalPart_eq_self (Submodule.smul_mem _ _ hperp), ← add_smul]
  congr 1
  ring

end RicciFlow.MeanCurvatureFlow.EllipsoidVertices
