/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.RegularitySpatialCutoff

/-! # Uniform native error domination for bounded spatial cutoff products -/
noncomputable section
open Set Filter DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.PDE.RicciFlow.Soliton
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [T2Space (TangentBundle I M)] [SigmaCompactSpace M] [ConnectedSpace M]
  {g : SmoothRiemannianMetric I M} {f : C^∞⟮I, M; ℝ⟯}

/-- The actual heat-plus-unit-Gram error has a radius-independent integrable
majorant after bounded value truncation. Its only coordinate-dependent term is
first gradient energy, besides the original native error. -/
theorem regularitySpatialCutoff_native_error_bound
    (hn : normalizedGradientRicciSoliton g f) (hdim : Module.finrank ℝ E = 4)
    {Q R s C B : ℝ} (hQ : 0 < Q) (hR : 1 ≤ R) (hs : s < Q)
    {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) (hC : 0 ≤ C)
    (hunit : ∀ z, χ z ∈ Icc (0 : ℝ) 1) (hzero : ∀ z ≥ (2 : ℝ), χ z = 0)
    (hd : ∀ z, |deriv χ z| ≤ C ∧ |deriv (deriv χ) z| ≤ C)
    (Y : ℝ → M → ℝ) (y : M) (hY : ContMDiff I 𝓘(ℝ) ∞ (Y s))
    (ht : DifferentiableAt ℝ (fun t => Y t y) s) (hB : |Y s y| ≤ B)
    {J : Set ℝ} (hJ : UniqueDiffWithinAt ℝ J s) :
    let G := localSignScaledMetric hn Q hQ s
    let v := regularitySpatialCutoff hn Q χ R
    |derivWithin (fun t => Y t y*v t y) J s-
      laplacian (LeviCivita G) G (fun z => Y s z*v s z) y|+
      |normGradSqFun G (fun z => Y s z*v s z) y-1| ≤
      |derivWithin (fun t => Y t y) J s-laplacian (LeviCivita G) G (Y s) y|+
        |normGradSqFun G (Y s) y-1|+3*normGradSqFun G (Y s) y+
          4*B*C/Q+2*C ^ 2/Q+4*B ^ 2*C ^ 2/Q := by
  intro G v
  have hRpos : 0 < R := lt_of_lt_of_le zero_lt_one hR
  have hBpos : 0 ≤ B := (abs_nonneg _).trans hB
  have hF := scalarCanonicalPotential_smooth hn (s/Q)
  have hv : ContMDiff I 𝓘(ℝ) ∞ (v s) := hχ.contMDiff.comp (hF.div_const R)
  have hvt := hχ.differentiable (by simp) _ |>.comp s
    (((scaledPotential_forced_heat hn hdim hQ hs y).differentiableAt).div_const R)
  have htp : DifferentiableAt ℝ (fun t => Y t y*v t y) s := ht.mul hvt
  rw [htp.hasDerivAt.hasDerivWithinAt.derivWithin hJ,
    ht.hasDerivAt.hasDerivWithinAt.derivWithin hJ]
  have hr := regularity_spatial_cutoff_bounded_product hn hdim hχ hC hunit hzero hd
    hQ hRpos hs Y y hY ht hB
  have hg := regularity_bounded_product_gradient_gram_error G (Y s) (v s) y
    (hY.mdifferentiable (by simp) y) (hv.mdifferentiable (by simp) y) (hunit _) hB
    (by norm_num : (0 : ℝ) < 1)
  obtain ⟨hvg, _⟩ := regularity_spatial_cutoff_bounds hn hdim hχ hC hzero hd hQ hRpos hs y
  let e := normGradSqFun G (Y s) y
  have he : 0 ≤ e := normGradSqFun_nonneg G (Y s) y
  have hden : Q ≤ Q*R := by nlinarith
  have hsmall : 2*C ^ 2/(Q*R) ≤ 2*C ^ 2/Q :=
    div_le_div_of_nonneg_left (by positivity) hQ hden
  have hsmall' : 4*C/(Q*R) ≤ 4*C/Q :=
    div_le_div_of_nonneg_left (by positivity) hQ hden
  have hyoung : 2*Real.sqrt e*Real.sqrt (2*C ^ 2/(Q*R)) ≤ e+2*C ^ 2/Q := by
    have hz := sq_nonneg (Real.sqrt e-Real.sqrt (2*C ^ 2/(Q*R)))
    rw [sub_sq,Real.sq_sqrt he,Real.sq_sqrt (by positivity)] at hz
    linarith only [hz,hsmall]
  have hgram : |normGradSqFun G (fun z => Y s z*v s z) y-1| ≤
      |e-1|+2*e+4*B ^ 2*C ^ 2/Q := by
    have htri := abs_add_le (normGradSqFun G (fun z => Y s z*v s z) y-e) (e-1)
    have hb := mul_le_mul_of_nonneg_left (hvg.trans hsmall) (sq_nonneg B)
    have hve : 0 ≤ (v s y)^2*e := mul_nonneg (sq_nonneg _) he
    norm_num only [inv_one] at hg
    have htri' : |normGradSqFun G (fun z => Y s z*v s z) y-1| ≤
        |normGradSqFun G (fun z => Y s z*v s z) y-e|+|e-1| := by
      simpa only [sub_add_sub_cancel] using htri
    dsimp only [e] at htri' hb hve ⊢
    simp only [div_eq_mul_inv] at hb ⊢
    nlinarith only [htri',hg,hb,hve]
  have hbr := mul_le_mul_of_nonneg_left hsmall' hBpos
  change _ ≤ _ at hr
  dsimp only [e] at hyoung hgram
  have hsum := add_le_add hr hgram
  simp only [div_eq_mul_inv] at hsum hyoung hbr ⊢
  nlinarith only [hsum,hyoung,hbr]

end RicciFlow.VolumeDichotomy
