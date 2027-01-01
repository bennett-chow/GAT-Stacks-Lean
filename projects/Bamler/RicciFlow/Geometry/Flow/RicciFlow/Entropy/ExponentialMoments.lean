/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.Entropy.DifferentialBracket
import RicciFlow.Analysis.Integration.SmoothParameterDerivative

/-!
# Exponential moments from the differential Perelman inequality

Weighted integration by parts on a compact slice supplies the analytic
estimate in Bamler III `Prop_int_ealphaf`. The scalar-curvature parameter is
an actual lower bound, preserving the sign in the proposition's conclusion.
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.DivergenceTheorem
open scoped Manifold ContDiff

namespace DifferentialGeometry.PDE.RicciFlow.Entropy

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [I.Boundaryless]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

omit [T2Space M] [CompactSpace M] [I.Boundaryless] in
/-- The spatial derivative of the exponentially tilted canonical density.
This pointwise identity requires no compactness or boundary hypothesis. -/
theorem gradient_density_exp_potential
    (g : SmoothRiemannianMetric I M) (n : ℕ) {τ : ℝ} (hτ : 0 < τ)
    {u : M → ℝ} (hu : ContMDiff I 𝓘(ℝ) ∞ u) (hpos : ∀ x, 0 < u x) (α : ℝ) (x : M) :
    let f := perelmanPotential n τ u
    gradientFun g (fun y => u y * Real.exp (α * f y)) x =
      ((α - 1) * (u x * Real.exp (α * f x))) • gradientFun g f x := by
  let f := perelmanPotential n τ u
  have hf := perelmanPotential_contMDiff n hτ hu hpos
  have he : ContMDiff I 𝓘(ℝ) ∞ (fun y => Real.exp (α * f y)) :=
    Real.contDiff_exp.contMDiff.comp (contMDiff_const.mul hf)
  have hdu : gradientFun g u x = -u x • gradientFun g f x := by
    have hden : perelmanDensity n τ f = u := density_potential n u hτ hpos
    simpa only [hden] using density_grad g n τ f x
  have hd : HasDerivAt (fun z : ℝ => Real.exp (α * z))
      (Real.exp (α * f x) * α) (f x) := by
    simpa only [id_eq, mul_one] using ((hasDerivAt_id (f x)).const_mul α).exp
  dsimp only
  rw [gradientFun_mul g (hu.mdifferentiableAt (by simp)) (he.mdifferentiableAt (by simp)),
    gradientFun_comp g hd.differentiableAt (hf.mdifferentiableAt (by simp)), hd.deriv, hdu]
  simp only [smul_smul, ← add_smul]
  congr 1
  ring

/-- The canonical density times an exponential of its potential has the
exact weighted trace identity, for every real exponential parameter. -/
theorem integral_density_exp_laplacian_potential
    (g : SmoothRiemannianMetric I M) (n : ℕ) {τ : ℝ} (hτ : 0 < τ)
    {u : M → ℝ} (hu : ContMDiff I 𝓘(ℝ) ∞ u) (hpos : ∀ x, 0 < u x) (α : ℝ) :
    let f := perelmanPotential n τ u
    (∫ x, u x * Real.exp (α * f x) * laplacian (LeviCivita g) g f x
      ∂riemannianVolumeMeasure (I := I) (M := M) g) =
    (1 - α) * ∫ x, u x * Real.exp (α * f x) * normGradSqFun g f x
      ∂riemannianVolumeMeasure (I := I) (M := M) g := by
  let f := perelmanPotential n τ u
  let w := fun x => u x * Real.exp (α * f x)
  have hf := perelmanPotential_contMDiff n hτ hu hpos
  have he : ContMDiff I 𝓘(ℝ) ∞ (fun x => Real.exp (α * f x)) :=
    Real.contDiff_exp.contMDiff.comp (contMDiff_const.mul hf)
  have hw : ContMDiff I 𝓘(ℝ) ∞ w := hu.mul he
  have hdw (x : M) : gradientFun g w x = ((α - 1) * w x) • gradientFun g f x :=
    gradient_density_exp_potential g n hτ hu hpos α x
  have hgreen := green_first_integral_inner_grad_eq_neg_integral_smul_laplacian
    g hw hf (HasCompactSupport.of_compactSpace _)
  have hinner (x : M) :
      g.inner x (gradientFun g w x) (gradientFun g f x) =
        (α - 1) * (w x * normGradSqFun g f x) := by
    rw [hdw]
    simp only [map_smul, smul_apply, smul_eq_mul]
    change ((α - 1) * w x) * normGradSqFun g f x =
      (α - 1) * (w x * normGradSqFun g f x)
    ring
  change (∫ x, g.inner x (gradientFun g w x) (gradientFun g f x)
    ∂riemannianVolumeMeasure (I := I) (M := M) g) = _ at hgreen
  simp_rw [hinner] at hgreen
  rw [integral_const_mul] at hgreen
  have hh : (α - 1) * (∫ x, w x * normGradSqFun g f x
      ∂riemannianVolumeMeasure (I := I) (M := M) g) =
      -(∫ x, w x * laplacian (LeviCivita g) g f x
        ∂riemannianVolumeMeasure (I := I) (M := M) g) := by
    simpa only [f, laplacian_levi_eq g hf] using hgreen
  dsimp only [f, w] at hh ⊢
  linarith only [hh]

/-- A nonpositive Perelman bracket bounds the first exponentially weighted
potential moment. The coefficient uses the actual scalar-curvature lower bound. -/
theorem integral_density_exp_mul_potential_le
    (g : SmoothRiemannianMetric I M) {τ α Rmin : ℝ} (hτ : 0 < τ)
    {u : M → ℝ} (hu : ContMDiff I 𝓘(ℝ) ∞ u) (hpos : ∀ x, 0 < u x)
    (hα : α ≤ 1 / 2) (hR : ∀ x, Rmin ≤ metricScalarAt g x)
    (hv : ∀ x, perelmanDifferentialBracket g τ
      (perelmanPotential (Module.finrank ℝ E) τ u) x ≤ 0) :
    let f := perelmanPotential (Module.finrank ℝ E) τ u
    (∫ x, u x * Real.exp (α * f x) * f x
      ∂riemannianVolumeMeasure (I := I) (M := M) g) ≤
      ((Module.finrank ℝ E : ℝ) - τ * Rmin) *
        ∫ x, u x * Real.exp (α * f x)
          ∂riemannianVolumeMeasure (I := I) (M := M) g := by
  let μ := riemannianVolumeMeasure (I := I) (M := M) g
  let : IsFiniteMeasure μ := riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace g
  let f := perelmanPotential (Module.finrank ℝ E) τ u
  let w := fun x => u x * Real.exp (α * f x)
  let L := laplacian (LeviCivita g) g f
  let q := normGradSqFun g f
  let C := (Module.finrank ℝ E : ℝ) - τ * Rmin
  have hf := perelmanPotential_contMDiff (Module.finrank ℝ E) hτ hu hpos
  have hw : Continuous w := hu.continuous.mul
    (Real.continuous_exp.comp (continuous_const.mul hf.continuous))
  have hL : Continuous L := (contMDiff_laplacian_leviCivita g hf).continuous
  have hq : Continuous q := (normGradSqFun_contMDiff g hf).continuous
  have hi {v : M → ℝ} (hv : Continuous v) : Integrable v μ :=
    hv.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hwpos (x : M) : 0 ≤ w x := (mul_pos (hpos x) (Real.exp_pos _)).le
  have hpoint (x : M) : w x * f x ≤ C * w x + τ * (w x * q x - 2 * (w x * L x)) := by
    have hbound : f x ≤ C + τ * (q x - 2 * L x) := by
      have hb := hv x
      dsimp only [perelmanDifferentialBracket] at hb
      have hr := mul_le_mul_of_nonneg_left (hR x) hτ.le
      dsimp only [C, f, q, L]
      nlinarith only [hb, hr]
    have hh := mul_le_mul_of_nonneg_left hbound (hwpos x)
    nlinarith only [hh]
  have hint := integral_mono (hi (hw.mul hf.continuous))
    (hi ((continuous_const.mul hw).add
      (continuous_const.mul ((hw.mul hq).sub (continuous_const.mul (hw.mul hL)))))) hpoint
  change (∫ x, w x * f x ∂μ) ≤
    ∫ x, C * w x + τ * (w x * q x - 2 * (w x * L x)) ∂μ at hint
  erw [integral_add ((hi hw).const_mul C)
      (((hi (hw.mul hq)).sub ((hi (hw.mul hL)).const_mul 2)).const_mul τ),
    integral_const_mul, integral_const_mul,
    integral_sub (hi (hw.mul hq)) ((hi (hw.mul hL)).const_mul 2), integral_const_mul] at hint
  have htrace := integral_density_exp_laplacian_potential g (Module.finrank ℝ E) hτ hu hpos α
  change (∫ x, w x * L x ∂μ) = (1 - α) * ∫ x, w x * q x ∂μ at htrace
  simp only [Pi.mul_apply] at hint
  rw [htrace] at hint
  have hQ : 0 ≤ ∫ x, w x * q x ∂μ := integral_nonneg fun x =>
    mul_nonneg (hwpos x) (metric_inner_self_nonneg g x (gradientFun g f x))
  have hsign := mul_nonpos_of_nonpos_of_nonneg
    (show 2 * α - 1 ≤ 0 by linarith only [hα]) hQ
  have hsign' := mul_nonpos_of_nonneg_of_nonpos hτ.le hsign
  change (∫ x, w x * f x ∂μ) ≤ C * ∫ x, w x ∂μ
  nlinarith only [hint, hsign']

/-- A probability density with nonpositive Perelman bracket has the sharp
exponential-potential bound for every exponent in `[0, 1/2]`. -/
theorem integral_density_exp_potential_le
    (g : SmoothRiemannianMetric I M) {τ α Rmin : ℝ} (hτ : 0 < τ)
    {u : M → ℝ} (hu : ContMDiff I 𝓘(ℝ) ∞ u) (hpos : ∀ x, 0 < u x)
    (hmass : (∫ x, u x ∂riemannianVolumeMeasure (I := I) (M := M) g) = 1)
    (hα : α ∈ Icc (0 : ℝ) (1 / 2)) (hR : ∀ x, Rmin ≤ metricScalarAt g x)
    (hv : ∀ x, perelmanDifferentialBracket g τ
      (perelmanPotential (Module.finrank ℝ E) τ u) x ≤ 0) :
    (∫ x, u x * Real.exp (α * perelmanPotential (Module.finrank ℝ E) τ u x)
      ∂riemannianVolumeMeasure (I := I) (M := M) g) ≤
      Real.exp (((Module.finrank ℝ E : ℝ) - τ * Rmin) * α) := by
  let μ := riemannianVolumeMeasure (I := I) (M := M) g
  let : IsFiniteMeasure μ := riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace g
  let f := perelmanPotential (Module.finrank ℝ E) τ u
  let F := fun β : ℝ => ∫ x, u x * Real.exp (β * f x) ∂μ
  let C := (Module.finrank ℝ E : ℝ) - τ * Rmin
  have hf := perelmanPotential_contMDiff (Module.finrank ℝ E) hτ hu hpos
  have hk : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) ∞
      (fun p : ℝ × M => u p.2 * Real.exp (p.1 * f p.2)) :=
    (hu.comp contMDiff_snd).mul (Real.contDiff_exp.contMDiff.comp
      (contMDiff_fst.mul (hf.comp contMDiff_snd)))
  have hd (β : ℝ) : HasDerivAt F
      (∫ x, u x * Real.exp (β * f x) * f x ∂μ) β := by
    have hh := DifferentialGeometry.Analysis.hasDerivAt_integral_of_contMDiffOn μ
      isOpen_univ (fun p : ℝ × M => u p.2 * Real.exp (p.1 * f p.2))
      hk.contMDiffOn (mem_univ β)
    apply hh.congr_deriv
    apply integral_congr_ae
    filter_upwards with x
    have he := (((hasDerivAt_id β).mul_const (f x)).exp).const_mul (u x)
    simpa only [id_eq, one_mul, mul_assoc] using he.deriv
  have hdiff : Differentiable ℝ F := fun β => (hd β).differentiableAt
  have hc : Continuous F := hdiff.continuous
  have hdE (β : ℝ) : HasDerivAt (fun γ => Real.exp (-C * γ) * F γ)
      (Real.exp (-C * β) *
        ((∫ x, u x * Real.exp (β * f x) * f x ∂μ) - C * F β)) β := by
    have hh := (((hasDerivAt_id β).const_mul (-C)).exp).mul (hd β)
    dsimp only [id_eq, Pi.mul_apply] at hh
    apply hh.congr_deriv
    ring
  have hanti : AntitoneOn (fun β => Real.exp (-C * β) * F β) (Icc 0 α) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _)
      (((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul hc).continuousOn)
    · intro β _
      exact (hdE β).hasDerivWithinAt
    · intro β hβ
      have hβ' : β ∈ Icc 0 α := interior_subset hβ
      have hb := integral_density_exp_mul_potential_le g hτ hu hpos
        (hβ'.2.trans hα.2) hR hv
      exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (sub_nonpos.mpr hb)
  have hb := hanti ⟨le_rfl, hα.1⟩ ⟨hα.1, le_rfl⟩ hα.1
  have hzero : F 0 = 1 := by simpa only [F, zero_mul, Real.exp_zero, mul_one] using hmass
  dsimp only at hb
  rw [mul_zero, Real.exp_zero, one_mul, hzero] at hb
  have he := mul_le_mul_of_nonneg_left hb (Real.exp_pos (C * α)).le
  have hcancel : Real.exp (C * α) * Real.exp (-C * α) = 1 := by
    rw [← Real.exp_add]
    convert Real.exp_zero using 2
    ring
  simpa only [← mul_assoc, hcancel, one_mul, mul_one] using he

end DifferentialGeometry.PDE.RicciFlow.Entropy
