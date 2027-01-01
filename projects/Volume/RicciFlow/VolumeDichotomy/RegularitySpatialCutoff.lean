/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.PotentialCutoffErrors

/-! # Pointwise spatial cutoff errors in the actual scaled shrinker metric -/
noncomputable section
open Set Filter DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow.Soliton
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [T2Space (TangentBundle I M)] [SigmaCompactSpace M] [ConnectedSpace M]
  {g : SmoothRiemannianMetric I M} {f : C^∞⟮I, M; ℝ⟯}

/-- The cutoff is placed on the uncentered canonical potential. -/
def regularitySpatialCutoff (hn : normalizedGradientRicciSoliton g f)
    (Q : ℝ) (χ : ℝ → ℝ) (R : ℝ) (s : ℝ) (y : M) : ℝ :=
  χ (scalarCanonicalPotential hn (s/Q) y/R)

/-- Exact squared-gradient and heat-residual formulas for the actual spatial
cutoff; neither a coordinate nor its second moment occurs. -/
theorem regularitySpatialCutoff_formulas (hn : normalizedGradientRicciSoliton g f)
    (hdim : Module.finrank ℝ E = 4) {Q s : ℝ} (hQ : 0 < Q) (hs : s < Q)
    {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) (R : ℝ) (y : M) :
    let F := scalarCanonicalPotential hn (s/Q)
    let G := localSignScaledMetric hn Q hQ s
    let v := regularitySpatialCutoff hn Q χ R
    normGradSqFun G (v s) y = (deriv χ (F y/R)/R)^2*normGradSqFun G F y ∧
      deriv (fun r => v r y) s-laplacian (LeviCivita G) G (v s) y =
        -(2/Q)*deriv χ (F y/R)/R-
          deriv (deriv χ) (F y/R)/R^2*normGradSqFun G F y := by
  intro F G v
  let p := potentialCutoffProfile χ 0 1 R
  have hp : ContDiff ℝ ∞ p := ((contDiff_const.mul contDiff_id).add contDiff_const).mul
    (hχ.comp (contDiff_id.div_const R))
  have hF := scalarCanonicalPotential_smooth hn (s/Q)
  have hv : v s = fun z => p (F z) := by
    funext z
    simp only [v,regularitySpatialCutoff,p,potentialCutoffProfile,zero_mul,zero_add,one_mul,F]
  have hp₁ (z : ℝ) : deriv p z = deriv χ (z/R)/R := by
    simpa only [p,zero_mul,mul_zero,zero_div,zero_add,one_mul] using
      potentialCutoffProfile_deriv hχ 0 1 R z
  have hp₂ (z : ℝ) : deriv (deriv p) z = deriv (deriv χ) (z/R)/R^2 := by
    simpa only [p,zero_mul,mul_zero,zero_div,zero_add,one_mul] using
      potentialCutoffProfile_second hχ 0 1 R z
  constructor
  · rw [hv]
    simp only [normGradSqFun_def,← gradient_eq_gradFun]
    rw [gradientFun_comp G ((hp.differentiable (by simp)) _) ((hF.mdifferentiable (by simp)) y)]
    simp only [map_smul,smul_apply,smul_eq_mul]
    rw [hp₁]
    ring
  · have ht := ((hχ.differentiable (by simp) (F y/R)).hasDerivAt).comp s
      ((scaledPotential_forced_heat hn hdim hQ hs y).div_const R)
    have hlap := laplacian_comp (LeviCivita G) G (hp.differentiable (by simp))
      (((contDiff_infty_iff_deriv.mp hp).2.differentiable (by simp)) (F y))
      (hF.mdifferentiable (by simp)) ((gradientFun_contMDiffAt G hF.contMDiffAt).mdifferentiableAt
        (by simp : ∞ ≠ 0))
    have htime : deriv (fun r => v r y) s =
        deriv χ (F y/R)*((laplacian (LeviCivita G) G F y-2/Q)/R) := ht.deriv
    rw [htime,hv,hlap,hp₁,hp₂]
    simp only [gradient_eq_gradFun,← normGradSqFun_def]
    ring

/-- Smoothness and the zero tail force both derivatives to vanish above the
cutoff support; equality at the endpoint need not be decided. -/
theorem spatial_cutoff_derivatives_zero {χ : ℝ → ℝ}
    (hzero : ∀ z ≥ (2 : ℝ), χ z = 0) {z : ℝ} (hz : 2 < z) :
    deriv χ z = 0 ∧ deriv (deriv χ) z = 0 := by
  have he : χ =ᶠ[𝓝 z] fun _ => 0 := (lt_mem_nhds hz).mono fun w hw => hzero w hw.le
  exact ⟨he.deriv_eq.trans (deriv_const _ _),
    he.deriv.deriv_eq.trans (by simp only [deriv_const',deriv_const])⟩

private theorem spatial_cutoff_scalar_bounds {Q R F d₁ d₂ e C : ℝ}
    (hQ : 0 < Q) (hR : 0 < R) (hC : 0 ≤ C) (he : 0 ≤ e)
    (heF : e ≤ F / Q) (hF : F ≤ 2 * R) (h₁ : |d₁| ≤ C) (h₂ : |d₂| ≤ C) :
    (d₁/R) ^ 2*e ≤ 2*C ^ 2/(Q*R) ∧
      |-(2/Q)*d₁/R-d₂/R ^ 2*e| ≤ 4*C/(Q*R) := by
  have he' : e ≤ 2*R/Q := heF.trans (div_le_div_of_nonneg_right hF hQ.le)
  have hab : |d₁/R| ≤ C/R := by
    rw [abs_div,abs_of_pos hR]
    exact div_le_div_of_nonneg_right h₁ hR.le
  have hs : (d₁/R) ^ 2 ≤ (C/R)^2 := by
    have hh := (sq_le_sq₀ (abs_nonneg (d₁/R)) (div_nonneg hC hR.le)).2 hab
    simpa only [sq_abs] using hh
  constructor
  · calc
      _ ≤ (C/R)^2*(2*R/Q) := mul_le_mul hs he' he (sq_nonneg _)
      _ = _ := by field_simp [hQ.ne',hR.ne']
  · calc
      _ ≤ |-(2/Q)*d₁/R|+|d₂/R ^ 2*e| := abs_sub _ _
      _ = (2/Q)*|d₁|/R+(|d₂|/R^2)*e := by
        simp only [abs_div,abs_mul,abs_neg,abs_of_pos hQ,abs_of_pos hR,
          abs_of_nonneg (sq_nonneg R),abs_of_nonneg he,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
      _ ≤ (2/Q)*C/R+(C/R^2)*(2*R/Q) := by
        apply add_le_add
        · gcongr
        · exact mul_le_mul (div_le_div_of_nonneg_right h₂ (sq_nonneg R)) he' he
            (div_nonneg hC (sq_nonneg R))
      _ = _ := by field_simp [hQ.ne',hR.ne']; ring

/-- On the actual scaled model, the cutoff has uniformly small squared gradient
and heat residual. Only the cutoff profile enters the constants; no moment of
an unbounded centered coordinate occurs. -/
theorem regularity_spatial_cutoff_bounds (hn : normalizedGradientRicciSoliton g f)
    (hdim : Module.finrank ℝ E = 4) {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ)
    {C : ℝ} (hC : 0 ≤ C) (hzero : ∀ z ≥ (2 : ℝ), χ z = 0)
    (hd : ∀ z, |deriv χ z| ≤ C ∧ |deriv (deriv χ) z| ≤ C)
    {Q R s : ℝ} (hQ : 0 < Q) (hR : 0 < R) (hs : s < Q) (y : M) :
    let G := localSignScaledMetric hn Q hQ s
    let v := regularitySpatialCutoff hn Q χ R
    normGradSqFun G (v s) y ≤ 2*C ^ 2/(Q*R) ∧
      |deriv (fun r => v r y) s-laplacian (LeviCivita G) G (v s) y| ≤ 4*C/(Q*R) := by
  intro G v
  have hf := scaledPotential_gradient_bounds hn hQ hs y
  obtain ⟨hg,ht⟩ := regularitySpatialCutoff_formulas hn hdim hQ hs hχ R y
  rw [hg,ht]
  by_cases hz : 2 < scalarCanonicalPotential hn (s/Q) y/R
  · obtain ⟨h₁,h₂⟩ := spatial_cutoff_derivatives_zero hzero hz
    simp only [h₁,h₂,zero_div,zero_pow (by decide : 2 ≠ 0),zero_mul,mul_zero,sub_zero,abs_zero]
    constructor <;> positivity
  · exact spatial_cutoff_scalar_bounds hQ hR hC hf.1 hf.2
      ((div_le_iff₀ hR).mp (le_of_not_gt hz)) (hd _).1 (hd _).2


/-- A single genuine smooth profile and one constant work for every scale,
time and radius in the original scaled shrinker. -/
theorem exists_regularity_spatial_cutoff (hn : normalizedGradientRicciSoliton g f)
    (hdim : Module.finrank ℝ E = 4) :
    ∃ (χ : ℝ → ℝ) (D : ℝ), ContDiff ℝ ∞ χ ∧ 0 < D ∧
      (∀ z, χ z ∈ Icc 0 1) ∧ (∀ z ≤ 1, χ z = 1) ∧ (∀ z ≥ 2, χ z = 0) ∧
      ∀ (Q R s : ℝ) (hQ : 0 < Q), 0 < R → s < Q → ∀ y : M,
        let G := localSignScaledMetric hn Q hQ s
        let v := regularitySpatialCutoff hn Q χ R
        normGradSqFun G (v s) y ≤ D/(Q*R) ∧
        |deriv (fun r => v r y) s-laplacian (LeviCivita G) G (v s) y| ≤ D/(Q*R) := by
  obtain ⟨χ,C,hχ,hC,hc,h1,h0,hd⟩ := exists_potential_cutoff_profile
  let D := 1+2*C ^ 2+4*C
  refine ⟨χ,D,hχ,by dsimp only [D]; positivity,hc,h1,h0,?_⟩
  intro Q R s hQ hR hs y G v
  obtain ⟨hgrad,hheat⟩ := regularity_spatial_cutoff_bounds hn hdim hχ hC h0 hd hQ hR hs y
  have hd1 : 2*C ^ 2 ≤ D := by dsimp only [D]; linarith
  have hd2 : 4*C ≤ D := by dsimp only [D]; nlinarith only [sq_nonneg C]
  exact ⟨hgrad.trans (div_le_div_of_nonneg_right hd1 (mul_pos hQ hR).le),
    hheat.trans (div_le_div_of_nonneg_right hd2 (mul_pos hQ hR).le)⟩

/-- Native product rule for a smooth time-dependent coordinate and the actual
spatial cutoff. The residual of the coordinate remains explicit. -/
theorem regularity_spatial_cutoff_product_residual
    (hn : normalizedGradientRicciSoliton g f) (hdim : Module.finrank ℝ E = 4)
    {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) {Q s : ℝ} (hQ : 0 < Q) (hs : s < Q)
    (R : ℝ) (Y : ℝ → M → ℝ) (y : M)
    (hY : ContMDiff I 𝓘(ℝ) ∞ (Y s))
    (htY : DifferentiableAt ℝ (fun r => Y r y) s) :
    let G := localSignScaledMetric hn Q hQ s
    let v := regularitySpatialCutoff hn Q χ R
    deriv (fun r => Y r y*v r y) s-
      laplacian (LeviCivita G) G (fun z => Y s z*v s z) y =
      v s y*(deriv (fun r => Y r y) s-laplacian (LeviCivita G) G (Y s) y)+
      Y s y*(deriv (fun r => v r y) s-laplacian (LeviCivita G) G (v s) y)-
      2*G.inner y (gradientFun G (Y s) y) (gradientFun G (v s) y) := by
  intro G v
  have hF := scalarCanonicalPotential_smooth hn (s/Q)
  have hv : ContMDiff I 𝓘(ℝ) ∞ (v s) :=
    hχ.contMDiff.comp (hF.div_const R)
  have ht := ((hχ.differentiable (by simp) _).hasDerivAt).comp s
    ((scaledPotential_forced_heat hn hdim hQ hs y).div_const R)
  have htv : DifferentiableAt ℝ (fun r => v r y) s := ht.differentiableAt
  have hy' := hY.mdifferentiable (by simp)
  have hv' := hv.mdifferentiable (by simp)
  have hgy := (gradientFun_contMDiffAt G (hY.contMDiffAt (x := y))).mdifferentiableAt (by simp)
  have hgv := (gradientFun_contMDiffAt G (hv.contMDiffAt (x := y))).mdifferentiableAt (by simp)
  have hlap := laplacian_mul (LeviCivita G) G hy' hv' hgy hgv
    ((hy' y).smul_section hgv) ((hv' y).smul_section hgy)
  have htime : deriv (fun r => Y r y*v r y) s =
      deriv (fun r => Y r y) s*v s y+Y s y*deriv (fun r => v r y) s := by
    have he : (fun r => Y r y*v r y) = ((fun r => Y r y)*(fun r => v r y)) := by
      funext r
      rfl
    rw [he]
    exact (htY.hasDerivAt.mul htv.hasDerivAt).deriv
  rw [htime,hlap]
  ring

/-- Cutting off a bounded smooth coordinate costs its value bound, not its
second moment. This pointwise estimate is ready to integrate against any
probability row once the coordinate's own residual and energy are controlled. -/
theorem regularity_spatial_cutoff_bounded_product
    (hn : normalizedGradientRicciSoliton g f) (hdim : Module.finrank ℝ E = 4)
    {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) {C : ℝ} (hC : 0 ≤ C)
    (hc : ∀ z, χ z ∈ Icc 0 1) (hzero : ∀ z ≥ (2 : ℝ), χ z = 0)
    (hd : ∀ z, |deriv χ z| ≤ C ∧ |deriv (deriv χ) z| ≤ C)
    {Q R s B : ℝ} (hQ : 0 < Q) (hR : 0 < R) (hs : s < Q)
    (Y : ℝ → M → ℝ) (y : M) (hY : ContMDiff I 𝓘(ℝ) ∞ (Y s))
    (htY : DifferentiableAt ℝ (fun r => Y r y) s) (hB : |Y s y| ≤ B) :
    let G := localSignScaledMetric hn Q hQ s
    let v := regularitySpatialCutoff hn Q χ R
    |deriv (fun r => Y r y*v r y) s-
      laplacian (LeviCivita G) G (fun z => Y s z*v s z) y| ≤
      |deriv (fun r => Y r y) s-laplacian (LeviCivita G) G (Y s) y|+
      B*(4*C/(Q*R))+2*Real.sqrt (normGradSqFun G (Y s) y)*Real.sqrt (2*C ^ 2/(Q*R)) := by
  intro G v
  rw [regularity_spatial_cutoff_product_residual hn hdim hχ hQ hs R Y y hY htY]
  obtain ⟨hg,hh⟩ := regularity_spatial_cutoff_bounds hn hdim hχ hC hzero hd hQ hR hs y
  have hv : |v s y| ≤ 1 := by
    change |χ (scalarCanonicalPotential hn (s/Q) y/R)| ≤ 1
    rw [abs_of_nonneg (hc _).1]
    exact (hc _).2
  have hcross := SmoothRiemannianMetric.abs_metric_inner_le_sqrt_metric_quadratic
    G y (gradientFun G (Y s) y) (gradientFun G (v s) y)
  have hg' : Real.sqrt (normGradSqFun G (v s) y) ≤ Real.sqrt (2*C ^ 2/(Q*R)) :=
    Real.sqrt_le_sqrt hg
  have hcross' : |G.inner y (gradientFun G (Y s) y) (gradientFun G (v s) y)| ≤
      Real.sqrt (normGradSqFun G (Y s) y)*Real.sqrt (2*C ^ 2/(Q*R)) := by
    change _ ≤ Real.sqrt (normGradSqFun G (Y s) y)*Real.sqrt (normGradSqFun G (v s) y)
      at hcross
    exact hcross.trans (mul_le_mul_of_nonneg_left hg' (Real.sqrt_nonneg _))
  have h₁ := mul_le_mul_of_nonneg_right hv
    (abs_nonneg (deriv (fun r => Y r y) s-laplacian (LeviCivita G) G (Y s) y))
  have h₂ := mul_le_mul hB hh (abs_nonneg _)
    ((abs_nonneg (Y s y)).trans hB)
  have htri :
      |v s y*(deriv (fun r => Y r y) s-laplacian (LeviCivita G) G (Y s) y)+
        Y s y*(deriv (fun r => v r y) s-laplacian (LeviCivita G) G (v s) y)-
        2*G.inner y (gradientFun G (Y s) y) (gradientFun G (v s) y)| ≤
      |v s y| *|deriv (fun r => Y r y) s-laplacian (LeviCivita G) G (Y s) y|+
        |Y s y| *|deriv (fun r => v r y) s-laplacian (LeviCivita G) G (v s) y|+
        2*|G.inner y (gradientFun G (Y s) y) (gradientFun G (v s) y)| := by
    exact (abs_sub _ _).trans ((add_le_add (abs_add_le _ _) (le_refl _)).trans_eq
      (by simp only [abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]))
  have hcross'' : |G.inner y (gradientFun G (Y s) y) (gradientFun G (v s) y)| ≤
      Real.sqrt (normGradSqFun G (Y s) y)*Real.sqrt (2*C ^ 2/(Q*R)) := by
    have hc' : |G.inner y (gradientFun G (Y s) y) (gradientFun G (v s) y)| ≤
        Real.sqrt (normGradSqFun G (Y s) y)*Real.sqrt (normGradSqFun G (v s) y) := by
      simpa only [normGradSqFun_def,← gradient_eq_gradFun] using hcross
    exact hc'.trans (mul_le_mul_of_nonneg_left hg' (Real.sqrt_nonneg _))
  nlinarith only [htri,h₁,h₂,hcross'']



omit [I.Boundaryless] [T2Space M] [T2Space (TangentBundle I M)]
  [SigmaCompactSpace M] [ConnectedSpace M] in
/-- The squared-gradient identity is the native metric product rule. -/
theorem regularity_gradient_product_identity (G : SmoothRiemannianMetric I M)
    (Y V : M → ℝ) (y : M) (hY : MDifferentiableAt I 𝓘(ℝ) Y y)
    (hV : MDifferentiableAt I 𝓘(ℝ) V y) :
    normGradSqFun G (fun z => Y z*V z) y =
      (V y)^2*normGradSqFun G Y y+(Y y)^2*normGradSqFun G V y+
        2*Y y*V y*G.inner y (gradientFun G Y y) (gradientFun G V y) := by
  simp only [normGradSqFun_def,← gradient_eq_gradFun]
  rw [gradientFun_mul G hY hV]
  simp only [map_add,map_smul,_root_.add_apply,_root_.smul_apply,smul_eq_mul]
  rw [G.symm y (gradientFun G V y) (gradientFun G Y y)]
  ring

omit [I.Boundaryless] [T2Space M] [T2Space (TangentBundle I M)]
  [SigmaCompactSpace M] [ConnectedSpace M] in
/-- The gradient Gram error of a bounded coordinate times a unit-interval cutoff
is controlled by lost uncut energy and the cutoff energy. The value cost is the
constant B² rather than a second moment of the coordinate. -/
theorem regularity_bounded_product_gradient_gram_error (G : SmoothRiemannianMetric I M)
    (Y V : M → ℝ) (y : M) (hY : MDifferentiableAt I 𝓘(ℝ) Y y)
    (hV : MDifferentiableAt I 𝓘(ℝ) V y) (hunit : V y ∈ Icc 0 1)
    {B δ : ℝ} (hB : |Y y| ≤ B) (hδ : 0 < δ) :
    |normGradSqFun G (fun z => Y z*V z) y-normGradSqFun G Y y| ≤
      (1-(V y)^2+δ)*normGradSqFun G Y y+
        B^2*(1+δ⁻¹)*normGradSqFun G V y := by
  let E := normGradSqFun G Y y
  let F := normGradSqFun G V y
  let c := G.inner y (gradientFun G Y y) (gradientFun G V y)
  have hE : 0 ≤ E := normGradSqFun_nonneg G Y y
  have hF : 0 ≤ F := normGradSqFun_nonneg G V y
  have hB₀ : 0 ≤ B := (abs_nonneg _).trans hB
  have hV₀ : 0 ≤ V y := hunit.1
  have hVle : V y ≤ 1 := hunit.2
  have hV₁ : (V y)^2 ≤ 1 := by nlinarith only [hunit.1,hunit.2]
  have hY₂ : (Y y)^2 ≤ B^2 := by
    have hh := (sq_le_sq₀ (abs_nonneg (Y y)) hB₀).2 hB
    simpa only [sq_abs] using hh
  have hc : |c| ≤ Real.sqrt E*Real.sqrt F := by
    simpa only [c,E,F,normGradSqFun_def,← gradient_eq_gradFun] using
      SmoothRiemannianMetric.abs_metric_inner_le_sqrt_metric_quadratic
        G y (gradientFun G Y y) (gradientFun G V y)
  have hcross : |2*Y y*V y*c| ≤ 2*B*Real.sqrt E*Real.sqrt F := by
    rw [abs_mul,abs_mul,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2),abs_of_nonneg hunit.1]
    calc
      _ ≤ 2*B*1*(Real.sqrt E*Real.sqrt F) := by gcongr
      _ = _ := by ring
  have hyoung : 2*B*Real.sqrt E*Real.sqrt F ≤ δ*E+(B^2/δ)*F := by
    have hz := sq_nonneg (δ*Real.sqrt E-B*Real.sqrt F)
    rw [sub_sq,mul_pow,mul_pow,Real.sq_sqrt hE,Real.sq_sqrt hF] at hz
    have hrhs : δ*E+(B^2/δ)*F = (δ^2*E+B^2*F)/δ := by
      field_simp [hδ.ne']
    rw [hrhs]
    apply (le_div_iff₀ hδ).2
    nlinarith only [hz]
  have hmain : |(V y)^2*E-E| = (1-(V y)^2)*E := by
    rw [abs_of_nonpos (by nlinarith only [mul_le_mul_of_nonneg_right hV₁ hE])]
    ring
  have htri : |(V y)^2*E+(Y y)^2*F+2*Y y*V y*c-E| ≤
      |(V y)^2*E-E|+|(Y y)^2*F|+|2*Y y*V y*c| := by
    have hh := (abs_add_le ((V y)^2*E-E+(Y y)^2*F) (2*Y y*V y*c)).trans
      (add_le_add (abs_add_le ((V y)^2*E-E) ((Y y)^2*F)) (le_refl _))
    calc
      _ = |((V y)^2*E-E+(Y y)^2*F)+2*Y y*V y*c| := by congr 1; ring
      _ ≤ _ := hh
  rw [hmain,abs_of_nonneg (mul_nonneg (sq_nonneg _) hF)] at htri
  rw [regularity_gradient_product_identity G Y V y hY hV]
  change |(V y)^2*E+(Y y)^2*F+2*Y y*V y*c-E| ≤ _
  have hval := mul_le_mul_of_nonneg_right hY₂ hF
  have hrhs : (1-(V y)^2+δ)*E+B^2*(1+δ⁻¹)*F =
      (1-(V y)^2)*E+B^2*F+(δ*E+(B^2/δ)*F) := by
    simp only [div_eq_mul_inv]
    ring
  rw [hrhs]
  linarith only [htri,hval,hcross,hyoung]

end RicciFlow.VolumeDichotomy
