import IndexTheory.Index.IntegratedConvexification
import IndexTheory.Index.WeightedGradientEstimate
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 256
namespace IndexTheory.Index.SmoothTestCarleman
open Set Filter MeasureTheory WeightedDivergence WeightedDivergenceEnergy ExponentialPrincipal
  ConvexifiedWeightEnergy FiniteGradientConvexification IntegratedConvexification
  WeightedGradientEstimate
open scoped ContDiff Topology BigOperators InnerProductSpace
variable {d : ℕ} {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
local notation "E" => EuclideanSpace ℝ (Fin d)

private theorem weighted_inner_young (a : E → ℝ) (ha : ∀ x, 0 ≤ a x)
    (u v : E → F) (hi : Integrable (fun x => a x*⟪u x,v x⟫_ℝ) volume)
    (hu : Integrable (fun x => a x^2*‖u x‖^2) volume)
    (hv : Integrable (fun x => ‖v x‖^2) volume) (t : ℝ) (ht : 0 ≤ t) :
    t*|∫ x, a x*⟪u x,v x⟫_ℝ| ≤
      (1/2:ℝ)*(∫ x, ‖v x‖^2) + (t^2/2)*(∫ x, a x^2*‖u x‖^2) := by
  have hp (x : E) : t*|a x*⟪u x,v x⟫_ℝ| ≤
      (1/2:ℝ)*‖v x‖^2+(t^2/2)*(a x^2*‖u x‖^2) := by
    rw [abs_mul,abs_of_nonneg (ha x)]
    have hc := mul_le_mul_of_nonneg_left (abs_real_inner_le_norm (u x) (v x))
      (mul_nonneg ht (ha x))
    nlinarith only [hc,sq_nonneg (‖v x‖-t*a x*‖u x‖)]
  have hmono := integral_mono (hi.abs.const_mul t)
    ((hv.const_mul (1/2:ℝ)).add (hu.const_mul (t^2/2))) hp
  simp only [Pi.add_apply] at hmono
  rw [integral_const_mul,integral_add (hv.const_mul (1/2:ℝ)) (hu.const_mul (t^2/2)),
    integral_const_mul,integral_const_mul] at hmono
  exact (mul_le_mul_of_nonneg_left abs_integral_le_integral_abs ht).trans hmono

omit [InnerProductSpace ℝ F] in
private theorem weighted_mass_integrable (f : E → ℝ) (hf : Continuous f)
    (lam : ℝ) (n : ℕ) (w : E → F) (hw : Continuous w) (hwc : HasCompactSupport w) :
    Integrable (fun x => Real.exp (lam*f x)^n*‖w x‖^2) volume := by
  have hc : Continuous (fun x => Real.exp (lam*f x)^n*‖w x‖^2) := by fun_prop
  apply hc.integrable_of_hasCompactSupport
  apply hwc.mono
  intro x hx hwx
  apply hx
  simp only [hwx,norm_zero,zero_pow (by norm_num : (2:ℕ) ≠ 0),mul_zero]

private theorem weighted_gradient_integrable (e : Fin d → E)
    (f : E → ℝ) (hf : Continuous f) (lam : ℝ)
    (w : E → F) (hw : ContDiff ℝ ∞ w) (hwc : HasCompactSupport w) :
    Integrable (fun x => Real.exp (lam*f x)*∑ i, ‖fderiv ℝ w x (e i)‖^2) volume := by
  have hh (i : Fin d) : Integrable (fun x => Real.exp (lam*f x)*‖fderiv ℝ w x (e i)‖^2) volume := by
    simpa only [pow_one] using weighted_mass_integrable f hf lam 1
      (fun x => fderiv ℝ w x (e i))
      ((hw.continuous_fderiv (by simp)).clm_apply continuous_const) (hwc.fderiv_apply ℝ (e i))
  simpa only [Finset.mul_sum] using integrable_finsetSum Finset.univ (fun i _ => hh i)

private theorem reciprocal_bounds {S : Set E} (hS : IsCompact S)
    (f : E → ℝ) (hf : Continuous f) (lam : ℝ) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ x ∈ S, 1 ≤ B*Real.exp (lam*f x) := by
  have hc : Continuous (fun x => Real.exp (-(lam*f x))) := by fun_prop
  obtain ⟨K,hK⟩ := hS.exists_bound_of_continuousOn hc.continuousOn
  refine ⟨max 1 K,le_max_left _ _,?_⟩
  intro x hx
  have hb : Real.exp (-(lam*f x)) ≤ max 1 K := by
    have hh := hK x hx
    simpa only [Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)] using hh.trans (le_max_right 1 K)
  have hh := mul_le_mul_of_nonneg_right hb (Real.exp_pos (lam*f x)).le
  rw [Real.exp_neg,inv_mul_cancel₀ (ne_of_gt (Real.exp_pos _))] at hh
  exact hh

private theorem weight_comparisons (B a : ℝ) (hB : 1 ≤ B) (ha : 0 ≤ a) (hBa : 1 ≤ B*a) :
    1 ≤ B^3*a^3 ∧ a ≤ B^2*a^3 ∧ a^2 ≤ B*a^3 := by
  have hb : 0 ≤ B := zero_le_one.trans hB
  have hsq := mul_le_mul hBa hBa (by norm_num) (mul_nonneg hb ha)
  have hcube := mul_le_mul hsq hBa (by norm_num) (by positivity : 0 ≤ (B*a)*(B*a))
  have ha1 := mul_le_mul_of_nonneg_right hsq ha
  have ha2 := mul_le_mul_of_nonneg_right hBa (sq_nonneg a)
  constructor
  · nlinarith only [hcube]
  constructor <;> nlinarith only [ha1,ha2]

private theorem gradient_substitution (N Sn D V1 V2 V3 J Cg Cm H C ell m lam τ k : ℝ)
    (hτ : 0 ≤ τ) (hlam : 0 ≤ lam) (hk : 0 ≤ k) (hV3 : 0 ≤ V3)
    (hkell : k*ell=2*Cg) (hlarge : k*H ≤ m^2*lam)
    (hp : Sn+2*m^2*τ^3*lam^4*V3-Cg*τ*lam*D-Cm*τ*lam^5*V1 ≤ N)
    (hg : (ell/2)*D ≤ J+τ^2*lam^2*H*V3+C*lam^2*V1)
    (hy : (k*τ*lam)*J ≤ Sn/2+((k*τ*lam)^2/2)*V2) :
    Sn/2 + (m^2*lam^4)*τ^3*V3 - (k^2*lam^2/2)*τ^2*V2 -
      (Cm*lam^5+k*C*lam^3)*τ*V1 ≤ N := by
  have hs := mul_le_mul_of_nonneg_left hg (by positivity : 0 ≤ k*τ*lam)
  have hb := mul_le_mul_of_nonneg_right hlarge (by positivity : 0 ≤ τ^3*lam^3*V3)
  have he : (k*τ*lam)*((ell/2)*D) = Cg*τ*lam*D := by
    calc
      _ = (k*ell)*(τ*lam*D/2) := by ring
      _ = _ := by rw [hkell]; ring
  rw [he] at hs
  nlinarith only [hp,hs,hy,hb]

private theorem residual_absorption (N Sn V1 V2 V3 a b B alpha τ : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hV3 : 0 ≤ V3) (hτ : 1 ≤ τ)
    (hV1 : V1 ≤ B^2*V3) (hV2 : V2 ≤ B*V3)
    (hlarge : 2*(a*B+b*B^2) ≤ alpha*τ)
    (hp : Sn/2+alpha*τ^3*V3-a*τ^2*V2-b*τ*V1 ≤ N) :
    Sn/2+(alpha/2)*τ^3*V3 ≤ N := by
  have ht : 0 ≤ τ := zero_le_one.trans hτ
  have h1 := mul_le_mul_of_nonneg_left hV1 (mul_nonneg hb ht)
  have h2 := mul_le_mul_of_nonneg_left hV2 (mul_nonneg ha (sq_nonneg τ))
  have htt : τ ≤ τ^2 := by nlinarith
  have h3 := mul_le_mul_of_nonneg_right htt (by positivity : 0 ≤ b*B^2*V3)
  have h4 := mul_le_mul_of_nonneg_right hlarge (by positivity : 0 ≤ τ^2*V3)
  nlinarith only [hp,h1,h2,h3,h4]

private theorem gradient_recovery (Sn D V1 V2 V3 J ell H C lam τ B : ℝ)
    (hτ : 1 ≤ τ) (hC : 0 ≤ C) (hV3 : 0 ≤ V3) (hB : 0 ≤ B)
    (hV1 : V1 ≤ B^2*V3) (hV2 : V2 ≤ B*V3)
    (hg : (ell/2)*D ≤ J+τ^2*lam^2*H*V3+C*lam^2*V1)
    (hy : τ*J ≤ Sn/2+(τ^2/2)*V2) :
    (ell/2)*(τ*D) ≤ Sn/2+(B/2+lam^2*H+C*lam^2*B^2)*(τ^3*V3) := by
  have ht : 0 ≤ τ := zero_le_one.trans hτ
  have hs := mul_le_mul_of_nonneg_left hg ht
  have h1 := mul_le_mul_of_nonneg_left hV1 (by positivity : 0 ≤ τ*C*lam^2)
  have h2 := mul_le_mul_of_nonneg_left hV2 (by positivity : 0 ≤ τ^2/2)
  have htt : τ ≤ τ^3 := by nlinarith [sq_nonneg (τ-1)]
  have htt2 : τ^2 ≤ τ^3 := by nlinarith
  have h3 := mul_le_mul_of_nonneg_right htt (by positivity : 0 ≤ C*lam^2*B^2*V3)
  have h4 := mul_le_mul_of_nonneg_right htt2 (by positivity : 0 ≤ B/2*V3)
  nlinarith only [hs,hy,h1,h2,h3,h4]

private theorem final_recovery (N Sn U X D0 V0 tau B ell alpha R : ℝ)
    (hSn : 0 ≤ Sn) (hU : 0 ≤ U) (hB : 0 ≤ B) (hell : 0 < ell)
    (halpha : 0 < alpha) (hR : 0 ≤ R)
    (hmain : Sn/2+(alpha/2)*U ≤ N) (hgrad : (ell/2)*X ≤ Sn/2+R*U)
    (hD : tau*D0 ≤ B*X) (hV : tau^3*V0 ≤ B^3*U) :
    tau*D0+tau^3*V0 ≤ (B*(2/ell)*(1+2*R/alpha)+B^3*(2/alpha))*N := by
  have hNu : U ≤ (2/alpha)*N := by
    rw [show (2/alpha)*N = (2*N)/alpha by ring]
    apply (le_div_iff₀ halpha).mpr
    nlinarith only [hmain,hSn]
  have hNs : Sn/2 ≤ N := by nlinarith only [hmain,mul_nonneg halpha.le hU]
  have hx : X ≤ (2/ell)*(1+2*R/alpha)*N := by
    have hh := mul_le_mul_of_nonneg_left hNu hR
    rw [show (2/ell)*(1+2*R/alpha)*N = (2*(1+2*R/alpha)*N)/ell by ring]
    apply (le_div_iff₀ hell).mpr
    simp only [div_eq_mul_inv] at hh ⊢
    nlinarith only [hgrad,hNs,hh]
  have hd := mul_le_mul_of_nonneg_left hx hB
  have hv := mul_le_mul_of_nonneg_left hNu (pow_nonneg hB 3)
  nlinarith only [hD,hV,hd,hv]

/-- A genuine compact-smooth-test Carleman estimate for the original
variable Gram, its negative-exponential weight and literal Euclidean volume.
Lambda is fixed first; the subsequent threshold and constant precede every
tau and test. No coercive estimate or unique-continuation premise is supplied. -/
theorem exists_smooth_test_carleman [FiniteDimensional ℝ F]
    {Ω K : Set E} (hΩ : IsOpen Ω) (hK : IsCompact K) (hKΩ : K ⊆ Ω)
    (G : E → Fin d → Fin d → ℝ) (e : Fin d → E)
    (hG : ∀ x ∈ Ω, ∀ i j, ContDiffAt ℝ ∞ (fun y => G y i j) x)
    (hGs : ∀ x i j, G x i j = G x j i)
    (f : E → ℝ) (hf : ContDiff ℝ ∞ f)
    (ell m : ℝ) (hell : 0 < ell) (hm : 0 < m)
    (hEll : ∀ x ∈ K, ∀ ξ : E, ell*‖ξ‖^2 ≤ ∑ i, ∑ j, G x i j*ξ i*ξ j)
    (henergy : ∀ x ∈ K, m ≤ energy G e f x) :
    ∃ lam C T : ℝ, 0 < lam ∧ 0 < C ∧ 0 < T ∧
      ∀ τ : ℝ, T ≤ τ → ∀ w : E → F, ContDiff ℝ ∞ w → tsupport w ⊆ K →
      Integrable (fun x => ‖weighted G e (negativeExponential f lam) τ w x‖^2) volume ∧
      Integrable (fun x => ∑ i, ‖fderiv ℝ w x (e i)‖^2) volume ∧
      Integrable (fun x => ‖w x‖^2) volume ∧
      τ*(∫ x, ∑ i, ‖fderiv ℝ w x (e i)‖^2) + τ^3*(∫ x, ‖w x‖^2) ≤
        C*(∫ x, ‖weighted G e (negativeExponential f lam) τ w x‖^2) := by
  obtain ⟨Cg,Cm,L,hCg,hCm,hL,hpre⟩ := exists_integrated_precoercive (F := F)
    hΩ hK hKΩ G e hG hGs f hf m hm henergy
  have hG1 (i j : Fin d) : ContDiffOn ℝ 1 (fun x => G x i j) Ω := fun x hx =>
    ((hG x hx i j).of_le (by simp : (1:ℕ∞ω) ≤ ∞)).contDiffWithinAt
  obtain ⟨H,hH,Cg2,hCg2,hgrad⟩ := exists_weighted_gradient_bound (F := F)
    hΩ hK hKΩ G hG1 e f (hf.of_le (by simp)) ell hell hEll
  let k := 2*Cg/ell
  have hk : 0 ≤ k := by positivity
  have hkell : k*ell=2*Cg := by dsimp only [k]; field_simp
  let lam := max 1 (max L (k*H/m^2))
  have hlam1 : 1 ≤ lam := le_max_left _ _
  have hlam : 0 < lam := zero_lt_one.trans_le hlam1
  have hlamL : max 1 L ≤ lam := max_le hlam1 ((le_max_left _ _).trans (le_max_right _ _))
  have hlarge : k*H ≤ m^2*lam := by
    have hh : k*H/m^2 ≤ lam := (le_max_right _ _).trans (le_max_right _ _)
    have hb := (div_le_iff₀ (sq_pos_of_pos hm)).mp hh
    nlinarith only [hb]
  obtain ⟨B,hB,hweight⟩ := reciprocal_bounds hK f hf.continuous lam
  have hB0 : 0 ≤ B := zero_le_one.trans hB
  let alpha := m^2*lam^4
  have halpha : 0 < alpha := by positivity
  let a := k^2*lam^2/2
  let b := Cm*lam^5+k*Cg2*lam^3
  have ha : 0 ≤ a := by positivity
  have hb : 0 ≤ b := by positivity
  let T := max 1 (2*(a*B+b*B^2)/alpha)
  have hT : 0 < T := zero_lt_one.trans_le (le_max_left _ _)
  let R := B/2+lam^2*H+Cg2*lam^2*B^2
  have hR : 0 ≤ R := by positivity
  let C := B*(2/ell)*(1+2*R/alpha)+B^3*(2/alpha)+1
  have hC : 0 < C := by positivity
  refine ⟨lam,C,T,hlam,hC,hT,?_⟩
  intro τ hτT w hw hwK
  have hτ1 : 1 ≤ τ := (le_max_left _ _).trans hτT
  have hτ : 0 ≤ τ := zero_le_one.trans hτ1
  have hbig : 2*(a*B+b*B^2) ≤ alpha*τ := by
    have hh : 2*(a*B+b*B^2)/alpha ≤ τ := (le_max_right _ _).trans hτT
    have hb' := (div_le_iff₀ halpha).mp hh
    nlinarith only [hb']
  have hwc : HasCompactSupport w := hK.of_isClosed_subset (isClosed_tsupport _) hwK
  have hp := hpre lam hlamL τ hτ w hw hwK
  have hg := hgrad lam τ w (hw.of_le (by simp)) hwK
  let Sn := ∫ x, ‖symmetricPart G e (negativeExponential f lam) τ w x‖^2
  let N := ∫ x, ‖weighted G e (negativeExponential f lam) τ w x‖^2
  let D := ∫ x, Real.exp (lam*f x)*(∑ i, ‖fderiv ℝ w x (e i)‖^2)
  let D0 := ∫ x, ∑ i, ‖fderiv ℝ w x (e i)‖^2
  let V1 := ∫ x, Real.exp (lam*f x)*‖w x‖^2
  let V2 := ∫ x, Real.exp (lam*f x)^2*‖w x‖^2
  let V3 := ∫ x, Real.exp (lam*f x)^3*‖w x‖^2
  let V0 := ∫ x, ‖w x‖^2
  let J := |∫ x, Real.exp (lam*f x)*⟪w x,symmetricPart G e (negativeExponential f lam) τ w x⟫_ℝ|
  have hSn : 0 ≤ Sn := integral_nonneg (fun _ => sq_nonneg _)
  have hN : 0 ≤ N := integral_nonneg (fun _ => sq_nonneg _)
  have hV3 : 0 ≤ V3 := integral_nonneg (fun _ => by positivity)
  have hV0i : Integrable (fun x => ‖w x‖^2) volume := by
    simpa only [pow_zero,one_mul] using weighted_mass_integrable f hf.continuous lam 0 w hw.continuous hwc
  have hV2i := weighted_mass_integrable f hf.continuous lam 2 w hw.continuous hwc
  have hD0i : Integrable (fun x => ∑ i, ‖fderiv ℝ w x (e i)‖^2) volume := by
    simpa only [zero_mul,Real.exp_zero,one_mul] using weighted_gradient_integrable e f hf.continuous 0 w hw hwc
  have hz (x : E) (hx : x ∉ K) : w x = 0 ∧ ∀ i, fderiv ℝ w x (e i)=0 := by
    have hn : x ∉ tsupport w := fun h => hx (hwK h)
    exact ⟨image_eq_zero_of_notMem_tsupport hn,fun i => by rw [fderiv_of_notMem_tsupport ℝ hn,zero_apply]⟩
  have hv1 : V1 ≤ B^2*V3 := by
    rw [← integral_const_mul]
    apply integral_mono hp.2.2.2.2.2.1 (hp.2.2.2.1.const_mul (B^2))
    intro x
    by_cases hx : x ∈ K
    · have hh := mul_le_mul_of_nonneg_right
        (weight_comparisons B (Real.exp (lam*f x)) hB (Real.exp_pos _).le (hweight x hx)).2.1
        (sq_nonneg ‖w x‖)
      nlinarith only [hh]
    · simp only [(hz x hx).1,norm_zero,zero_pow (by norm_num : (2:ℕ) ≠ 0),mul_zero,le_refl]
  have hv2 : V2 ≤ B*V3 := by
    rw [← integral_const_mul]
    apply integral_mono hV2i (hp.2.2.2.1.const_mul B)
    intro x
    by_cases hx : x ∈ K
    · have hh := mul_le_mul_of_nonneg_right
        (weight_comparisons B (Real.exp (lam*f x)) hB (Real.exp_pos _).le (hweight x hx)).2.2
        (sq_nonneg ‖w x‖)
      nlinarith only [hh]
    · simp only [(hz x hx).1,norm_zero,zero_pow (by norm_num : (2:ℕ) ≠ 0),mul_zero,le_refl]
  have hv0 : V0 ≤ B^3*V3 := by
    rw [← integral_const_mul]
    apply integral_mono hV0i (hp.2.2.2.1.const_mul (B^3))
    intro x
    by_cases hx : x ∈ K
    · have hh := mul_le_mul_of_nonneg_right
        (weight_comparisons B (Real.exp (lam*f x)) hB (Real.exp_pos _).le (hweight x hx)).1
        (sq_nonneg ‖w x‖)
      nlinarith only [hh]
    · simp only [(hz x hx).1,norm_zero,zero_pow (by norm_num : (2:ℕ) ≠ 0),mul_zero,le_refl]
  have hd0 : D0 ≤ B*D := by
    rw [← integral_const_mul]
    apply integral_mono hD0i (hg.1.const_mul B)
    intro x
    by_cases hx : x ∈ K
    · have hh := mul_le_mul_of_nonneg_right (hweight x hx)
        (Finset.sum_nonneg (s := Finset.univ) (fun i _ => sq_nonneg ‖fderiv ℝ w x (e i)‖))
      nlinarith only [hh]
    · simp only [(hz x hx).2,norm_zero,zero_pow (by norm_num : (2:ℕ) ≠ 0),Finset.sum_const_zero,mul_zero,le_refl]
  have hy (t : ℝ) (ht : 0 ≤ t) : t*J ≤ Sn/2+(t^2/2)*V2 := by
    have hh := weighted_inner_young (fun x => Real.exp (lam*f x)) (fun _ => (Real.exp_pos _).le)
      w (symmetricPart G e (negativeExponential f lam) τ w) hg.2.1 hV2i hp.2.1 t ht
    dsimp only [J,Sn,V2]
    nlinarith only [hh]
  have hpre' : Sn+2*m^2*τ^3*lam^4*V3-Cg*τ*lam*D-Cm*τ*lam^5*V1 ≤ N := by
    have he := hp.2.2.2.2.2.2
    have hA : 0 ≤ τ^2*(∫ x, ‖CorrectedTransport.transport (weightField G e (negativeExponential f lam)) e w x‖^2) :=
      mul_nonneg (sq_nonneg τ) (integral_nonneg (fun _ => sq_nonneg _))
    dsimp only [Sn,N,D,V1,V3]
    dsimp only [gradientEnergy] at he
    nlinarith only [he,hA]
  have hgrad' : (ell/2)*D ≤ J+τ^2*lam^2*H*V3+Cg2*lam^2*V1 := hg.2.2.2.2
  have habs := gradient_substitution N Sn D V1 V2 V3 J Cg Cm H Cg2 ell m lam τ k
    hτ hlam.le hk hV3 hkell hlarge hpre' hgrad' (hy (k*τ*lam) (by positivity))
  have hmain : Sn/2+(alpha/2)*(τ^3*V3) ≤ N := by
    have hh := residual_absorption N Sn V1 V2 V3 a b B alpha τ ha hb hV3 hτ1 hv1 hv2 hbig habs
    nlinarith only [hh]
  have hrecover := gradient_recovery Sn D V1 V2 V3 J ell H Cg2 lam τ B hτ1 hCg2 hV3 hB0 hv1 hv2 hgrad' (hy τ hτ)
  have hdu : τ*D0 ≤ B*(τ*D) := by
    have hh := mul_le_mul_of_nonneg_left hd0 hτ
    nlinarith only [hh]
  have hvu : τ^3*V0 ≤ B^3*(τ^3*V3) := by
    have hh := mul_le_mul_of_nonneg_left hv0 (pow_nonneg hτ 3)
    nlinarith only [hh]
  have hout := final_recovery N Sn (τ^3*V3) (τ*D) D0 V0 τ B ell alpha R hSn
    (mul_nonneg (pow_nonneg hτ 3) hV3) hB0 hell halpha hR hmain hrecover hdu hvu
  refine ⟨hp.1,hD0i,hV0i,?_⟩
  change τ*D0+τ^3*V0 ≤ C*N
  dsimp only [C]
  nlinarith only [hout,hN]
end IndexTheory.Index.SmoothTestCarleman
#lint- only unusedArguments simpNF synTaut
