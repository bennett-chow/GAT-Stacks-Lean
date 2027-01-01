/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.SignedJointDivergenceAtlas
import RicciFlow.VolumeDichotomy.SignedAxialExteriorAtlasData
import RicciFlow.VolumeDichotomy.SignedAxialGlobalOriginal

import RicciFlow.VolumeDichotomy.SignedJointResidualBound
import RicciFlow.VolumeDichotomy.SignedJointCostAbsorption
import RicciFlow.VolumeDichotomy.SignedJointCutoffCoefficients
import RicciFlow.VolumeDichotomy.SignedUnorientedCoreMaximum
import RicciFlow.VolumeDichotomy.SignedActualMultiplierAbsorption
import RicciFlow.VolumeDichotomy.SignedJointDivergenceDensity
import RicciFlow.VolumeDichotomy.SignedActiveRatioReaction
import RicciFlow.VolumeDichotomy.SignedIntrinsicTopFloor

/-! # The tested pointwise inequality on the support of the joined slope -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Filter Set MeasureTheory ProbabilityTheory DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.PDE.RicciFlow.Soliton DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.PDE.RicciFlow
open Bundle
open scoped Manifold ContDiff Topology Matrix BigOperators
namespace RicciFlow.VolumeDichotomy
variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M]
  [T2Space (TangentBundle 𝓘(ℝ, E) M)]
  {g : SmoothRiemannianMetric 𝓘(ℝ, E) M} {f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯}
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

omit [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M] [T2Space (TangentBundle 𝓘(ℝ, E) M)] in
private theorem grad_germ_congr (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    {u v : M → ℝ} {x : M} (h : u =ᶠ[𝓝 x] v) : gradFun g u x = gradFun g v x := by
  unfold gradFun
  rw [h.mfderiv_eq (I := 𝓘(ℝ, E)) (I' := 𝓘(ℝ)),h.self_of_nhds]
  rfl

/-- On the genuine active support the tested operator, both divergence corrections,
and the weak Bianchi error are paid for by the cutoff gradient and Gaussian
errors. The coefficient of the cutoff gradient precedes the joining scale.
Only single-valued global scalar fields appear in the inequality. -/
theorem original_joint_supported_operator_of_zero_avr
    (hn : normalizedGradientRicciSoliton g f) (hdim : Module.finrank ℝ E = 4)
    {o : M} (hzero : BallVolumeRatioLimit g o 0)
    (κ : M → Kernel ℝ M) [∀ x, IsMarkovKernel (κ x)]
    (hcompare : PositiveSourceDuhamelComparisonStatement hn (fun x t => κ x t))
    (hreg : ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ LiWangRegularityStatement hn (fun x t => κ x t) ε)
    (hexclude : ZeroAVRCylinderExclusionStatement hn)
    (hvol : ∃ a : ℝ, 0 < a ∧ ∀ t < 1, ScalarBallNoncollapse (scalarCanonicalMetric hn t) a)
    (hPDE : AmbientSolitonCurvatureEquation g f) {L : ℝ} (hL : 0 ≤ L) :
    ∃ C K₁ K₂ α : ℝ, 0 < C ∧ 0 < K₁ ∧ 0 < K₂ ∧ 0 < α ∧ ∀ᶠ N : ℝ in atTop,
      let ρ := 1 / Real.sqrt N
      let δ := 1 / (Real.sqrt N)^3
      let k := K₁*N
      let A := K₂*N
      ∃ (J : ℝ → ℝ) (_ : SignedJoiningProfile ρ J) (F B : ℝ), 11 ≤ F ∧ 0 < B ∧
      ∀ {K : Set M} (D : SignedJointDivergenceData g f K k) (x : M),
        x ∈ K → F ≤ f x → metricScalarAt g x ≤ 5 →
        let μ := fun y => signedPrincipalSpectrum g y (potentialUnitNormal g f y)
        let a := halfScalarWeight g
        let w := fun y => μ y 0
        let b := fun y => μ y 1+μ y 2
        let c := fun y => μ y 2-μ y 1
        b x/w x < 4*δ → ∀ ε ∈ Ioc 0 δ,
        let q := fun y => (w y-(N+2*w y)*b y+A*(b y)^2/w y+
          α*Real.sqrt ((c y)^2+ε^2))/(a y)-(1-ρ)
        let U := fun y => (1-ρ)*a y+signedJoinedExcess (μ y) (a y) N A α ρ δ ε J
        let QU := (1-metricScalarAt g x)*U x-signedScalarDriftAt g f U x
        ∀ u m q' : C^∞⟮𝓘(ℝ, E), M; ℝ⟯, 0 ≤ u x → ((q' : M → ℝ) =ᶠ[𝓝 x] q) →
          ((m : M → ℝ) =ᶠ[𝓝 x] fun y => u y * deriv J (q' y)) → ∀ T : ℝ,
          let G := gaussianWeight (f : M → ℝ) T x
          let mixed := 4*g.inner x (gradFun g D.w x) (gradFun g D.b x)-D.om x*D.b x
          u x*QU*G-m x*mixed*G+signedJointResidualDensity D m T x+
            L*G*c x*(m x+Real.sqrt (normGradSqFun g m x)*Real.sqrt (normGradSqFun g D.w x)) ≤
            (C*deriv J (q x)*Real.sqrt (normGradSqFun g u x)+
              m x*B*(signedBandError (f x)+ε))*G := by
  obtain ⟨H,δh,hH,hδh,hres⟩ := original_joint_residual_density_bound_of_zero_avr
    hn hdim hzero κ hcompare hreg hexclude hvol
  obtain ⟨W,δw,hW,hδw,hweights⟩ := original_joint_cutoff_coefficients_of_zero_avr hn hdim hzero κ
    hcompare hreg hexclude hvol
  have hcoef : 0 < H + L := add_pos_of_pos_of_nonneg hH hL
  obtain ⟨K₁,K₂,α,d,hK₁,hK₂,hα,hd,hcore⟩ := original_signed_unoriented_coercive_maximum_of_zero_avr
    hn hdim hzero κ hcompare hreg hexclude hvol hPDE hcoef.le
  have hρlim : Tendsto (fun N : ℝ => 1/Real.sqrt N) atTop (𝓝 0) := by
    simpa only [one_div,Function.comp_def] using tendsto_inv_atTop_zero.comp Real.tendsto_sqrt_atTop
  have hdlim : Tendsto (fun N : ℝ => 1/(Real.sqrt N)^3) atTop (𝓝 0) := by
    simpa only [div_pow,one_pow,zero_pow (by decide : 3 ≠ 0)] using hρlim.pow 3
  refine ⟨(H+L)*W,K₁,K₂,α,mul_pos hcoef hW,hK₁,hK₂,hα,?_⟩
  filter_upwards [hcore,original_signed_multiplier_absorption_on_ratio_of_zero_avr hn hdim hzero
    κ hcompare hreg hexclude hvol hcoef.le hd hα hK₂.le,
    hρlim.eventually (gt_mem_nhds (lt_min one_pos (show (0:ℝ) < 1/(20*K₁) by positivity))),
    hdlim.eventually (gt_mem_nhds (lt_min hδh hδw)),eventually_gt_atTop (0:ℝ)] with N
    hQ hpay hrho hδsmall hN
  intro ρ δ k A
  have hρ : 0 < ρ := by dsimp only [ρ]; positivity
  have hδ : 0 < δ := by dsimp only [δ]; positivity
  have hk : 0 ≤ k := mul_nonneg hK₁.le hN.le
  have hA : 0 ≤ A := mul_nonneg hK₂.le hN.le
  have hδ' : δ ≤ min δh δw := hδsmall.le
  have hrho' : ρ ≤ min 1 (1/(20*K₁)) := hrho.le
  have hkδ : 20*k*δ ≤ 1 := by
    have hscale : N*δ = ρ := by
      change N*(1/(Real.sqrt N)^3) = 1/Real.sqrt N
      have hs := Real.sq_sqrt hN.le
      field_simp [(Real.sqrt_pos.mpr hN).ne']
      nlinarith only [hs]
    have he := (le_div_iff₀ (show 0 < 20*K₁ by positivity)).mp (hrho'.trans (min_le_right _ _))
    dsimp only [k]
    linarith only [show 20*K₁*(N*δ) = ρ*(20*K₁) by rw [hscale]; ring,he]
  obtain ⟨Fq,B,hFq,hB,hQ⟩ := hQ
  obtain ⟨J,hJ,Fp,_,hpaid⟩ := hpay
  obtain ⟨Fr,_,hR⟩ := hres δ ⟨hδ,hδ'.trans (min_le_left _ _)⟩
  obtain ⟨Fw,_,hW'⟩ := hweights δ ⟨hδ,hδ'.trans (min_le_right _ _)⟩
  refine ⟨J,hJ,max Fq (max Fp (max Fr Fw)),B+H,hFq.trans (le_max_left _ _),add_pos hB hH,?_⟩
  intro K D x hx hfx hS μ a w b c hr ε hε q U QU u m q' hu hq hm T G mixed
  obtain ⟨hfq,hfx'⟩ := max_le_iff.mp hfx
  obtain ⟨hfp,hfx''⟩ := max_le_iff.mp hfx'
  obtain ⟨hfr,hfw⟩ := max_le_iff.mp hfx''
  let θ : C^∞⟮𝓘(ℝ, E), M; ℝ⟯ := ⟨fun y => deriv J (q' y),
    (contDiff_infty_iff_deriv.mp hJ.smooth).2.contMDiff.comp q'.contMDiff⟩
  have hq' : q' x = q x := hq.self_of_nhds
  have ht := signed_ramp_bounds (show 0 < ρ/4 by positivity) hJ.convex
    (hJ.smooth.differentiable (by simp)) hJ.left_zero hJ.right_id (q x)
  have heθ : θ x = deriv J (q x) := congrArg (deriv J) hq'
  have hmx : m x = u x * deriv J (q x) := hm.self_of_nhds.trans (congrArg (u x * ·) heθ)
  have hmx₀ : 0 ≤ m x := hmx.symm ▸ mul_nonneg hu ht.1
  have hw := D.top_eq.filter_mono (nhds_le_nhdsSet hx)
  have hb := D.trace_eq.filter_mono (nhds_le_nhdsSet hx)
  have hwv : D.w x = w x := hw.self_of_nhds
  have hbv : D.b x = b x := hb.self_of_nhds
  have hgw : gradFun g D.w x = gradFun g w x := grad_germ_congr g hw
  have hgb : gradFun g D.b x = gradFun g b x := grad_germ_congr g hb
  have hgw' : normGradSqFun g D.w x = normGradSqFun g w x := by
    simp only [normGradSqFun,hgw]
  have hgm : normGradSqFun g (u*θ) x = normGradSqFun g m x := by
    have he : (m : M → ℝ) =ᶠ[𝓝 x] ((u*θ : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) : M → ℝ) := hm
    exact congrArg (fun v => g.inner x v v) (grad_germ_congr g he.symm)
  have hgq : normGradSqFun g q' x = normGradSqFun g q x := by
    simp only [normGradSqFun,grad_germ_congr g hq]
  obtain ⟨ν,n,hpr,hr₁⟩ := hR D x hx hfr hS hk hkδ hr.le
  let e := signedDifferentiationFrame g hdim x
  let X := Real.sqrt (∑ i, g.inner x (metricCov g (fun y => n y) x (e i x))
    (metricCov g (fun y => n y) x (e i x)))
  let Z := gradFun g b x-(b x/w x) • gradFun g w x
  let Y := Real.sqrt (g.inner x Z Z)
  let v := Real.sqrt (normGradSqFun g w x)
  let dm := Real.sqrt (normGradSqFun g m x)
  let du := Real.sqrt (normGradSqFun g u x)
  let Qa := calibrationOperator g f a x
  let t := deriv J (q x)
  let base := ((1-ρ)*(1-t)+J (q x)-q x*t)*Qa-a x*deriv (deriv J) (q x)*normGradSqFun g q x
  have hmix : mixed = 4*g.inner x (gradFun g w x) (gradFun g b x)-
      (4*(w x)^2-k*b x/w x)*b x := by
    dsimp only [mixed]
    have hom : D.om x = 4*(D.w x)^2-k*D.b x/D.w x := D.om_eq.self_of_nhdsSet hx
    rw [hgw,hgb,hom,hwv,hbv]
  have hZ : axialMixedDefectGradient g D.w D.b x = Z := by
    unfold axialMixedDefectGradient
    rw [hgw,hgb,hwv,hbv]
  have hres' := hr₁ m hmx₀ T
  rw [hZ,hgw',hbv] at hres'
  have hcost := hQ x hfq hS hr n ν D.w hpr hw ε hε.1 J hJ
  change QU ≤ base+t*(4*g.inner x (gradFun g w x) (gradFun g b x)-
    (4*(w x)^2-k*b x/w x)*b x-(H+L)*(X^2+(1+k)*X*Y+|b x| * X+|b x| * Y+(b x)^2+c x)-
    d*(k*(b x)^2+A*Y^2+N*X^2+α*c x)+B*(signedBandError (f x)+ε)) at hcost
  rw [← hmix] at hcost
  have hqS : q' x = (w x-(N+2*w x)*b x+A*(b x)^2/w x+α*Real.sqrt ((c x)^2+ε^2))/
      (metricScalarAt g x/2)-(1-ρ) := by simpa only [q,halfScalarWeight_apply,a] using hq'
  have hp := hpaid x hfp hS hr.le ν n hpr A ⟨hA,le_rfl⟩ ε hε u q' hu hqS
  change u x*(((1-ρ)*(1-θ x)+J (q' x)-q' x*θ x)*Qa-
    (metricScalarAt g x/2)*deriv (deriv J) (q' x)*normGradSqFun g q' x)+
    (H+L)*Real.sqrt (normGradSqFun g (u*θ) x)*(X+c x*v)-d*(u x)*θ x*(N*X^2+α*c x) ≤
    (H+L)*θ x*du*(X+c x*v)+u x*(((1-ρ)/2)*(1-θ x)*min Qa 0-
      (d/2)*θ x*(N*X^2+α*c x)) at hp
  rw [heθ,hq',hgq,hgm,← halfScalarWeight_apply] at hp
  have hx₀ : 0 ≤ X := Real.sqrt_nonneg _
  have hc₀ : 0 ≤ c x := by
    obtain ⟨_,e',_,_,_,_,hl,_⟩ := hpr.self_of_nhds
    exact sub_nonneg.mpr hl
  have hrest : u x*base+(H+L)*dm*(X+c x*v)-d*(u x)*t*(N*X^2+α*c x) ≤
      (H+L)*W*t*du := by
    have hXW := (hW' D x hx hfw hS hk hkδ hr.le).2 ν n hpr
    rw [hgw'] at hXW
    have hn₁ := mul_nonpos_of_nonneg_of_nonpos
      (mul_nonneg (show 0 ≤ (1-ρ)/2 by linarith only [hrho'.trans (min_le_left _ _)])
        (sub_nonneg.mpr ht.2.1)) (min_le_right Qa 0)
    have hn₂ : 0 ≤ d/2*t*(N*X^2+α*c x) := mul_nonneg (mul_nonneg (by positivity) ht.1)
      (add_nonneg (mul_nonneg hN.le (sq_nonneg _)) (mul_nonneg hα.le hc₀))
    have hneg := mul_nonpos_of_nonneg_of_nonpos hu (sub_nonpos.mpr (hn₁.trans hn₂))
    have htest := mul_le_mul_of_nonneg_left hXW
      (mul_nonneg (mul_nonneg hcoef.le ht.1) (Real.sqrt_nonneg (normGradSqFun g u x)))
    change u x*base+(H+L)*dm*(X+c x*v)-d*(u x)*t*(N*X^2+α*c x) ≤
      (H+L)*t*du*(X+c x*v)+u x*(((1-ρ)/2)*(1-t)*min Qa 0-(d/2)*t*(N*X^2+α*c x)) at hp
    change (H+L)*t*du*(X+c x*v) ≤ (H+L)*t*du*W at htest
    change u x*(((1-ρ)/2)*(1-t)*min Qa 0-(d/2)*t*(N*X^2+α*c x)) ≤ 0 at hneg
    linarith only [hp,hneg,htest]
  have hG : 0 ≤ G := (Real.exp_pos _).le
  have hres'' : signedJointResidualDensity D m T x ≤
      (u x*t*(H*(X^2+(1+k)*X*Y+|b x| * X+|b x| * Y+(b x)^2+c x)+
        H*signedBandError (f x))+H*dm*(X+c x*v))*G := by
    rw [← hmx]
    exact hres'
  have he := signed_joint_cost_after_slope_absorption hu ht.1 hG hx₀ (Real.sqrt_nonneg _)
    hH.le hL hd.le hk hA hε.1.le hcost hres'' hrest (Real.sqrt_nonneg _)
  rw [hmx,hgw']
  change u x*QU*G-u x*t*mixed*G+_+L*G*c x*(u x*t+dm*v) ≤
    ((H+L)*W*t*du+u x*t*(B+H)*(signedBandError (f x)+ε))*G
  linarith only [he]

end RicciFlow.VolumeDichotomy
