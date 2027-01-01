/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.SignedExteriorScalarRegions
import RicciFlow.VolumeDichotomy.SignedJointExteriorIntegral
import RicciFlow.VolumeDichotomy.SignedJointSupportedOperator
import RicciFlow.VolumeDichotomy.SignedJointWeakErrorGlobal
import RicciFlow.VolumeDichotomy.SignedExteriorScalarCutoffPaid
import RicciFlow.VolumeDichotomy.SignedInactiveJoinedOperatorDensity
import RicciFlow.VolumeDichotomy.SignedInactiveJoinedOperatorExterior
import RicciFlow.VolumeDichotomy.SignedRadialJoinedTest
import RicciFlow.VolumeDichotomy.SignedExteriorIntegratedBudget
import RicciFlow.VolumeDichotomy.SignedExteriorScalarTestIntegrability
import RicciFlow.VolumeDichotomy.SignedExteriorDensityInnerCost
import RicciFlow.VolumeDichotomy.SignedExteriorDensityOuterMargin
import RicciFlow.VolumeDichotomy.SignedGeometricInnerSwitch
import RicciFlow.VolumeDichotomy.SignedUniversalRamp
import RicciFlow.VolumeDichotomy.SignedBufferedPrimitiveFamily
import RicciFlow.VolumeDichotomy.SignedInnerCutoffCost
import RicciFlow.VolumeDichotomy.SignedExteriorScalarAbsorption
import RicciFlow.VolumeDichotomy.SignedExteriorReactionDecay
import RicciFlow.VolumeDichotomy.SignedIntrinsicExteriorExcess

import RicciFlow.VolumeDichotomy.SignedUniversalInnerSwitch
import RicciFlow.VolumeDichotomy.SignedPowerTransition
import RicciFlow.VolumeDichotomy.SignedScalarCollarExterior

/-! # The classical original exterior scalar estimate -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory ProbabilityTheory Bamler Bamler.MetricFlow Bamler.SmoothFlow
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.PDE.RicciFlow.Soliton
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Integral.Measure
open RicciFlow.Geometry RicciFlow.Analysis.Heat.Evolving
open RicciFlow.Bamler.Entropy RicciFlow.Analysis.Heat.SmoothKernel
open scoped Manifold ContDiff Topology ENNReal NNReal Matrix.Norms.Frobenius
open DifferentialGeometry.Geometry.Connection
namespace RicciFlow.VolumeDichotomy

universe u
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} {N : Type u} [TopologicalSpace M] [TopologicalSpace N] [ChartedSpace E M]
  [ChartedSpace E N] [IsManifold 𝓘(ℝ, E) ∞ M] [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space M] [T2Space N]
  [SigmaCompactSpace M] [SigmaCompactSpace N] [ConnectedSpace M] [ConnectedSpace N]
  [T2Space (TangentBundle 𝓘(ℝ, E) M)] [T2Space (TangentBundle 𝓘(ℝ, E) N)]
  {g : SmoothRiemannianMetric 𝓘(ℝ, E) M} {f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯}
  {hn : normalizedGradientRicciSoliton g f} {o : M}
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

private local instance : MeasurableSpace N := borel N
private local instance : BorelSpace N := ⟨rfl⟩

/-- The ordered switching-band estimate supplies the rank-one control in this estimate. -/
theorem original_signed_exterior_scalar_estimate_of_switching_band
    (hdim : Module.finrank ℝ E = 4) {p : M} (hzero : BallVolumeRatioLimit g p 0)
    (κ : M → Kernel ℝ M) [∀ y, IsMarkovKernel (κ y)]
    (hcompare : PositiveSourceDuhamelComparisonStatement hn (fun y t => κ y t))
    (hreg : ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ LiWangRegularityStatement hn (fun y t => κ y t) ε)
    (hexclude : ZeroAVRCylinderExclusionStatement hn)
    (hvol : ∃ η : ℝ, 0 < η ∧ ∀ t < 1, ScalarBallNoncollapse (scalarCanonicalMetric hn t) η)
    (margin : SignedScalarSwitchingBand g f)
    (hLW : LiWangMomentStatement g f) (hPDE : AmbientSolitonCurvatureEquation g f) :
    ∃ p₁ : ℝ, 0 < p₁ ∧ ∀ p : ℝ, 0 < p → p ≤ p₁ →
      ∀ h : ℝ → ℝ, ContDiff ℝ ∞ h → (∀ s, 0 < h s) → (∀ s ≤ 2, h s = 1) →
      MonotoneOn (fun s => -s*deriv h s/h s) (Icc 2 3) →
      (∀ s ≥ 3, -s*deriv h s/h s = p) →
      ∃ K α : ℝ, 0 ≤ K ∧ ∀ᶠ P : ℝ in atTop,
        let ρ := 1/Real.sqrt P
        let δ := 1/(Real.sqrt P)^3
        ∃ (J : ℝ → ℝ) (A : ℝ), SignedJoiningProfile ρ J ∧ 0 ≤ A ∧ A ≤ K*P ∧
          ∃ F₀ : ℝ, ∀ F ≥ F₀, ∃ C : ℝ, 0 < C ∧ ∀ T ≥ (4:ℝ), ∃ Rε : ℝ,
          let μ := riemannianVolumeMeasure 𝓘(ℝ, E) M g
          let band := {x | metricScalarAt g x ≤ 4}
          let G := gaussianWeight (f : M → ℝ) T
          ∀ ε ∈ Ioc 0 δ, ∀ᶠ l : ℕ in atTop,
            let ψ := gaussianRadialSmoothTest f gaussianExhaustionCutoff
              gaussianExhaustionCutoff.contDiff T (l+1 : ℕ)
            (∫ x in band, signedPotentialCutoff f (F+1) x*
              scalarCollarExteriorDensity g f h J P A α ρ δ ε T x*ψ x ∂μ) ≤
              C + C*(∫ x in band, ((1+f x)^(-(1/2:ℝ))+T⁻¹)*G x ∂μ) + Rε*ε := by
  obtain ⟨Cr,R,L,δw,hCr,hR,hL,hδw,hweak⟩ := original_signed_exterior_integral_of_test_bound
    hn hdim hzero κ hcompare hreg hexclude hvol
  obtain ⟨C,K₁,K₂,α,hC,hK₁,hK₂,hα,hpaid⟩ := original_joint_supported_operator_of_zero_avr
    hn hdim hzero κ hcompare hreg hexclude hvol hPDE hL.le
  obtain ⟨t,p₁,d,ht,hp₁,hd,hregime⟩ := original_joined_exterior_scalar_regions_of_switching_band
    hdim hzero κ hcompare hreg hexclude hvol margin hC.le hK₂.le α
  obtain ⟨W₀,δc,hW₀,hδc,hweights⟩ := original_joint_cutoff_coefficients_of_zero_avr
    hn hdim hzero κ hcompare hreg hexclude hvol
  obtain ⟨δi,N₀,hδi,hN₀,hinactive⟩ := original_inactive_joined_operator_of_zero_avr
    hn hdim hzero κ hcompare hreg hexclude hvol hK₂.le α
  obtain ⟨a₀,ha₀,hfloor⟩ := scalar_lower_bound_of_zero_avr_at_center hn hdim hzero κ
    hcompare hreg hexclude
  refine ⟨p₁,hp₁,?_⟩
  intro p hp hpp h hh hpos hlow hmon htail
  obtain ⟨H,hH,hvalue⟩ := exists_exteriorScalarCutoff_value_bound g h hh.continuous a₀ hfloor
  have hρlim : Tendsto (fun N : ℝ => 1/Real.sqrt N) atTop (𝓝 0) := by
    simpa only [one_div,Function.comp_def] using tendsto_inv_atTop_zero.comp Real.tendsto_sqrt_atTop
  have hδlim : Tendsto (fun N : ℝ => 1/(Real.sqrt N)^3) atTop (𝓝 0) := by
    simpa only [div_pow,one_pow,zero_pow (by decide : 3 ≠ 0)] using hρlim.pow 3
  refine ⟨K₂,α,hK₂.le,?_⟩
  filter_upwards [hpaid,hregime p hp hpp,
    original_compact_radial_joined_test_of_zero_avr hn hdim hzero κ hcompare hreg hexclude
      hvol hK₂.le α,original_signed_buffered_primitive_for_every_ramp hn hdim hzero κ
      hcompare hreg hexclude hvol hK₂.le α,eventually_ge_atTop N₀,
    hρlim.eventually (gt_mem_nhds (lt_min one_pos (show (0:ℝ) < 1/(20*K₁) by positivity))),
    hδlim.eventually (gt_mem_nhds (lt_min hδw (lt_min hδc hδi)))] with P hmax hregions
      htest hbuf hP₀ hρsmall hδsmall
  intro ρ δ
  have hP : 0 < P := zero_lt_one.trans_le (hN₀.trans hP₀)
  have hρ : 0 < ρ := by dsimp only [ρ]; positivity
  have hδ : 0 < δ := by dsimp only [δ]; positivity
  have hscale : P*δ = ρ := by
    change P*(1/(Real.sqrt P)^3) = 1/Real.sqrt P
    have hs := Real.sq_sqrt hP.le
    field_simp [(Real.sqrt_pos.mpr hP).ne']
    nlinarith only [hs]
  let k := K₁*P
  let A := K₂*P
  have hk : 0 ≤ k := mul_nonneg hK₁.le hP.le
  have hA : A ∈ Icc 0 (K₂*P) := ⟨mul_nonneg hK₂.le hP.le,le_rfl⟩
  have hδall : δ ≤ min δw (min δc δi) := hδsmall.le
  have hρall : ρ ≤ min 1 (1/(20*K₁)) := hρsmall.le
  have hscale₁ : P*δ ≤ 1 := hscale.trans_le (hρall.trans (min_le_left _ _))
  have hkδ : 20*k*δ ≤ 1 := by
    have he := (le_div_iff₀ (show 0 < 20*K₁ by positivity)).mp (hρall.trans (min_le_right _ _))
    dsimp only [k]
    linarith only [show 20*K₁*(P*δ) = ρ*(20*K₁) by rw [hscale]; ring,he]
  obtain ⟨J,hJ,Fm,B,_,hB,hop⟩ := hmax
  obtain ⟨Fs,_,hgap,hscalar⟩ := hregions
  obtain ⟨Fr,_,hdata⟩ := htest
  obtain ⟨Fb,_,hV⟩ := hbuf
  obtain ⟨Fw,_,hwk⟩ := hweak δ ⟨hδ,hδall.trans (min_le_left _ _)⟩
  obtain ⟨Fc,_,hcoef⟩ := hweights δ ⟨hδ,(hδall.trans (min_le_right _ _)).trans (min_le_left _ _)⟩
  obtain ⟨Fi,_,hneg⟩ := hinactive P hP₀ δ
    ⟨hδ,(hδall.trans (min_le_right _ _)).trans (min_le_right _ _)⟩ hscale₁
  rw [hscale] at hneg
  refine ⟨J,A,hJ,hA.1,hA.2,max Fm (max Fs (max Fr (max Fb (max Fw (max Fc Fi))))),?_⟩
  intro F hF
  obtain ⟨hFm,hF'⟩ := max_le_iff.mp hF
  obtain ⟨hFs,hF'⟩ := max_le_iff.mp hF'
  obtain ⟨hFr,hF'⟩ := max_le_iff.mp hF'
  obtain ⟨hFb,hF'⟩ := max_le_iff.mp hF'
  obtain ⟨hFw,hF'⟩ := max_le_iff.mp hF'
  obtain ⟨hFc,hFi⟩ := max_le_iff.mp hF'
  let Fa := F+1
  obtain ⟨C₀,hC₀,hbudget⟩ := signed_exterior_integrated_error_budget hn hdim hLW ha₀ hfloor Fa
    hC.le hH hW₀.le hB.le hCr.le (show 0 ≤ 4*R+1/2 by positivity)
  refine ⟨C₀,hC₀,?_⟩
  intro T hT
  obtain ⟨Rε,hb⟩ := hbudget T hT
  refine ⟨Rε,?_⟩
  intro vol band G ε hε
  let S := metricScalarAt g
  let μ := fun y => signedPrincipalSpectrum g y (potentialUnitNormal g f y)
  let w := fun y => μ y 0
  let b := fun y => μ y 1+μ y 2
  let a := halfScalarWeight g
  let U := fun y => (1-ρ)*a y+signedJoinedExcess (μ y) (a y) P A α ρ δ ε J
  let QU := fun x => (1-S x)*U x-signedScalarDriftAt g f U x
  let slope := fun y => signedJoinedSlope (μ y) (S y/2) P A α ρ δ ε J
  let χ := exteriorScalarCutoffProfile
  let η := signedPotentialCutoff f Fa
  let dens := scalarCollarExteriorDensity g f h J P A α ρ δ ε T
  obtain ⟨hsm,_⟩ := hV F hFb J hJ A hA.1 hA.2 ε hε
  let V : C^∞⟮𝓘(ℝ, E), M; ℝ⟯ := ⟨_,hsm⟩
  filter_upwards [hb] with l hl
  intro ψ
  let ξ := scalarTailExteriorCutoff f l
  let u := exteriorScalarCutoffTest g f h hh Fa l
  obtain ⟨m,q',hm,hmb,hmc,hq,hms,hband,hD⟩ :=
    hdata Fa (by dsimp only [Fa]; linarith only [hFr]) J hJ A hA.1 hA.2 ε hε h hh
      (fun s => (hpos s).le) H hvalue l
  obtain ⟨D⟩ := hD k
  let Tₘ := tsupport (m : M → ℝ)
  have hdom (x : M) (hx : x ∈ Tₘ) : Fa ≤ f x ∧ S x ≤ 4 ∧ b x/w x ≤ 3*δ := hband x hx
  have hsup (x : M) (hx : x ∈ Tₘ) : F ≤ f x := by
    have he := (hdom x hx).1
    dsimp only [Fa] at he
    linarith
  have hband' : Tₘ ⊆ band := fun x hx => (hdom x hx).2.1
  have hslope₀ (x : M) : slope x ∈ Icc 0 1 :=
    signedJoinedSlope_mem_Icc (μ x) (S x/2) P A α δ ε hρ hJ
  have hu₀ (x : M) : 0 ≤ u x := exteriorScalarCutoffTest_nonneg g f h hh Fa l
    (fun y => (hpos _).le) x
  have hratio (x : M) (hx : x ∈ Tₘ) : b x/w x < 4*δ :=
    lt_of_le_of_lt (hdom x hx).2.2 (by linarith only [hδ])
  have hs5 (x : M) (hx : x ∈ band) : S x ≤ 5 := (show S x ≤ 4 from hx).trans (by norm_num)
  have hω (x : M) (hx : x ∈ Function.support (m : M → ℝ)) : |D.om x| ≤ W₀ := by
    have hz : x ∈ Tₘ := subset_tsupport _ hx
    exact (hcoef D x hz (hFc.trans (hsup x hz)) (hs5 x (hband' hz)) hk hkδ (hratio x hz).le).1
  let pot := fun x => C*H*(Real.sqrt (normGradSqFun g η x)+
    Real.sqrt (normGradSqFun g ξ x))*G x
  let err := fun x => m x*B*(signedBandError (f x)+ε)*G x
  let ray := fun x => |m x*D.om x| * (Cr*signedBandError (f x)+T⁻¹*(4*R+1/2))*G x
  let pay := fun x => pot x+err x
  obtain ⟨hpay,hfinal⟩ := hl ε hε.1.le m D.om hmc (fun x => (hmb x).1)
    (fun x => (hmb x).2) hω (fun x hx => hband' (subset_tsupport _ hx))
  have hG₀ (x : M) : 0 ≤ G x := (Real.exp_pos _).le
  have hpay₀ (x : M) : 0 ≤ pay x := by
    dsimp only [pay,pot,err]
    exact add_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hC.le hH)
      (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))) (hG₀ x))
      (mul_nonneg (mul_nonneg (mul_nonneg (hmb x).1 hB.le)
        (add_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)) hε.1.le)) (hG₀ x))
  have hψ := gaussianRadialSmoothTest_compactSupport hn hdim gaussianExhaustionCutoff
    gaussianExhaustionCutoff.contDiff (fun _ hs => gaussianExhaustionCutoff_vanishes hs) T
    (show (0:ℝ) < ((l+1 : ℕ) : ℝ) by positivity)
  have hψeq (x : M) : ψ x = ξ x*G x := rfl
  have heq (x : M) : η x*dens x*ψ x = ξ x*η x*dens x*G x := by rw [hψeq]; ring
  let raw := fun x => ξ x*η x*dens x*G x
  have hdi : Integrable (band.indicator raw) vol := by
    have hi := signed_exterior_scalar_test_integrable hn h J hh P A α ρ δ F ε T V rfl
      ψ.contMDiff.continuous hψ
    change Integrable (band.indicator (fun x => η x*dens x*ψ x)) vol at hi
    rwa [show (fun x => η x*dens x*ψ x) = raw from funext heq] at hi
  have hweak₀ := hwk m k D hmc (fun x => (hmb x).1) (fun x hx =>
    ⟨hFw.trans (hsup x hx),hs5 x (hband' hx),(hratio x hx).le⟩) T
    (show 0 < T by linarith only [hT]) (band.indicator raw) pay hdi hpay
  have hpoint := joint_scalar_collar_global_of_support_comparison D m T L ξ η pay h J
    P A α ρ δ ε hband' hpay₀
  refine le_trans ?_ hfinal
  have hmeasure : MeasurableSet band := (isClosed_le (metricScalar_smooth g).continuous
    continuous_const).measurableSet
  rw [← integral_indicator hmeasure]
  change (∫ x, band.indicator (fun y => η y*dens y*ψ y) x ∂vol) ≤ _
  rw [show (fun x => η x*dens x*ψ x) = raw from funext heq]
  apply hweak₀
  apply hpoint
  · intro x hx hxoff
    by_cases hff : Fa ≤ f x
    · have hf : F ≤ f x := by dsimp only [Fa] at hff; linarith
      have hsc := hscalar J hJ x (hFs.trans hf) hx A hA ε hε h hh hpos hlow hmon htail T hT
      by_cases hrt : b x/w x ≤ t
      · have hz : x ∉ tsupport (fun y => u y*signedJoinedSlope (μ y) (a y)
            P A α ρ δ ε J) := by
          have he : (m : M → ℝ) = fun y => u y*signedJoinedSlope (μ y) (a y)
              P A α ρ δ ε J := funext fun y => by simpa only [halfScalarWeight_apply,a,S] using hm y
          rwa [← he]
        have hnq := hneg x (hFi.trans hf) (hs5 x hx) J hJ A hA ε hε u (hu₀ x) hz
        apply inactive_scalarCollarExteriorDensity_of_inner_cost g f h J hh P A α ρ δ ε Fa T C
          l x hC.le (hpos _).le _ (hsc.1 hrt) hnq
        simpa only [halfScalarWeight_apply] using (hslope₀ x).1
      · exact inactive_scalarCollarExteriorDensity_of_outer_margin g f h J P A α ρ δ ε
          Fa T d l x hd.le (hpos _).le (hsc.2 (le_of_not_ge hrt))
    · have hz : η x = 0 := Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr (le_of_not_ge hff))
      change ξ x*η x*dens x*G x ≤ 0
      simp [hz]
  · intro x hx
    let z := Real.sqrt (normGradSqFun g S x)
    let mixed := 4*g.inner x (gradFun g D.w x) (gradFun g D.b x)-D.om x*D.b x
    let lower := G x*(μ x 2-μ x 1)*(m x+Real.sqrt (normGradSqFun g m x)*
      Real.sqrt (normGradSqFun g D.w x))
    have hsmall := hratio x hx
    have hscalar' := (hscalar J hJ x (hFs.trans (hsup x hx)) (hband' hx)
      A hA ε hε h hh hpos hlow hmon htail T hT).1 ((hdom x hx).2.2.trans hgap.le)
    have hq' := hq.filter_mono (nhds_le_nhdsSet hx)
    have hms' := hms.filter_mono (nhds_le_nhdsSet hx)
    have hworked := hop D x hx (hFm.trans (hsup x hx)) (hs5 x (hband' hx)) hsmall
      ε hε u m q' (hu₀ x) (by simpa only [halfScalarWeight_apply] using hq') hms' T
    have hθ : slope x = deriv J (q' x) := by
      dsimp only [slope,signedJoinedSlope]
      rw [ite_eq_left hsmall, hq'.self_of_nhds]
    have hθa : signedJoinedSlope (μ x) (a x) P A α ρ δ ε J = slope x := by
      simp only [a,halfScalarWeight_apply,slope,S]
    have hinner : dens x + slope x*C*(h (S x)*|deriv χ (S x)|+
        χ (S x)*|deriv h (S x)|)*z ≤ h (S x)*χ (S x)*QU x := by
      change dens x+C*_ *χ (S x)*z*|deriv h (S x)|+C*_ *h (S x)*|deriv χ (S x)| *z ≤ _ at hscalar'
      rw [hθa] at hscalar'
      change dens x+C*slope x*χ (S x)*z*|deriv h (S x)|+
        C*slope x*h (S x)*|deriv χ (S x)| *z ≤ h (S x)*χ (S x)*QU x at hscalar'
      linarith only [hscalar']
    have hop' : u x*QU x*G x-(m x*mixed*G x)+(signedJointResidualDensity D m T x+L*lower) ≤
        slope x*C*Real.sqrt (normGradSqFun g u x)*G x + err x := by
      let q := fun y => (w y-(P+2*w y)*b y+A*(b y)^2/w y+
        α*Real.sqrt ((μ y 2-μ y 1)^2+ε^2))/(a y)-(1-ρ)
      have hqx : q' x = q x := by
        simpa only [q,a,halfScalarWeight_apply] using hq'.self_of_nhds
      have hθq : deriv J (q x) = slope x := by rw [← hqx,← hθ]
      change u x*QU x*G x-m x*mixed*G x+signedJointResidualDensity D m T x+
        L*G x*(μ x 2-μ x 1)*(m x+Real.sqrt (normGradSqFun g m x)*
          Real.sqrt (normGradSqFun g D.w x)) ≤
        (C*deriv J (q x)*Real.sqrt (normGradSqFun g u x)+
          m x*B*(signedBandError (f x)+ε))*G x at hworked
      rw [hθq] at hworked
      dsimp only [lower,err]
      linarith only [hworked]
    have hphysical := exteriorScalarCutoff_scalar_cost_paid g f h J hh P A α ρ δ ε T Fa l x
      hH hC.le (hslope₀ x).1 (hslope₀ x).2 (hpos _).le (hvalue _) hinner hop'
    change raw x-m x*mixed*G x+signedJointResidualDensity D m T x+L*lower ≤ pay x
    change raw x-(m x*mixed*G x)+(signedJointResidualDensity D m T x+L*lower) ≤
      pot x+err x at hphysical
    linarith only [hphysical]

/-- The true exterior scalar estimate on a classical zero-AVR model.
The exponent range precedes the joining scale, the potential threshold precedes
the test temperature, and only the regularization coefficient depends on
temperature. All closed-flow and tensor inputs are displayed. -/
theorem original_signed_exterior_scalar_estimate_of_zero_avr
    (W : CandidateCanonicalLimitWitness (N := N) g f hn o)
    (hdim : Module.finrank ℝ E = 4) {p : M} (hzero : BallVolumeRatioLimit g p 0)
    (κ : M → Kernel ℝ M) [∀ y, IsMarkovKernel (κ y)]
    (hcompare : PositiveSourceDuhamelComparisonStatement hn (fun y t => κ y t))
    (hreg : ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ LiWangRegularityStatement hn (fun y t => κ y t) ε)
    (hexclude : ZeroAVRCylinderExclusionStatement hn)
    (hvol : ∃ η : ℝ, 0 < η ∧ ∀ t < 1, ScalarBallNoncollapse (scalarCanonicalMetric hn t) η)
    (hLu : PengLuConjugateKernelCompactness E M N)
    (hmin : HasMinimalRescaledPoleKernels hn (fun y t => κ y t))
    (hline : ClosedFourDimensionalStrongLimitLine E N)
    (hcodim : ClosedFourDimensionalSingularDimension E N)
    (hsmooth : ClosedFourDimensionalRegularSliceComparison E N)
    (hgeometry : ∀ [CompactSpace N] [NeZero (Module.finrank ℝ E)],
      FutureContinuousClosedTangentGeometryStatement E N)
    (hcharts : ∀ [CompactSpace N] [NeZero (Module.finrank ℝ E)],
      FutureContinuousClosedLimitRegularSliceExistenceStatement E N)
    (hCMZ : ∀ [CompactSpace N] [NeZero (Module.finrank ℝ E)],
      CMZInteriorRescalingStatement (E := E) (N := N))
    (hCN : CarrilloNiFourDimensionalStatement.{u})
    (hex : ClosedFourDimensionalRegularSliceExhaustion E N)
    (hCV : CohnVossenSurfaceStatement.{u})
    (hLW : LiWangMomentStatement g f) (hPDE : AmbientSolitonCurvatureEquation g f) :
    ∃ p₁ : ℝ, 0 < p₁ ∧ ∀ p : ℝ, 0 < p → p ≤ p₁ →
      ∀ h : ℝ → ℝ, ContDiff ℝ ∞ h → (∀ s, 0 < h s) → (∀ s ≤ 2, h s = 1) →
      MonotoneOn (fun s => -s*deriv h s/h s) (Icc 2 3) →
      (∀ s ≥ 3, -s*deriv h s/h s = p) →
      ∃ K α : ℝ, 0 ≤ K ∧ ∀ᶠ P : ℝ in atTop,
        let ρ := 1/Real.sqrt P
        let δ := 1/(Real.sqrt P)^3
        ∃ (J : ℝ → ℝ) (A : ℝ), SignedJoiningProfile ρ J ∧ 0 ≤ A ∧ A ≤ K*P ∧
          ∃ F₀ : ℝ, ∀ F ≥ F₀, ∃ C : ℝ, 0 < C ∧ ∀ T ≥ (4:ℝ), ∃ Rε : ℝ,
          let μ := riemannianVolumeMeasure 𝓘(ℝ, E) M g
          let band := {x | metricScalarAt g x ≤ 4}
          let G := gaussianWeight (f : M → ℝ) T
          ∀ ε ∈ Ioc 0 δ, ∀ᶠ l : ℕ in atTop,
            let ψ := gaussianRadialSmoothTest f gaussianExhaustionCutoff
              gaussianExhaustionCutoff.contDiff T (l+1 : ℕ)
            (∫ x in band, signedPotentialCutoff f (F+1) x*
              scalarCollarExteriorDensity g f h J P A α ρ δ ε T x*ψ x ∂μ) ≤
              C + C*(∫ x in band, ((1+f x)^(-(1/2:ℝ))+T⁻¹)*G x ∂μ) + Rε*ε := by
  exact original_signed_exterior_scalar_estimate_of_switching_band
    hdim hzero κ hcompare hreg hexclude hvol
    (margin := fun {_} hε => original_signed_cylinder_switch_margin_of_zero_avr W hdim hzero κ
      hcompare hreg hexclude hvol hLu hmin hline hcodim hsmooth hgeometry
      hcharts hCMZ hCN hex hCV hε) hLW hPDE

end RicciFlow.VolumeDichotomy
