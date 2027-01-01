/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.SignedRotationEveryGerm
import RicciFlow.VolumeDichotomy.SignedTopProjectionBoundAny
import RicciFlow.VolumeDichotomy.SignedGapFirstOrderExterior

import RicciFlow.VolumeDichotomy.SignedPrincipalEnergyTransfer
import RicciFlow.VolumeDichotomy.SignedExteriorAxialEnergy
import RicciFlow.VolumeDichotomy.SignedInnerTopDomain
import RicciFlow.VolumeDichotomy.SignedAxialExteriorAtlasGerm

import RicciFlow.VolumeDichotomy.SignedUnorientedEnergyBound
import RicciFlow.VolumeDichotomy.SignedMultiplierIntegrand
import RicciFlow.VolumeDichotomy.SignedCurvedRampReaction
import RicciFlow.VolumeDichotomy.SignedExteriorJoinRamp
import RicciFlow.VolumeDichotomy.SignedIntrinsicGradientBounds
import RicciFlow.VolumeDichotomy.SignedIntrinsicTopFloor

/-! # Paying for the differentiated joining slope on the original scalar band -/
noncomputable section
open Bundle Filter Set MeasureTheory ProbabilityTheory DifferentialGeometry
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.PDE.RicciFlow.Soliton
open DifferentialGeometry.PDE.RicciFlow
open scoped Manifold ContDiff Topology BigOperators Matrix Matrix.Norms.Frobenius
namespace RicciFlow.VolumeDichotomy
variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]
  [SigmaCompactSpace M] [ConnectedSpace M] [T2Space (TangentBundle 𝓘(ℝ, E) M)]
  {g : SmoothRiemannianMetric 𝓘(ℝ, E) M} {f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯}
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- A single profile before the radius, the regularizer and the principal germ
absorbs the genuine derivative of the slope multiplier on the small-ratio
region, with the original scalar reaction and ambient principal energy. -/
theorem original_signed_multiplier_absorption_on_ratio_of_zero_avr
    (hn : normalizedGradientRicciSoliton g f) (hdim : Module.finrank ℝ E = 4)
    {o : M} (hzero : BallVolumeRatioLimit g o 0)
    (κ : M → Kernel ℝ M) [∀ x, IsMarkovKernel (κ x)]
    (hcompare : PositiveSourceDuhamelComparisonStatement hn (fun x t => κ x t))
    (hreg : ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ LiWangRegularityStatement hn (fun x t => κ x t) ε)
    (hexclude : ZeroAVRCylinderExclusionStatement hn)
    (hvol : ∃ c : ℝ, 0 < c ∧ ∀ t < 1, ScalarBallNoncollapse (scalarCanonicalMetric hn t) c)
    {C d α K : ℝ} (hC : 0 ≤ C) (hd : 0 < d) (hα : 0 < α) (hK : 0 ≤ K) :
    ∀ᶠ N : ℝ in atTop,
      let ρ := 1/Real.sqrt N
      let δ := 1/(Real.sqrt N)^3
      ∃ (J : ℝ → ℝ) (hJ : SignedJoiningProfile ρ J) (F : ℝ), 11 ≤ F ∧
        ∀ x, F ≤ f x → metricScalarAt g x ≤ 5 →
        let μ := fun y => signedPrincipalSpectrum g y (potentialUnitNormal g f y)
        let w := fun y => μ y 0
        let b := fun y => μ y 1+μ y 2
        let c := μ x 2-μ x 1
        let a := metricScalarAt g x/2
        b x/w x ≤ 4*δ →
        ∀ ν n : SmoothTangentField (I := 𝓘(ℝ, E)) (M := M),
          BianchiActualPrincipalGerm g f x ν n →
        ∀ A ∈ Icc 0 (K*N), ∀ ε ∈ Ioc 0 δ, ∀ u q : C^∞⟮𝓘(ℝ, E), M; ℝ⟯, 0 ≤ u x →
          q x = (w x-(N+2*w x)*b x+A*(b x)^2/w x+α*Real.sqrt (c^2+ε^2))/a-(1-ρ) →
          let frame := signedDifferentiationFrame g hdim x
          let X := Real.sqrt (∑ i, g.inner x (metricCov g (fun y => n y) x (frame i x))
            (metricCov g (fun y => n y) x (frame i x)))
          let v := Real.sqrt (normGradSqFun g w x)
          let Qa := calibrationOperator g f (halfScalarWeight g) x
          let θ : C^∞⟮𝓘(ℝ, E), M; ℝ⟯ := ⟨fun y => deriv J (q y),
            (contDiff_infty_iff_deriv.mp hJ.smooth).2.contMDiff.comp q.contMDiff⟩
          let J₂ := deriv (deriv J) (q x)
          u x*(((1-ρ)*(1-θ x)+J (q x)-q x*θ x)*Qa-a*J₂*normGradSqFun g q x)+
            C*Real.sqrt (normGradSqFun g (u*θ) x)*(X+c*v)-d*(u x)*θ x*(N*X^2+α*c) ≤
            C*θ x*Real.sqrt (normGradSqFun g u x)*(X+c*v)+
              (u x)*(((1-ρ)/2)*(1-θ x)*min Qa 0-(d/2)*θ x*(N*X^2+α*c)) := by
  obtain ⟨m,F₁,hm,hF₁,hfloor⟩ := original_intrinsic_top_gap_floor_of_zero_avr hn hdim hzero κ
    hcompare hreg hexclude hvol
  obtain ⟨B,δ₁,_,hδ₁,henergy⟩ := original_unoriented_axial_energy_bound_on_ratio_of_zero_avr hn
    hdim hzero κ hcompare hreg hexclude hvol
  obtain ⟨W,δ₂,_,hδ₂,hgrad⟩ := original_signed_spectral_gradients_on_ratio_of_zero_avr hn hdim
    hzero κ hcompare hreg hexclude hvol
  obtain ⟨β,δ₃,N₀,hβ,hδ₃,hN₀,hreact⟩ := original_signed_curved_ramp_reaction_of_zero_avr hn
    hdim hzero κ hcompare hreg hexclude hvol hK α
  obtain ⟨c₂,c₃,h₂,h₃,hpay⟩ := signed_multiplier_integrand_after_dissipation g (B := B) (W := W)
    (D := 21) hm hC hd hα hβ (by norm_num)
  have hρlim : Tendsto (fun N : ℝ => 1/Real.sqrt N) atTop (𝓝 0) := by
    simpa only [one_div,Function.comp_def] using tendsto_inv_atTop_zero.comp Real.tendsto_sqrt_atTop
  have hdlim : Tendsto (fun N : ℝ => 1/(Real.sqrt N)^3) atTop (𝓝 0) := by
    simpa only [div_pow,one_pow,zero_pow (by decide : 3 ≠ 0)] using hρlim.pow 3
  filter_upwards [original_signed_joined_ramp_of_zero_avr hn hdim hzero κ hcompare hreg hexclude
    hvol hK α h₂ h₃,eventually_ge_atTop N₀,eventually_ge_atTop (21:ℝ),
    hdlim.eventually (gt_mem_nhds (lt_min hδ₁ (lt_min hδ₂ hδ₃))),
    hρlim.eventually (gt_mem_nhds (show (0:ℝ) < 1/2 by norm_num))] with N hj hN h21 hsmall hhalf
  intro ρ δ
  have hNpos : 0 < N := zero_lt_one.trans_le (hN₀.trans hN)
  have hρ : 0 < ρ := by dsimp only [ρ]; positivity
  have hδ : 0 < δ := by dsimp only [δ]; positivity
  have hscale : N*δ = ρ := by
    change N*(1/(Real.sqrt N)^3) = 1/Real.sqrt N
    have hs := Real.sq_sqrt hNpos.le
    field_simp [(Real.sqrt_pos.mpr hNpos).ne']
    nlinarith only [hs]
  have hhalf' : ρ ≤ 1/2 := hhalf.le
  have hδ' : δ ≤ min δ₁ (min δ₂ δ₃) := hsmall.le
  obtain ⟨J,_,hJ,hcv,hr,hl,hcurve,_,_⟩ := hj
  let hprof : SignedJoiningProfile ρ J := ⟨hJ,hcv,hl,hr⟩
  obtain ⟨Fb,_,hb⟩ := henergy δ ⟨hδ,hδ'.trans (min_le_left _ _)⟩
  obtain ⟨Fw,_,hw⟩ := hgrad δ ⟨hδ,(hδ'.trans (min_le_right _ _)).trans (min_le_left _ _)⟩
  obtain ⟨Fr,_,hrr⟩ := hreact N hN δ
    ⟨hδ,(hδ'.trans (min_le_right _ _)).trans (min_le_right _ _)⟩ (by linarith only [hscale,hhalf'])
  refine ⟨J,hprof,max F₁ (max Fb (max Fw Fr)),hF₁.trans (le_max_left _ _),?_⟩
  intro x hf hs μ w b c a hratio ν n hpr A hA ε hε u q hu hq frame X v Qa θ J₂
  obtain ⟨h₁,hrest⟩ := max_le_iff.mp hf
  obtain ⟨hfb,hrest'⟩ := max_le_iff.mp hrest
  obtain ⟨hfw,hfr⟩ := max_le_iff.mp hrest'
  have ha := (hfloor x h₁ hs).2.1
  have hX := hb x hfb hs hratio ν n hpr
  have hw' := hw x hfw hs hratio w b EventuallyEq.rfl EventuallyEq.rfl
  obtain ⟨hc,hNc,hsign⟩ := hrr x hfr hs hratio
  change 0 ≤ c at hc
  rw [hscale] at hNc hsign
  change N*c ≤ 21*ρ at hNc
  have hc₁ : c ≤ 1 := by nlinarith only [hNc,hhalf',mul_le_mul_of_nonneg_right h21 hc]
  change 4*m ≤ a at ha
  have hrule : q x ≤ ρ/4 → β*δ ≤ -Qa := fun hh =>
    hsign A hA.1 hA.2 ε hε (hq ▸ hh)
  apply hpay u q x N δ ρ a X c v Qa (by linarith only [ha,hm]) hu hNpos.le hδ hρ hhalf'
    (Real.sqrt_nonneg _) hX hc hc₁ (by linarith only [hNc,hhalf']) (Real.sqrt_nonneg _)
    (by linarith only [hw',Real.sqrt_nonneg (normGradSqFun g b x)]) hrule J hprof
  exact (hcurve (q x)).2.2.2.2

end RicciFlow.VolumeDichotomy
