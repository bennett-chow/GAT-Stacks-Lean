/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.SignedCompactSlope
import RicciFlow.VolumeDichotomy.SignedIntrinsicTopFloor

import RicciFlow.VolumeDichotomy.SignedScalarCollarExterior
import RicciFlow.VolumeDichotomy.SignedGeometricOuterSwitch
import RicciFlow.VolumeDichotomy.SignedExteriorScalarSwitch
import RicciFlow.VolumeDichotomy.SignedScalarCutoffGerms

/-! # The actual compact multiplier for the signed dissipation estimate -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory ProbabilityTheory DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow.Soliton
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.PDE.RicciFlow
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy
variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]
  [SigmaCompactSpace M] [ConnectedSpace M] [T2Space (TangentBundle 𝓘(ℝ, E) M)]
  {g : SmoothRiemannianMetric 𝓘(ℝ, E) M} {f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯}
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

omit [SigmaCompactSpace M] [ConnectedSpace M] [T2Space (TangentBundle 𝓘(ℝ, E) M)] in
/-- Strictly outside the active ratio branch, the true drift of the joined weight
is the calibrated scalar drift. The formula also works when the top eigenvalue is tied. -/
theorem signed_exterior_scalar_density_on_outer_ratio
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯)
    (hdim : Module.finrank ℝ E = 4) (x : M) (hp : 0 < normGradSqFun g f x)
    (h J : ℝ → ℝ) (P A α ρ δ ε T : ℝ) :
    let μ := fun y => signedPrincipalSpectrum g y (potentialUnitNormal g f y)
    let a := halfScalarWeight g
    let S := metricScalarAt g
    μ x 0 ≠ 0 → 4*δ < (μ x 1+μ x 2)/μ x 0 →
      scalarCollarExteriorDensity g f h J P A α ρ δ ε T x =
        h (S x)*(1-ρ)*calibrationOperator g f a x+(1-ρ)*a x*
          (deriv h (S x)*scalarWeightH g f T x+deriv (deriv h) (S x)*normGradSqFun g S x) := by
  intro μ a S hw hr
  let U := fun y => (1-ρ)*a y+signedJoinedExcess (μ y) (a y) P A α ρ δ ε J
  let L : C^∞⟮𝓘(ℝ, E), M; ℝ⟯ := (1-ρ) • a
  have hμ := signedPrincipalSpectrum_continuousAt g f hdim hp
  have hc := ((hμ 1).add (hμ 2)).div (hμ 0) hw
  have he : (L : M → ℝ) =ᶠ[𝓝 x] U := by
    filter_upwards [hc.eventually (lt_mem_nhds hr)] with y hy
    change (1-ρ)*a y = (1-ρ)*a y+signedJoinedExcess (μ y) (a y) P A α ρ δ ε J
    simp only [signedJoinedExcess,show ¬(μ y 1+μ y 2)/μ y 0 < 4*δ from not_lt.mpr hy.le,
      ite_false,add_zero]
  have hQ := calibrationOperator_eq_of_smooth_germ g f L
    (L.contMDiff.contMDiffAt.congr_of_eventuallyEq he.symm) he
  have hL : calibrationOperator g f L x = (1-ρ)*calibrationOperator g f a x := by
    simp only [L,calibrationOperator,weightedLaplacian_const_smul]
    change _*((1-ρ)*a x)-_ = _
    ring
  have hUx : U x = (1-ρ)*a x := he.self_of_nhds.symm
  unfold scalarCollarExteriorDensity
  change _*_ * ((1-S x)*U x-signedScalarDriftAt g f U x)+_ +
    ((1-ρ)*a x+_*(U x-(1-ρ)*a x))*_+(U x-(1-ρ)*a x)*_ = _
  rw [← hQ,hL,hUx,sub_self]
  ring

/-- The entire exterior scalar density has a strict negative margin away from
the rank-one ratio, on the whole scalar band up to four, including both endpoints
of the power transition. The margin precedes the exponent and the joining scale. -/
theorem original_exterior_scalar_density_outer_margin_of_zero_avr
    (hn : normalizedGradientRicciSoliton g f) (hdim : Module.finrank ℝ E = 4)
    {o : M} (hzero : BallVolumeRatioLimit g o 0)
    (κ : M → Kernel ℝ M) [∀ x, IsMarkovKernel (κ x)]
    (hcompare : PositiveSourceDuhamelComparisonStatement hn (fun x t => κ x t))
    (hreg : ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ LiWangRegularityStatement hn (fun x t => κ x t) ε)
    (hexclude : ZeroAVRCylinderExclusionStatement hn)
    (hvol : ∃ c : ℝ, 0 < c ∧ ∀ t < 1, ScalarBallNoncollapse (scalarCanonicalMetric hn t) c)
    {t : ℝ} (ht : 0 < t) :
    ∃ d p₀ F : ℝ, 0 < d ∧ 0 < p₀ ∧ 11 ≤ F ∧ ∀ᶠ P : ℝ in atTop,
      let ρ := 1/Real.sqrt P
      let δ := 1/(Real.sqrt P)^3
      ∀ x, F ≤ f x → metricScalarAt g x ≤ 4 →
        let S := metricScalarAt g x
        let μ := signedPrincipalSpectrum g x (potentialUnitNormal g f x)
        t ≤ (μ 1+μ 2)/μ 0 → ∀ (A α ε : ℝ) (J : ℝ → ℝ) (p : ℝ), 0 < p → p ≤ p₀ →
          ∀ h : ℝ → ℝ, ContDiff ℝ ∞ h → (∀ s, 0 < h s) → (∀ s ≤ 2, h s = 1) →
            MonotoneOn (fun s => -s*deriv h s/h s) (Icc 2 3) →
            (∀ s ≥ 3, -s*deriv h s/h s = p) → ∀ T ≥ (4:ℝ),
            scalarCollarExteriorDensity g f h J P A α ρ δ ε T x ≤ -d*h S := by
  obtain ⟨d,p₀,F₁,hd,hp₀,hF₁,houter⟩ := original_signed_outer_scalar_transition_of_zero_avr hn
    hdim hzero κ hcompare hreg hexclude hvol ht
  obtain ⟨m,hm,hgap⟩ := original_signed_scalar_switch_gaps_of_zero_avr hn hdim hzero κ
    hcompare hreg hexclude hvol
  obtain ⟨F₂,_,hge⟩ := hgap t 1 ht zero_lt_one
  obtain ⟨m',F₃,hm',_,hfloor⟩ := original_intrinsic_top_gap_floor_of_zero_avr hn hdim hzero κ
    hcompare hreg hexclude hvol
  let b := min (d/4) (m^2*t/2)
  refine ⟨b,p₀,max F₁ (max F₂ F₃),lt_min (by positivity) (by positivity),hp₀,
    hF₁.trans (le_max_left _ _),?_⟩
  have hρlim : Tendsto (fun N : ℝ => 1/Real.sqrt N) atTop (𝓝 0) := by
    simpa only [one_div,Function.comp_def] using tendsto_inv_atTop_zero.comp Real.tendsto_sqrt_atTop
  have hδlim : Tendsto (fun N : ℝ => 4*(1/(Real.sqrt N)^3)) atTop (𝓝 0) := by
    simpa only [div_pow,one_pow,zero_pow (by decide : 3 ≠ 0),mul_zero] using
      (tendsto_const_nhds (x := (4:ℝ))).mul (hρlim.pow 3)
  filter_upwards [houter,hδlim.eventually (gt_mem_nhds ht),
    hρlim.eventually (gt_mem_nhds (show (0:ℝ) < 1/2 by norm_num))] with P hact hsmall hrho
  intro ρ δ x hfx hs S μ hratio A α ε J p hp hp' h hh hpos hlow hmon htail T hT
  obtain ⟨hf₁,hrest⟩ := max_le_iff.mp hfx
  obtain ⟨hf₂,hf₃⟩ := max_le_iff.mp hrest
  have hs' : metricScalarAt g x ≤ 5 := by linarith only [hs]
  obtain ⟨hpot,_,hμ,_,_⟩ := hfloor x hf₃ hs'
  rw [signed_exterior_scalar_density_on_outer_ratio g f hdim x hpot h J P A α ρ δ ε T
    (ne_of_gt (by linarith only [hμ,hm'])) (hsmall.trans_le hratio)]
  by_cases h2 : 2 ≤ S
  · have he := (hact x hf₁ h2 hs hratio A α ε J).2.2 p hp hp' h hh hpos hlow hmon htail T hT
    rw [halfScalarWeight_apply]
    exact he.trans (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_left (d/4) (m^2*t/2)))
      (hpos S).le)
  obtain ⟨v,hv,ho,hdg,h12,h20⟩ := exists_frame_for_signedPrincipalSpectrum g hdim x _
    (potentialUnitNormal_unit g f x hpot)
  have hQa := (hge x hf₂ hs' v μ hv ho hdg h12 h20).1 hratio
  obtain ⟨h1',h2'⟩ := signed_scalar_derivatives_on_constant_tail hh hlow S (le_of_not_ge h2)
  change h S*(1-ρ)*calibrationOperator g f (halfScalarWeight g) x+
    (1-ρ)*(halfScalarWeight g x)*(deriv h S*_+deriv (deriv h) S*_) ≤ -b*h S
  rw [h1',h2',zero_mul,zero_mul,zero_add,mul_zero,add_zero]
  have hrr : ρ ≤ 1/2 := hrho.le
  have hneg : (1-ρ)*calibrationOperator g f (halfScalarWeight g) x ≤ -b := by
    have he := mul_le_mul_of_nonneg_left hQa (show 0 ≤ 1-ρ by linarith only [hrr])
    have hs' := mul_le_mul_of_nonneg_right hrr (show 0 ≤ m^2*t by positivity)
    linarith only [he,hs',min_le_right (d/4) (m^2*t/2)]
  nlinarith only [mul_le_mul_of_nonneg_left hneg (hpos S).le]

end RicciFlow.VolumeDichotomy
