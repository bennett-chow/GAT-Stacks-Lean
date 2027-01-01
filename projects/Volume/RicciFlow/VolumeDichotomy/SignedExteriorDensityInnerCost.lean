/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.SignedGeometricInnerSwitch
import RicciFlow.VolumeDichotomy.SignedUniversalRamp
import RicciFlow.VolumeDichotomy.SignedInnerCutoffCost
import RicciFlow.VolumeDichotomy.SignedExteriorScalarAbsorption
import RicciFlow.VolumeDichotomy.SignedExteriorReactionDecay
import RicciFlow.VolumeDichotomy.SignedIntrinsicExteriorExcess

import RicciFlow.VolumeDichotomy.SignedUniversalInnerSwitch
import RicciFlow.VolumeDichotomy.SignedPowerTransition
import RicciFlow.VolumeDichotomy.SignedScalarCollarExterior

/-! # Uniform scalar transition cost for any admissible joining profile -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory ProbabilityTheory Bamler Bamler.MetricFlow Bamler.SmoothFlow
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.PDE.RicciFlow.Soliton
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.PDE.RicciFlow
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
theorem original_signed_exterior_density_inner_scalar_cost_of_switching_band
    (hdim : Module.finrank ℝ E = 4) {p : M} (hzero : BallVolumeRatioLimit g p 0)
    (κ : M → Kernel ℝ M) [∀ y, IsMarkovKernel (κ y)]
    (hcompare : PositiveSourceDuhamelComparisonStatement hn (fun y t => κ y t))
    (hreg : ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ LiWangRegularityStatement hn (fun y t => κ y t) ε)
    (hexclude : ZeroAVRCylinderExclusionStatement hn)
    (hvol : ∃ η : ℝ, 0 < η ∧ ∀ t < 1, ScalarBallNoncollapse (scalarCanonicalMetric hn t) η)
    (margin : SignedScalarSwitchingBand g f)
    {C K : ℝ} (hC : 0 ≤ C) (hK : 0 ≤ K) (α : ℝ) :
    ∃ t : ℝ, 0 < t ∧ ∀ p : ℝ, 0 < p → p ≤ 1 → ∀ᶠ P : ℝ in atTop,
      let ρ := 1/Real.sqrt P
      let δ := 1/(Real.sqrt P)^3
      ∃ F : ℝ, 11 ≤ F ∧ ∀ J : ℝ → ℝ, SignedJoiningProfile ρ J →
        ∀ x, F ≤ f x → metricScalarAt g x ≤ 4 →
          let S := metricScalarAt g
          let μ := fun y => signedPrincipalSpectrum g y (potentialUnitNormal g f y)
          (μ x 1+μ x 2)/μ x 0 ≤ t → ∀ A ∈ Icc 0 (K*P), ∀ ε ∈ Ioc 0 δ,
          let a := halfScalarWeight g
          let Δ := fun y => signedJoinedExcess (μ y) (a y) P A α ρ δ ε J
          let U := fun y => (1-ρ)*a y+Δ y
          let QU := (1-S x)*U x-signedScalarDriftAt g f U x
          let z := Real.sqrt (normGradSqFun g S x)
          let θ := signedJoinedSlope (μ x) (a x) P A α ρ δ ε J
          let χ := fun s : ℝ => Real.smoothTransition (4-s)
          ∀ h : ℝ → ℝ, ContDiff ℝ ∞ h → (∀ s, 0 < h s) → (∀ s ≤ 2, h s = 1) →
          MonotoneOn (fun s => -s*deriv h s/h s) (Icc 2 3) →
          (∀ s ≥ 3, -s*deriv h s/h s = p) → ∀ T ≥ (4:ℝ),
          scalarCollarExteriorDensity g f h J P A α ρ δ ε T x+
            C*θ*χ (S x)*z*|deriv h (S x)|+C*θ*h (S x)*|deriv χ (S x)| *z ≤
            h (S x)*χ (S x)*QU := by
  obtain ⟨L,hL,hcut⟩ := signed_scalar_cutoff_derivative_bounds
  let C' := C*(1+L)
  have hC' : 0 ≤ C' := by dsimp only [C']; positivity
  obtain ⟨t₁,F₁,ht₁,hF₁,hpower⟩ := original_signed_power_transition_of_switching_band margin hC
  obtain ⟨t₂,ht₂,hupper⟩ := original_signed_inner_scalar_transition_for_every_ramp_of_switching_band
    hdim hzero κ hcompare hreg hexclude hvol margin
    hC' hK α
  refine ⟨min t₁ t₂,lt_min ht₁ ht₂,?_⟩
  intro p hp hp'
  have hρlim : Tendsto (fun P : ℝ => 1/Real.sqrt P) atTop (𝓝 0) := by
    simpa only [one_div,Function.comp_def] using tendsto_inv_atTop_zero.comp Real.tendsto_sqrt_atTop
  filter_upwards [hupper p hp hp',original_signed_exterior_bounds_for_every_ramp hn hdim hzero κ
    hcompare hreg hexclude hvol hK α,hρlim.eventually (gt_mem_nhds
      (show (0:ℝ) < 1/2 by norm_num)),eventually_gt_atTop (0:ℝ)] with P h₂ he hhalf hP
  intro ρ δ
  obtain ⟨F₂,_,hb⟩ := h₂
  obtain ⟨F₃,_,hj⟩ := he
  refine ⟨max F₁ (max F₂ F₃),hF₁.trans (le_max_left _ _),?_⟩
  intro J hJ x hf hs S μ hr A hA ε hε a Δ U QU z θ χ h hh hpos hlow hmon htail T hT
  obtain ⟨hf₁,hfr⟩ := max_le_iff.mp hf
  obtain ⟨hf₂,hf₃⟩ := max_le_iff.mp hfr
  let s := S x
  let H := scalarWeightH g f T x
  let Z := normGradSqFun g S x
  let rem := h s*(1-χ s)*(1-ρ)*calibrationOperator g f a x+
    ((1-ρ)*(s/2)+χ s*Δ x)*(deriv h s*H+deriv (deriv h) s*Z)+
    Δ x*(h s*deriv χ s*H+(h s*deriv (deriv χ) s+2*deriv h s*deriv χ s)*Z)
  have hdens : scalarCollarExteriorDensity g f h J P A α ρ δ ε T x = h s*χ s*QU+rem := by
    unfold scalarCollarExteriorDensity
    change h s*χ s*QU+h s*(1-χ s)*(1-ρ)*calibrationOperator g f a x+
      ((1-ρ)*a x+χ s*((1-ρ)*a x+Δ x-(1-ρ)*a x))*(deriv h s*H+deriv (deriv h) s*Z)+
      ((1-ρ)*a x+Δ x-(1-ρ)*a x)*(h s*deriv χ s*H+
        (h s*deriv (deriv χ) s+2*deriv h s*deriv χ s)*Z) = h s*χ s*QU+rem
    rw [add_sub_cancel_left]
    dsimp only [rem]
    rw [show a x = s/2 from halfScalarWeight_apply g x]
    ring
  have hθ : θ ∈ Icc 0 1 := by
    dsimp only [θ,signedJoinedSlope]
    split
    · have hc := signed_ramp_bounds (show 0 < ρ/4 by dsimp only [ρ]; positivity)
        hJ.convex (hJ.smooth.differentiable (by simp)) hJ.left_zero hJ.right_id
      exact ⟨(hc _).1,(hc _).2.1⟩
    · exact ⟨le_rfl,zero_le_one⟩
  rw [hdens]
  change h s*χ s*QU+rem+C*θ*χ s*z*|deriv h s|+C*θ*h s*|deriv χ s| *z ≤ h s*χ s*QU
  suffices hpay : rem+C*θ*χ s*z*|deriv h s|+C*θ*h s*|deriv χ s| *z ≤ 0 by linarith only [hpay]
  by_cases hlo : s ≤ 2
  · obtain ⟨h₁,h₂'⟩ := signed_scalar_derivatives_on_constant_tail hh hlow s hlo
    obtain ⟨hχ,hχ',_⟩ := signed_scalar_cutoff_left_jets s (hlo.trans (by norm_num))
    change χ s = 1 at hχ
    change deriv χ s = 0 at hχ'
    obtain ⟨_,_,hχ''⟩ := signed_scalar_cutoff_left_jets s (hlo.trans (by norm_num))
    change deriv (deriv χ) s = 0 at hχ''
    simp [rem,h₁,h₂',hχ,hχ',hχ'']
  by_cases h3 : s ≤ 3
  · have hD := (hj J hJ x hf₃ (by linarith only [hs]) A hA.1 hA.2 ε ⟨hε.1.le,hε.2⟩).1.1
    have hD' : 0 ≤ Δ x := by simpa only [Δ,a,halfScalarWeight_apply] using hD
    have hcost := hpower x hf₁ (le_of_not_ge hlo) h3 (hr.trans (min_le_left _ _)) p ρ (Δ x) θ
      hp hp' hhalf.le hD' hθ.2 h hh hpos hlow hmon htail T hT
    exact hcost.trans (by linarith only [abs_nonneg (deriv h s)])
  have hcost := hb J hJ x hf₂ (le_of_not_ge h3) hs (hr.trans (min_le_right _ _)) A hA.1 hA.2 ε
    ⟨hε.1.le,hε.2⟩ h hh hpos hlow hmon htail T hT
  have hcost' : rem+C'*z*|deriv h s|+C'*θ*h s*z ≤ -|deriv h s|/32 := by
    simpa only [rem,Δ,θ,a,halfScalarWeight_apply] using hcost
  have hchi : χ s ≤ 1 := Real.smoothTransition.le_one _
  have hder := hcut s ⟨le_of_not_ge h3,hs⟩
  change -L ≤ deriv χ s ∧ deriv χ s ≤ 0 ∧ _ at hder
  have hder' : |deriv χ s| ≤ L := by rw [abs_of_nonpos hder.2.1]; linarith only [hder.1]
  have hz : 0 ≤ z := Real.sqrt_nonneg _
  have hcoef : C*θ*χ s ≤ C' := by
    have ht := mul_le_mul_of_nonneg_left hchi hθ.1
    dsimp only [C']
    nlinarith only [mul_le_mul_of_nonneg_left (ht.trans (by simpa only [mul_one] using hθ.2)) hC,
      mul_nonneg hC hL]
  have hfirst := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcoef hz)
    (abs_nonneg (deriv h s))
  have hcoef' : C*|deriv χ s| ≤ C' := by
    dsimp only [C']
    nlinarith only [mul_le_mul_of_nonneg_left hder' hC,hC]
  have hlast := mul_le_mul_of_nonneg_right hcoef' (mul_nonneg (mul_nonneg hθ.1 (hpos s).le) hz)
  linarith only [hcost',hfirst,hlast,abs_nonneg (deriv h s)]

/-- Throughout the low-ratio part of the entire scalar band, the explicit
exterior scalar density pays both derivatives of its scalar multiplier.
Only the compactly weighted joined operator remains, with the same profile
and regularizer at both switching levels. -/
theorem original_signed_exterior_density_inner_scalar_cost_of_zero_avr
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
    {C K : ℝ} (hC : 0 ≤ C) (hK : 0 ≤ K) (α : ℝ) :
    ∃ t : ℝ, 0 < t ∧ ∀ p : ℝ, 0 < p → p ≤ 1 → ∀ᶠ P : ℝ in atTop,
      let ρ := 1/Real.sqrt P
      let δ := 1/(Real.sqrt P)^3
      ∃ F : ℝ, 11 ≤ F ∧ ∀ J : ℝ → ℝ, SignedJoiningProfile ρ J →
        ∀ x, F ≤ f x → metricScalarAt g x ≤ 4 →
          let S := metricScalarAt g
          let μ := fun y => signedPrincipalSpectrum g y (potentialUnitNormal g f y)
          (μ x 1+μ x 2)/μ x 0 ≤ t → ∀ A ∈ Icc 0 (K*P), ∀ ε ∈ Ioc 0 δ,
          let a := halfScalarWeight g
          let Δ := fun y => signedJoinedExcess (μ y) (a y) P A α ρ δ ε J
          let U := fun y => (1-ρ)*a y+Δ y
          let QU := (1-S x)*U x-signedScalarDriftAt g f U x
          let z := Real.sqrt (normGradSqFun g S x)
          let θ := signedJoinedSlope (μ x) (a x) P A α ρ δ ε J
          let χ := fun s : ℝ => Real.smoothTransition (4-s)
          ∀ h : ℝ → ℝ, ContDiff ℝ ∞ h → (∀ s, 0 < h s) → (∀ s ≤ 2, h s = 1) →
          MonotoneOn (fun s => -s*deriv h s/h s) (Icc 2 3) →
          (∀ s ≥ 3, -s*deriv h s/h s = p) → ∀ T ≥ (4:ℝ),
          scalarCollarExteriorDensity g f h J P A α ρ δ ε T x+
            C*θ*χ (S x)*z*|deriv h (S x)|+C*θ*h (S x)*|deriv χ (S x)| *z ≤
            h (S x)*χ (S x)*QU := by
  exact original_signed_exterior_density_inner_scalar_cost_of_switching_band
    hdim hzero κ hcompare hreg hexclude hvol
    (margin := fun {_} hε => original_signed_cylinder_switch_margin_of_zero_avr W hdim hzero κ
      hcompare hreg hexclude hvol hLu hmin hline hcodim hsmooth hgeometry
      hcharts hCMZ hCN hex hCV hε) hC hK α

end RicciFlow.VolumeDichotomy
