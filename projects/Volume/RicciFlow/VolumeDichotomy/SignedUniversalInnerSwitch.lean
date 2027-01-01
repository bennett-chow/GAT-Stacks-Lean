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
theorem original_signed_inner_scalar_transition_for_every_ramp_of_switching_band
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
        ∀ x, F ≤ f x → 3 ≤ metricScalarAt g x → metricScalarAt g x ≤ 4 →
          let S := metricScalarAt g x
          let μ := signedPrincipalSpectrum g x (potentialUnitNormal g f x)
          (μ 1+μ 2)/μ 0 ≤ t → ∀ A : ℝ, 0 ≤ A → A ≤ K*P → ∀ ε ∈ Icc 0 δ,
          let D := signedJoinedExcess μ (S/2) P A α ρ δ ε J
          let θ := signedJoinedSlope μ (S/2) P A α ρ δ ε J
          let χ := fun s : ℝ => Real.smoothTransition (4-s)
          ∀ h : ℝ → ℝ, ContDiff ℝ ∞ h → (∀ s, 0 < h s) → (∀ s ≤ 2, h s = 1) →
          MonotoneOn (fun s => -s*deriv h s/h s) (Icc 2 3) →
          (∀ s ≥ 3, -s*deriv h s/h s = p) → ∀ T ≥ (4:ℝ),
          let H := scalarWeightH g f T x
          let Z := normGradSqFun g (metricScalarAt g) x
          let Qa := calibrationOperator g f (halfScalarWeight g) x
          h S*(1-χ S)*(1-ρ)*Qa + ((1-ρ)*(S/2)+χ S*D)*(deriv h S*H+deriv (deriv h) S*Z) +
            D*(h S*deriv χ S*H+(h S*deriv (deriv χ) S+2*deriv h S*deriv χ S)*Z) +
            C*Real.sqrt Z*|deriv h S| + C*θ*h S*Real.sqrt Z ≤ -|deriv h S|/32 := by
  obtain ⟨t,F₀,ht,hF₀,hfirst⟩ :=
    original_signed_scalar_derivative_absorption_of_switching_band margin hC
  refine ⟨t,ht,?_⟩
  intro p hp hp'
  obtain ⟨B,hB,hBnd⟩ := original_signed_switch_cost_bounds_of_zero_avr hn hdim hzero κ hcompare
    hreg hexclude
  obtain ⟨L,hL,hχ⟩ := signed_scalar_cutoff_derivative_bounds
  obtain ⟨r,hr,hsecond⟩ := signed_cutoff_second_line_absorbed hp hp' hB.le hL
  obtain ⟨η,hη,hactive⟩ := signed_active_cutoff_gradient_absorbed hp hC
  obtain ⟨t₁,F₁,ht₁,_,hgrad⟩ := margin hη
  obtain ⟨F₂,_,hQa⟩ := original_signed_scalar_reaction_eventually_le_of_zero_avr hn hdim hzero κ
    hcompare hreg hexclude hvol (show 0 < p/512 by positivity)
  have hρ : Tendsto (fun P : ℝ => 1/Real.sqrt P) atTop (𝓝 0) := by
    simpa only [one_div,Function.comp_def] using tendsto_inv_atTop_zero.comp Real.tendsto_sqrt_atTop
  have hδ : Tendsto (fun P : ℝ => 4*(1/(Real.sqrt P)^3)) atTop (𝓝 0) := by
    simpa only [div_pow,one_pow,zero_pow (by decide : 3 ≠ 0),mul_zero] using
      (tendsto_const_nhds (x := (4:ℝ))).mul (hρ.pow 3)
  filter_upwards [original_signed_exterior_bounds_for_every_ramp hn hdim hzero κ hcompare
    hreg hexclude hvol hK α,hρ.eventually (gt_mem_nhds (lt_min hr
      (by norm_num : (0:ℝ) < 1/2))),hδ.eventually (gt_mem_nhds ht₁),
      eventually_gt_atTop (0:ℝ)] with P hj hsmall hratio hposP
  intro ρ δ
  obtain ⟨F₃,_,hjoins⟩ := hj
  refine ⟨max (max F₀ F₁) (max F₂ F₃),hF₀.trans ((le_max_left _ _).trans
    (le_max_left _ _)),?_⟩
  intro J hJ
  have hD := hjoins J hJ
  have hJd := signed_ramp_bounds (show 0 < ρ/4 by dsimp only [ρ]; positivity)
    hJ.convex (hJ.smooth.differentiable (by simp)) hJ.left_zero hJ.right_id
  intro x hfx hs hs' S μ htμ A hA hAK ε hε D θ χ h hh hpos hlow hmon htail T hT H Z Qa
  have hFs := max_le_iff.mp hfx
  obtain ⟨hf₀,hf₁⟩ := max_le_iff.mp hFs.1
  obtain ⟨hf₂,hf₃⟩ := max_le_iff.mp hFs.2
  have hS2 : 2 ≤ S := by linarith only [hs]
  have hS5 : metricScalarAt g x ≤ 5 := by linarith only [hs']
  have hspos : 0 < S := by linarith only [hs]
  have hpow := signed_multiplier_derivative_bounds_of_monotone_slope hh hpos hlow hmon htail S hspos
  have hχ' := hχ S ⟨hs,hs'⟩
  have hχ0 : χ S ∈ Icc (0:ℝ) 1 := ⟨Real.smoothTransition.nonneg _,Real.smoothTransition.le_one _⟩
  have hρ0 : 0 ≤ ρ := by dsimp only [ρ]; positivity
  have hr₁ : ρ ≤ 1/2 := hsmall.le.trans (min_le_right _ _)
  have hd0 := (hD x hf₃ hS5 A hA hAK ε hε).1
  have hpre : 1/2 ≤ (1-ρ)*(S/2)+χ S*D := by
    nlinarith only [mul_nonneg (show 0 ≤ 1/2-ρ by linarith) hspos.le,
      mul_nonneg hχ0.1 hd0.1,hs]
  obtain ⟨v,ν,hv,hON,hd,hu,hz,habs⟩ := hfirst x hf₀ hS2 hs'
  have hν : μ = ν := signedPrincipalSpectrum_eq g x _ v ν hv hON hd hu hz
  have hf := habs (hν ▸ htμ) T p _ _ _ hT hp' hpre hpow.1
    ((le_max_left _ _).trans hpow.2.2.1)
  have hZ := hBnd x hS2 hs'
  have h₂ := hsecond S (h S) (deriv h S) H Z (deriv χ S) (deriv (deriv χ) S) D ρ
    hs hs' (hpos S).le (hpow.2.2.2 hs) (hZ.2 T hT) (normGradSqFun_nonneg _ _ _) hZ.1
    hχ'.1 hχ'.2.1 hχ'.2.2 hd0.1 hd0.2 hρ0 (hsmall.le.trans (min_le_left _ _))
  have hθ : C*θ*h S*Real.sqrt Z ≤ |deriv h S|/128 := by
    by_cases hb : (μ 1+μ 2)/μ 0 < 4*δ
    · obtain ⟨v',ν',hv',hON',hd',hu',hz',hg⟩ := hgrad x hf₁ hS2 hs'
      have he := signedPrincipalSpectrum_eq g x _ v' ν' hv' hON' hd' hu' hz'
      have hlowratio : (ν' 1+ν' 2)/ν' 0 ≤ t₁ := by
        change μ = ν' at he
        rw [← he]
        exact (hb.trans hratio).le
      have hslope : θ ≤ 1 := by
        simp only [θ,signedJoinedSlope,hb,ite_true]
        exact (hJd _).2.1
      apply le_trans _ (hactive S (h S) Z (deriv h S) hs hs' (hpos S).le (hpow.2.2.2 hs)
        (hg hlowratio).1.le)
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_of_le_one_right hC hslope) (hpos S).le) (Real.sqrt_nonneg _)
    · have hzθ : θ = 0 := by simp [θ,signedJoinedSlope,hb]
      rw [hzθ]
      simp only [mul_zero,zero_mul]
      positivity
  exact signed_inner_cutoff_cost_combination hspos hs' (hpos S).le (hpow.2.2.2 hs) hχ0
    ⟨hρ0,by linarith only [hr₁]⟩ hp (hQa x hf₂ hS5) hf h₂ hθ

/-- On the small-ratio region of the scalar transition, the blend of the two actual
weights pays both differentiated cutoff costs, the true active gradient term, and the
residual positive scalar reaction. The first ratio threshold precedes p; the second
smallness requirement is achieved by increasing P after p is fixed. -/
theorem original_signed_inner_scalar_transition_for_every_ramp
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
        ∀ x, F ≤ f x → 3 ≤ metricScalarAt g x → metricScalarAt g x ≤ 4 →
          let S := metricScalarAt g x
          let μ := signedPrincipalSpectrum g x (potentialUnitNormal g f x)
          (μ 1+μ 2)/μ 0 ≤ t → ∀ A : ℝ, 0 ≤ A → A ≤ K*P → ∀ ε ∈ Icc 0 δ,
          let D := signedJoinedExcess μ (S/2) P A α ρ δ ε J
          let θ := signedJoinedSlope μ (S/2) P A α ρ δ ε J
          let χ := fun s : ℝ => Real.smoothTransition (4-s)
          ∀ h : ℝ → ℝ, ContDiff ℝ ∞ h → (∀ s, 0 < h s) → (∀ s ≤ 2, h s = 1) →
          MonotoneOn (fun s => -s*deriv h s/h s) (Icc 2 3) →
          (∀ s ≥ 3, -s*deriv h s/h s = p) → ∀ T ≥ (4:ℝ),
          let H := scalarWeightH g f T x
          let Z := normGradSqFun g (metricScalarAt g) x
          let Qa := calibrationOperator g f (halfScalarWeight g) x
          h S*(1-χ S)*(1-ρ)*Qa + ((1-ρ)*(S/2)+χ S*D)*(deriv h S*H+deriv (deriv h) S*Z) +
            D*(h S*deriv χ S*H+(h S*deriv (deriv χ) S+2*deriv h S*deriv χ S)*Z) +
            C*Real.sqrt Z*|deriv h S| + C*θ*h S*Real.sqrt Z ≤ -|deriv h S|/32 := by
  exact original_signed_inner_scalar_transition_for_every_ramp_of_switching_band
    hdim hzero κ hcompare hreg hexclude hvol
    (margin := fun {_} hε => original_signed_cylinder_switch_margin_of_zero_avr W hdim hzero κ
      hcompare hreg hexclude hvol hLu hmin hline hcodim hsmooth hgeometry
      hcharts hCMZ hCN hex hCV hε) hC hK α

end RicciFlow.VolumeDichotomy
