/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.SignedScalarCutoffGerms
import RicciFlow.VolumeDichotomy.SignedInnerCutoffCost
import RicciFlow.VolumeDichotomy.SignedExteriorScalarAbsorption
import RicciFlow.VolumeDichotomy.SignedExteriorReactionDecay
import RicciFlow.VolumeDichotomy.SignedIntrinsicExteriorExcess

/-! # The first scalar transition below the geometric cutoff -/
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

omit [SigmaCompactSpace M] [ConnectedSpace M] [T2Space (TangentBundle 𝓘(ℝ, E) M)] in
/-- The ordered switching-band estimate supplies the rank-one control in this estimate. -/
theorem original_signed_power_transition_of_switching_band
    (margin : SignedScalarSwitchingBand g f)
    {C : ℝ} (hC : 0 ≤ C) :
    ∃ t F : ℝ, 0 < t ∧ 11 ≤ F ∧ ∀ x, F ≤ f x → 2 ≤ metricScalarAt g x →
      metricScalarAt g x ≤ 3 →
      let S := metricScalarAt g x
      let μ := signedPrincipalSpectrum g x (potentialUnitNormal g f x)
      (μ 1+μ 2)/μ 0 ≤ t → ∀ p ρ D θ : ℝ, 0 < p → p ≤ 1 → ρ ≤ 1/2 → 0 ≤ D → θ ≤ 1 →
        ∀ h : ℝ → ℝ, ContDiff ℝ ∞ h → (∀ s, 0 < h s) → (∀ s ≤ 2, h s = 1) →
        MonotoneOn (fun s => -s*deriv h s/h s) (Icc 2 3) →
        (∀ s ≥ 3, -s*deriv h s/h s = p) → ∀ T ≥ (4:ℝ),
        let H := scalarWeightH g f T x
        let Z := normGradSqFun g (metricScalarAt g) x
        let χ := fun s : ℝ => Real.smoothTransition (4-s)
        h S*(1-χ S)*(1-ρ)*calibrationOperator g f (halfScalarWeight g) x +
          ((1-ρ)*(S/2)+χ S*D)*(deriv h S*H+deriv (deriv h) S*Z) +
          D*(h S*deriv χ S*H+(h S*deriv (deriv χ) S+2*deriv h S*deriv χ S)*Z) +
          C*θ*χ S*Real.sqrt Z*|deriv h S| + C*θ*h S*|deriv χ S| *Real.sqrt Z ≤
          -|deriv h S|/16 := by
  obtain ⟨t,F,ht,hF,hsmall⟩ :=
    original_signed_scalar_derivative_absorption_of_switching_band margin hC
  refine ⟨t,F,ht,hF,?_⟩
  intro x hx hs h3 S μ hratio p ρ D θ hp hp' hρ hD hθ h hh hpos hlow hmon htail T hT H Z χ
  obtain ⟨v,ν,hv,hON,hd,hu,hz,hrow⟩ := hsmall x hx hs (by linarith only [h3])
  have he : μ = ν := signedPrincipalSpectrum_eq g x _ v ν hv hON hd hu hz
  have hd' := signed_multiplier_derivative_bounds_of_monotone_slope hh hpos hlow hmon htail S
    (by linarith only [hs])
  have hl : 1/2 ≤ (1-ρ)*(S/2)+D := by
    nlinarith only [mul_nonneg (show 0 ≤ 1/2-ρ by linarith only [hρ])
      (show 0 ≤ S by linarith only [hs]),hs,hD]
  have hest := hrow (he ▸ hratio) T p _ _ _ hT hp' hl hd'.1
    ((le_max_left _ _).trans hd'.2.2.1)
  obtain ⟨hχ,h₁,h₂⟩ := signed_scalar_cutoff_left_jets S h3
  change χ S = 1 at hχ
  change deriv χ S = 0 at h₁
  change deriv (deriv χ) S = 0 at h₂
  simp only [hχ,h₁,h₂,sub_self,mul_zero,zero_mul,one_mul,mul_one,add_zero,zero_add,abs_zero]
  have hcost := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hC hθ) (Real.sqrt_nonneg Z))
    (abs_nonneg (deriv h S))
  linarith only [hest,hcost]

/-- Throughout 2 ≤ S ≤ 3 the scalar switch equals one with both derivatives zero.
For all admissible h and any nonnegative excess, the first power transition absorbs
the differentiated multiplier on the intrinsic small-ratio band. -/
theorem original_signed_power_transition_of_zero_avr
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
    {C : ℝ} (hC : 0 ≤ C) :
    ∃ t F : ℝ, 0 < t ∧ 11 ≤ F ∧ ∀ x, F ≤ f x → 2 ≤ metricScalarAt g x →
      metricScalarAt g x ≤ 3 →
      let S := metricScalarAt g x
      let μ := signedPrincipalSpectrum g x (potentialUnitNormal g f x)
      (μ 1+μ 2)/μ 0 ≤ t → ∀ p ρ D θ : ℝ, 0 < p → p ≤ 1 → ρ ≤ 1/2 → 0 ≤ D → θ ≤ 1 →
        ∀ h : ℝ → ℝ, ContDiff ℝ ∞ h → (∀ s, 0 < h s) → (∀ s ≤ 2, h s = 1) →
        MonotoneOn (fun s => -s*deriv h s/h s) (Icc 2 3) →
        (∀ s ≥ 3, -s*deriv h s/h s = p) → ∀ T ≥ (4:ℝ),
        let H := scalarWeightH g f T x
        let Z := normGradSqFun g (metricScalarAt g) x
        let χ := fun s : ℝ => Real.smoothTransition (4-s)
        h S*(1-χ S)*(1-ρ)*calibrationOperator g f (halfScalarWeight g) x +
          ((1-ρ)*(S/2)+χ S*D)*(deriv h S*H+deriv (deriv h) S*Z) +
          D*(h S*deriv χ S*H+(h S*deriv (deriv χ) S+2*deriv h S*deriv χ S)*Z) +
          C*θ*χ S*Real.sqrt Z*|deriv h S| + C*θ*h S*|deriv χ S| *Real.sqrt Z ≤
          -|deriv h S|/16 := by
  exact original_signed_power_transition_of_switching_band
    (margin := fun {_} hε => original_signed_cylinder_switch_margin_of_zero_avr W hdim hzero κ
      hcompare hreg hexclude hvol hLu hmin hline hcodim hsmooth hgeometry
      hcharts hCMZ hCN hex hCV hε) hC

end RicciFlow.VolumeDichotomy
