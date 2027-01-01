/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.SignedExteriorDensityInnerCost
import RicciFlow.VolumeDichotomy.SignedExteriorDensityOuterMargin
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
theorem original_joined_exterior_scalar_regions_of_switching_band
    (hdim : Module.finrank ℝ E = 4) {p : M} (hzero : BallVolumeRatioLimit g p 0)
    (κ : M → Kernel ℝ M) [∀ y, IsMarkovKernel (κ y)]
    (hcompare : PositiveSourceDuhamelComparisonStatement hn (fun y t => κ y t))
    (hreg : ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ LiWangRegularityStatement hn (fun y t => κ y t) ε)
    (hexclude : ZeroAVRCylinderExclusionStatement hn)
    (hvol : ∃ η : ℝ, 0 < η ∧ ∀ t < 1, ScalarBallNoncollapse (scalarCanonicalMetric hn t) η)
    (margin : SignedScalarSwitchingBand g f)
    {C K : ℝ} (hC : 0 ≤ C) (hK : 0 ≤ K) (α : ℝ) :
    ∃ t p₀ d : ℝ, 0 < t ∧ 0 < p₀ ∧ 0 < d ∧ ∀ p : ℝ, 0 < p → p ≤ p₀ →
      ∀ᶠ P : ℝ in atTop,
      let ρ := 1/Real.sqrt P
      let δ := 1/(Real.sqrt P)^3
      ∃ F : ℝ, 11 ≤ F ∧ 3*δ < t ∧ ∀ J : ℝ → ℝ, SignedJoiningProfile ρ J →
        ∀ x, F ≤ f x → metricScalarAt g x ≤ 4 → ∀ A ∈ Icc 0 (K*P), ∀ ε ∈ Ioc 0 δ,
        let S := metricScalarAt g
        let μ := fun y => signedPrincipalSpectrum g y (potentialUnitNormal g f y)
        let a := halfScalarWeight g
        let U := fun y => (1-ρ)*a y+signedJoinedExcess (μ y) (a y) P A α ρ δ ε J
        let QU := (1-S x)*U x-signedScalarDriftAt g f U x
        let z := Real.sqrt (normGradSqFun g S x)
        let θ := signedJoinedSlope (μ x) (a x) P A α ρ δ ε J
        let χ := fun s : ℝ => Real.smoothTransition (4-s)
        let ratio := (μ x 1+μ x 2)/μ x 0
        ∀ h : ℝ → ℝ, ContDiff ℝ ∞ h → (∀ s, 0 < h s) → (∀ s ≤ 2, h s = 1) →
        MonotoneOn (fun s => -s*deriv h s/h s) (Icc 2 3) →
        (∀ s ≥ 3, -s*deriv h s/h s = p) → ∀ T ≥ (4:ℝ),
        let density := scalarCollarExteriorDensity g f h J P A α ρ δ ε T x
        (ratio ≤ t → density+C*θ*χ (S x)*z*|deriv h (S x)|+
          C*θ*h (S x)*|deriv χ (S x)| *z ≤ h (S x)*χ (S x)*QU) ∧
        (t ≤ ratio → density ≤ -d*h (S x)) := by
  obtain ⟨t,ht,hinner⟩ := original_signed_exterior_density_inner_scalar_cost_of_switching_band
    hdim hzero κ hcompare hreg hexclude hvol margin hC hK α
  obtain ⟨d,p₀,Fo,hd,hp₀,_,houter⟩ := original_exterior_scalar_density_outer_margin_of_zero_avr
    hn hdim hzero κ hcompare hreg hexclude hvol ht
  refine ⟨t,min p₀ 1,d,ht,lt_min hp₀ one_pos,hd,?_⟩
  intro p hp hp'
  have hρ : Tendsto (fun N : ℝ => 1/Real.sqrt N) atTop (𝓝 0) := by
    simpa only [one_div,Function.comp_def] using tendsto_inv_atTop_zero.comp Real.tendsto_sqrt_atTop
  have hδ : Tendsto (fun N : ℝ => 3*(1/(Real.sqrt N)^3)) atTop (𝓝 0) := by
    simpa only [div_pow,one_pow,zero_pow (by decide : 3 ≠ 0),mul_zero] using
      (tendsto_const_nhds (x := (3:ℝ))).mul (hρ.pow 3)
  filter_upwards [hinner p hp (hp'.trans (min_le_right _ _)),houter,
    hδ.eventually (gt_mem_nhds ht)] with P hi ho hgap
  intro ρ δ
  obtain ⟨Fi,hFi,hlocal⟩ := hi
  refine ⟨max Fi Fo,hFi.trans (le_max_left _ _),hgap,?_⟩
  intro J hJ x hfx hs A hA ε hε S μ a U QU z θ χ ratio h hh hpos hlow hmon htail T hT density
  obtain ⟨hfi,hfo⟩ := max_le_iff.mp hfx
  exact ⟨fun hr => hlocal J hJ x hfi hs hr A hA ε hε h hh hpos hlow hmon htail T hT,
    fun hr => ho x hfo hs hr A α ε J p hp (hp'.trans (min_le_left _ _)) h hh hpos hlow
      hmon htail T hT⟩

/-- One ratio threshold and one scalar exponent range work on the entire
exterior. The inner branch pays the true differentiated scalar cutoffs, and the
outer branch has a strict negative margin for that same profile and test. -/
theorem original_joined_exterior_scalar_regions_of_zero_avr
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
    ∃ t p₀ d : ℝ, 0 < t ∧ 0 < p₀ ∧ 0 < d ∧ ∀ p : ℝ, 0 < p → p ≤ p₀ →
      ∀ᶠ P : ℝ in atTop,
      let ρ := 1/Real.sqrt P
      let δ := 1/(Real.sqrt P)^3
      ∃ F : ℝ, 11 ≤ F ∧ 3*δ < t ∧ ∀ J : ℝ → ℝ, SignedJoiningProfile ρ J →
        ∀ x, F ≤ f x → metricScalarAt g x ≤ 4 → ∀ A ∈ Icc 0 (K*P), ∀ ε ∈ Ioc 0 δ,
        let S := metricScalarAt g
        let μ := fun y => signedPrincipalSpectrum g y (potentialUnitNormal g f y)
        let a := halfScalarWeight g
        let U := fun y => (1-ρ)*a y+signedJoinedExcess (μ y) (a y) P A α ρ δ ε J
        let QU := (1-S x)*U x-signedScalarDriftAt g f U x
        let z := Real.sqrt (normGradSqFun g S x)
        let θ := signedJoinedSlope (μ x) (a x) P A α ρ δ ε J
        let χ := fun s : ℝ => Real.smoothTransition (4-s)
        let ratio := (μ x 1+μ x 2)/μ x 0
        ∀ h : ℝ → ℝ, ContDiff ℝ ∞ h → (∀ s, 0 < h s) → (∀ s ≤ 2, h s = 1) →
        MonotoneOn (fun s => -s*deriv h s/h s) (Icc 2 3) →
        (∀ s ≥ 3, -s*deriv h s/h s = p) → ∀ T ≥ (4:ℝ),
        let density := scalarCollarExteriorDensity g f h J P A α ρ δ ε T x
        (ratio ≤ t → density+C*θ*χ (S x)*z*|deriv h (S x)|+
          C*θ*h (S x)*|deriv χ (S x)| *z ≤ h (S x)*χ (S x)*QU) ∧
        (t ≤ ratio → density ≤ -d*h (S x)) := by
  exact original_joined_exterior_scalar_regions_of_switching_band
    hdim hzero κ hcompare hreg hexclude hvol
    (margin := fun {_} hε => original_signed_cylinder_switch_margin_of_zero_avr W hdim hzero κ
      hcompare hreg hexclude hvol hLu hmin hline hcodim hsmooth hgeometry
      hcharts hCMZ hCN hex hCV hε) hC hK α

end RicciFlow.VolumeDichotomy
