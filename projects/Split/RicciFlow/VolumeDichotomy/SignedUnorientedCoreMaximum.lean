/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.SignedInnerTopDomain
import RicciFlow.VolumeDichotomy.SignedRotationEveryGerm
import RicciFlow.VolumeDichotomy.SignedGeometricCoreCoercivity
import RicciFlow.VolumeDichotomy.SignedPrincipalEnergyTransfer
import RicciFlow.VolumeDichotomy.SignedOriginalJoinedMaximum
import RicciFlow.VolumeDichotomy.SignedIntrinsicTopFloor
import RicciFlow.VolumeDichotomy.SignedUniformTopDomain
import RicciFlow.VolumeDichotomy.SignedIntrinsicSpectrum
import RicciFlow.VolumeDichotomy.SignedScalarReactionBound

/-! # The coercive joined inequality on the actual unoriented top line -/
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.PDE.RicciFlow.Soliton
open DifferentialGeometry.Geometry.Connection
open scoped Manifold ContDiff Topology BigOperators Matrix Matrix.Norms.Frobenius
namespace RicciFlow.VolumeDichotomy
variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]
  [SigmaCompactSpace M] [ConnectedSpace M] [T2Space (TangentBundle 𝓘(ℝ, E) M)]
  {g : SmoothRiemannianMetric 𝓘(ℝ, E) M} {f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯}
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Combining the actual core operator, rotation and parameter choice gives the
coercive joined differential inequality for every physical principal-line germ.
The two signed divergence contributions remain visible for integration. -/
theorem original_signed_unoriented_coercive_maximum_of_zero_avr
    (hn : normalizedGradientRicciSoliton g f) (hdim : Module.finrank ℝ E = 4)
    {o : M} (hzero : BallVolumeRatioLimit g o 0)
    (κ : M → Kernel ℝ M) [∀ x, IsMarkovKernel (κ x)]
    (hcompare : PositiveSourceDuhamelComparisonStatement hn (fun x t => κ x t))
    (hreg : ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ LiWangRegularityStatement hn (fun x t => κ x t) ε)
    (hexclude : ZeroAVRCylinderExclusionStatement hn)
    (hvol : ∃ c : ℝ, 0 < c ∧ ∀ t < 1, ScalarBallNoncollapse (scalarCanonicalMetric hn t) c)
    (hPDE : AmbientSolitonCurvatureEquation g f)
    {C : ℝ} (hC : 0 ≤ C) :
    ∃ K₁ K₂ α d : ℝ, 0 < K₁ ∧ 0 < K₂ ∧ 0 < α ∧ 0 < d ∧ ∀ᶠ N : ℝ in atTop,
      let ρ := 1/Real.sqrt N
      let δ := 1/(Real.sqrt N)^3
      let k := K₁*N
      let A := K₂*N
      ∃ F B : ℝ, 11 ≤ F ∧ 0 < B ∧ ∀ x, F ≤ f x → metricScalarAt g x ≤ 5 →
        let μ := fun y => signedPrincipalSpectrum g y (potentialUnitNormal g f y)
        let a := halfScalarWeight g
        let w := fun y => μ y 0
        let b := fun y => μ y 1+μ y 2
        let c := fun y => μ y 2-μ y 1
        b x/w x < 4*δ → ∀ (n ν : SmoothTangentField (I := 𝓘(ℝ, E)) (M := M))
          (w' : C^∞⟮𝓘(ℝ, E), M; ℝ⟯), BianchiActualPrincipalGerm g f x ν n →
          (w' : M → ℝ) =ᶠ[𝓝 x] w → ∀ ε > (0:ℝ), ∀ J : ℝ → ℝ, SignedJoiningProfile ρ J →
          let e := signedDifferentiationFrame g hdim x
          let X := Real.sqrt (∑ i, g.inner x (metricCov g (fun y => n y) x (e i x))
            (metricCov g (fun y => n y) x (e i x)))
          let Z := gradFun g b x-(b x/w x) • gradFun g w x
          let Y := Real.sqrt (g.inner x Z Z)
          let φ := fun y => w y-(N+2*w y)*b y+A*(b y)^2/w y+α*Real.sqrt ((c y)^2+ε^2)
          let q := fun y => φ y/a y-(1-ρ)
          let θ := deriv J (q x)
          let U := fun y => (1-ρ)*a y+signedJoinedExcess (μ y) (a y) N A α ρ δ ε J
          let Qa := calibrationOperator g f a x
          let QU := (1-metricScalarAt g x)*U x-signedScalarDriftAt g f U x
          let om := 4*(w x)^2-k*b x/w x
          let mixed := g.inner x (gradFun g w x) (gradFun g b x)
          QU ≤ ((1-ρ)*(1-θ)+J (q x)-q x*θ)*Qa-a x*deriv (deriv J) (q x)*normGradSqFun g q x +
            θ*(4*mixed-om*b x-
              C*(X^2+(1+k)*X*Y+|b x| * X+|b x| * Y+(b x)^2+c x)-
              d*(k*(b x)^2+A*Y^2+N*X^2+α*c x)+B*(signedBandError (f x)+ε)) := by
  obtain ⟨K₁,K₂,α,d,h₁,h₂,hα,hd,hcoef⟩ := original_signed_core_coercive_on_ratio_of_zero_avr
    hn hdim hzero κ hcompare hreg hexclude hvol hC
  obtain ⟨δ₁,hδ₁,hmax⟩ := original_signed_maximum_on_inner_ratio_of_zero_avr hn hdim hzero κ
    hcompare hreg hexclude hPDE hvol
  obtain ⟨γ,δ₂,hγ,hδ₂,hgeom⟩ := original_inner_ratio_top_domain_of_zero_avr hn hdim hzero κ
    hcompare hreg hexclude hvol
  have hρ : Tendsto (fun N : ℝ => 1/Real.sqrt N) atTop (𝓝 0) := by
    simpa only [one_div,Function.comp_def] using tendsto_inv_atTop_zero.comp Real.tendsto_sqrt_atTop
  have hdlim : Tendsto (fun N : ℝ => 1/(Real.sqrt N)^3) atTop (𝓝 0) := by
    simpa only [div_pow,one_pow,zero_pow (by decide : 3 ≠ 0)] using hρ.pow 3
  refine ⟨K₁,K₂,α,d,h₁,h₂,hα,hd,?_⟩
  filter_upwards [hcoef,hdlim.eventually (gt_mem_nhds (lt_min hδ₁ hδ₂)),
    eventually_gt_atTop (0:ℝ)] with N hpol hsmall hN
  let ρ := 1/Real.sqrt N
  let δ := 1/(Real.sqrt N)^3
  let k := K₁*N
  let A := K₂*N
  have hpδ : 0 < δ := by dsimp only [δ]; positivity
  have hpρ : 0 < ρ := by dsimp only [ρ]; positivity
  obtain ⟨Fc,D,hFc,hD,hnum⟩ := hpol
  obtain ⟨Fm,L,_,hL,hop⟩ := hmax δ ⟨hpδ,hsmall.le.trans (min_le_left _ _)⟩ N A α hα.le
  obtain ⟨Fg,_,hdom⟩ := hgeom δ ⟨hpδ,hsmall.le.trans (min_le_right _ _)⟩
  refine ⟨max Fc (max Fm Fg),D+L,hFc.trans (le_max_left _ _),by positivity,?_⟩
  intro x hf hs μ a w b c hr n ν w' hpr hw ε hε J hJ e X Z Y φ q θ U Qa QU om mixed
  have hfx := (le_max_left _ _).trans hf
  obtain ⟨hm,hg⟩ := max_le_iff.mp ((le_max_right _ _).trans hf)
  obtain ⟨v,G,_,_,he,hQ⟩ := hop x hm hs hr
  obtain ⟨hgap,hproj⟩ := hdom x hg hs hr.le
  obtain ⟨u,_,hu,hue⟩ := exists_horizontal_unit_top_field g f x _ G (μ x) 0
    (G.hodge_center.trans he) (fun j hj => by linarith only [hgap j hj,hγ]) (hproj v G he)
  have hpot : 0 < normGradSqFun g f x := by linarith only [hn.2.2 x,hs,hFc,hfx]
  have hsgn := signed_principal_field_germ_eq_or_neg hdim x hpot ν n hpr G u w' hw hue
  let t := topCoefficientsField G.horizontal u
  let H := horizontalHodgeSectionalMatrix g G.horizontal
  let K := ∑ i, ∑ j ∈ Finset.univ.erase (0:Fin 3),
    (mvfderiv 𝓘(ℝ, E) (fun y => H y j 0) x (e i x))^2/(w x-μ x j)
  have hsame : Real.sqrt (∑ i, g.inner x (metricCov g (fun y => t y) x (e i x))
      (metricCov g (fun y => t y) x (e i x))) = X := by
    apply congrArg Real.sqrt
    apply Finset.sum_congr rfl
    exact fun i _ => signed_principal_covariant_energy_congr g n t x hsgn (e i x)
  let R := signedCorePolynomial (w x) (b x) (c x) K N A α mixed (g.inner x Z Z)
  let cost := C*(X^2+(1+k)*X*Y+|b x| * X+|b x| * Y+(b x)^2+c x)
  let neg := d*(k*(b x)^2+A*Y^2+N*X^2+α*c x)
  let ef := signedBandError (f x)
  have hpol' := hnum x hfx hs hr.le v G he u hu hue
  dsimp only at hpol'
  rw [hsame] at hpol'
  change R+om*b x-4*mixed+cost ≤ -d*(k*(b x)^2+A*Y^2+N*X^2+α*c x)+D*ef^2 at hpol'
  rw [neg_mul] at hpol'
  change R+om*b x-4*mixed+cost ≤ -neg+D*ef^2 at hpol'
  have hjoin := hQ ρ ε hpρ hε J hJ
  change QU ≤ ((1-ρ)*(1-θ)+J (q x)-q x*θ)*Qa +
    θ*(R+L*(ef+ε))-a x*deriv (deriv J) (q x)*normGradSqFun g q x at hjoin
  have he₀ : 0 ≤ ef := inv_nonneg.mpr (Real.sqrt_nonneg _)
  have he₁ : ef ≤ 1 := by
    have h11 := hFc.trans hfx
    apply (inv_le_one₀ (Real.sqrt_pos.mpr (by linarith only [h11] : 0 < 1+f x))).mpr
    exact Real.one_le_sqrt.mpr (by linarith only [h11])
  have herr := mul_le_mul_of_nonneg_left he₁ he₀
  have hpay : R+L*(ef+ε) ≤ 4*mixed-om*b x-cost-neg+(D+L)*(ef+ε) := by
    nlinarith only [hpol',mul_le_mul_of_nonneg_left herr hD.le,mul_nonneg hD.le hε.le]
  have hθ := (signed_ramp_bounds (show 0 < ρ/4 by positivity) hJ.convex
    (hJ.smooth.differentiable (by simp)) hJ.left_zero hJ.right_id (q x)).1
  change QU ≤ _-a x*deriv (deriv J) (q x)*normGradSqFun g q x +
    θ*(4*mixed-om*b x-cost-neg+(D+L)*(ef+ε))
  linarith only [hjoin,mul_le_mul_of_nonneg_left hpay hθ]

end RicciFlow.VolumeDichotomy
