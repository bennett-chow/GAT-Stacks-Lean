/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.SignedIntrinsicMaximum
import RicciFlow.VolumeDichotomy.SignedCoreRatioNeighborhood
import RicciFlow.VolumeDichotomy.SignedIntrinsicTopFloor
import RicciFlow.VolumeDichotomy.SignedUniversalRamp
import RicciFlow.VolumeDichotomy.SignedMaximum
import RicciFlow.VolumeDichotomy.HighPowerDensity

/-! # Uniform intrinsic joined-weight differential inequality on the original shrinker -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory ProbabilityTheory DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.PDE.RicciFlow.Soliton
open scoped Manifold ContDiff Topology Matrix Matrix.Norms.Frobenius BigOperators
namespace RicciFlow.VolumeDichotomy

variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]
  [SigmaCompactSpace M] [ConnectedSpace M] [T2Space (TangentBundle 𝓘(ℝ, E) M)]
  {g : SmoothRiemannianMetric 𝓘(ℝ, E) M} {f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯}
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The original four-dimensional geometry supplies the joined-weight differential
inequality on its intrinsic inner ratio band. The width is fixed before all the
core parameters, and the error constant before the point, ramp and regularizer. -/
theorem original_signed_maximum_on_inner_ratio_of_zero_avr
    (hn : normalizedGradientRicciSoliton g f) (hdim : Module.finrank ℝ E = 4)
    {o : M} (hzero : BallVolumeRatioLimit g o 0)
    (κ : M → Kernel ℝ M) [∀ x, IsMarkovKernel (κ x)]
    (hcompare : PositiveSourceDuhamelComparisonStatement hn (fun x t => κ x t))
    (hreg : ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ LiWangRegularityStatement hn (fun x t => κ x t) ε)
    (hexclude : ZeroAVRCylinderExclusionStatement hn) (hPDE : AmbientSolitonCurvatureEquation g f)
    (hvol : ∃ c : ℝ, 0 < c ∧ ∀ t < 1, ScalarBallNoncollapse (scalarCanonicalMetric hn t) c) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ ∈ Ioc 0 δ₀, ∀ N A α : ℝ, 0 ≤ α →
      ∃ F D : ℝ, 11 ≤ F ∧ 0 < D ∧ ∀ x, F ≤ f x → metricScalarAt g x ≤ 5 →
        let μx := signedPrincipalSpectrum g x (potentialUnitNormal g f x)
        (μx 1+μx 2)/μx 0 < 4*δ →
        ∃ (v : Module.Basis (Fin 4) ℝ (TangentSpace 𝓘(ℝ, E) x))
          (G : PotentialSynchronousFrameAt g f x (fun i => v i.succ)),
          v 0 = potentialUnitNormal g f x ∧
          (∀ i j, g.inner x (v i) (v j) = if i=j then 1 else 0) ∧
          pointwiseHorizontalHodgeMatrix g x (fun i => v i.succ) = Matrix.diagonal μx ∧
          ∀ ρ ε : ℝ, 0 < ρ → 0 < ε → ∀ J : ℝ → ℝ, SignedJoiningProfile ρ J →
            let a := halfScalarWeight g
            let μ := fun y => signedPrincipalSpectrum g y (potentialUnitNormal g f y)
            let w := fun y => μ y 0
            let b := fun y => μ y 1+μ y 2
            let c := fun y => μ y 2-μ y 1
            let φ := fun y => w y-(N+2*w y)*b y+A*(b y)^2/w y+α*Real.sqrt ((c y)^2+ε^2)
            let q := fun y => φ y/a y-(1-ρ)
            let θ := deriv J (q x)
            let U := fun y => (1-ρ)*a y+signedJoinedExcess (μ y) (a y) N A α ρ δ ε J
            let H := horizontalHodgeSectionalMatrix g G.horizontal
            let K := ∑ i, ∑ j ∈ Finset.univ.erase (0:Fin 3),
              (mvfderiv 𝓘(ℝ, E) (fun y => H y j 0) x (signedDifferentiationFrame g hdim x i x))^2 /
                (w x-μ x j)
            let Z := gradFun g b x - (b x/w x) • gradFun g w x
            let R := signedCorePolynomial (w x) (b x) (c x) K N A α
              (g.inner x (gradFun g w x) (gradFun g b x)) (g.inner x Z Z)
            (1-metricScalarAt g x)*U x - signedScalarDriftAt g f U x ≤
              ((1-ρ)*(1-θ)+J (q x)-q x*θ)*calibrationOperator g f a x +
              θ*(R+D*(signedBandError (f x)+ε)) -
                a x*deriv (deriv J) (q x)*normGradSqFun g q x := by
  obtain ⟨m,hm,hscalar⟩ := scalar_lower_bound_of_zero_avr_at_center hn hdim hzero κ
    hcompare hreg hexclude
  obtain ⟨b,Fw,hb,_,hwfloor⟩ := original_intrinsic_top_gap_floor_of_zero_avr hn hdim hzero κ
    hcompare hreg hexclude hvol
  obtain ⟨δ₀,hδ,hcore⟩ := original_signed_core_on_inner_ratio_of_zero_avr hn hdim hzero κ
    hcompare hreg hexclude hPDE hvol
  refine ⟨δ₀,hδ,?_⟩
  intro δ hd N A α hα
  obtain ⟨Fc,D,hFc,hD,hdata⟩ := hcore δ hd N A α hα
  refine ⟨max Fc Fw,D,hFc.trans (le_max_left _ _),hD,?_⟩
  intro x hx hs μx hratio
  obtain ⟨v,G,hv,hON,hdg,hgap,hbound⟩ := hdata x ((le_max_left _ _).trans hx) hs hratio.le
  obtain ⟨hp,_,hw,_,_⟩ := hwfloor x ((le_max_right _ _).trans hx) hs
  have hw' : μx 0 ≠ 0 := by
    change 4*b ≤ μx 0 at hw
    exact ne_of_gt (by linarith only [hb,hw])
  refine ⟨v,G,hv,hON,hdg,?_⟩
  intro ρ ε hρ hε J hJ
  exact intrinsic_signed_maximum_bound_of_core g f hdim G hp N A α D δ ρ ε hρ hε hJ
    (fun y => hm.trans_le (hscalar y)) hgap hw' hratio hbound

end RicciFlow.VolumeDichotomy
