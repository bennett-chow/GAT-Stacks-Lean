/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.SignedIntrinsicCoreGerm
import RicciFlow.VolumeDichotomy.SignedUniversalRamp
import RicciFlow.VolumeDichotomy.SignedMaximum
import RicciFlow.VolumeDichotomy.HighPowerDensity

/-! # The signed maximum inequality on the actual horizontal curvature spectra -/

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
  {g : SmoothRiemannianMetric 𝓘(ℝ, E) M} {f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯}
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩


/-- The signed-core differential inequality passes to the actual joined weight on
the inner branch. The negative square uses the gradient of the intrinsic ratio,
and the mixed and quotient terms use the actual top and lower-trace gradients. -/
theorem intrinsic_signed_maximum_bound_of_core
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯)
    (hdim : Module.finrank ℝ E = 4) {x : M} {e : Fin 3 → TangentSpace 𝓘(ℝ, E) x}
    (G : PotentialSynchronousFrameAt g f x e) (hp : 0 < normGradSqFun g f x)
    (N A α D δ ρ ε : ℝ) (hρ : 0 < ρ) (hε : 0 < ε) {J : ℝ → ℝ}
    (hJ : SignedJoiningProfile ρ J) (ha : ∀ y, 0 < metricScalarAt g y) :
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
    μ x 2 < w x → w x ≠ 0 → b x/w x < 4*δ →
      SignedExteriorCoreAt g f hdim x G (μ x) N A α D →
      (1-metricScalarAt g x)*U x - signedScalarDriftAt g f U x ≤
        ((1-ρ)*(1-θ)+J (q x)-q x*θ)*calibrationOperator g f a x +
          θ*(R+D*(signedBandError (f x)+ε)) -
          a x*deriv (deriv J) (q x)*normGradSqFun g q x := by
  intro a μ w b c φ q θ U H K Z R hgap hw hinner hcore
  obtain ⟨W,B,hW,hwG,hbG,hεrow⟩ := hcore
  obtain ⟨v,hv,hrow⟩ := hεrow ε hε
  let T := signedCoreTest W B v (fun y => (hW y).ne') N A α
  have hT : (T : M → ℝ) =ᶠ[𝓝 x] φ :=
    signed_core_test_intrinsic_germ g f hdim G hp W B v _ N A α ε hgap hwG hbG hv
  have hge := synchronous_signed_spectral_germs g f hdim G hp hgap
  have hwe : (W : M → ℝ) =ᶠ[𝓝 x] w := hwG.trans (hge.mono fun _ h => h.1)
  have hbe : (B : M → ℝ) =ᶠ[𝓝 x] b := hbG.trans (hge.mono fun _ h => h.2.1)
  have hgrad {u u' : M → ℝ} (he : u =ᶠ[𝓝 x] u') : gradFun g u x = gradFun g u' x := by
    change metricSharp g x (mvfderiv 𝓘(ℝ, E) u x).toLinearMap =
      metricSharp g x (mvfderiv 𝓘(ℝ, E) u' x).toLinearMap
    congr 1
    ext v
    exact DifferentialGeometry.PDE.RicciFlow.mvfderiv_eventuallyEq_congr v he
  have hrow' : calibrationOperator g f T x ≤ R+D*(signedBandError (f x)+ε) := by
    dsimp only at hrow
    rw [hwe.self_of_nhds,hbe.self_of_nhds,hgrad hwe,hgrad hbe] at hrow
    exact hrow
  have han (y : M) : a y ≠ 0 := by
    change halfScalarWeight g y ≠ 0
    rw [halfScalarWeight_apply]
    exact div_ne_zero (ha y).ne' (by norm_num)
  let Q : C^∞⟮𝓘(ℝ, E), M; ℝ⟯ := ⟨fun y => T y/a y-(1-ρ),
    (T.contMDiff.div₀ a.contMDiff han).sub contMDiff_const⟩
  let jQ : C^∞⟮𝓘(ℝ, E), M; ℝ⟯ := ⟨fun y => J (Q y),hJ.smooth.contMDiff.comp Q.contMDiff⟩
  let U' := (1-ρ) • a+a*jQ
  have hQ : (Q : M → ℝ) =ᶠ[𝓝 x] q := hT.mono fun y hy => by
    change T y/a y-(1-ρ) = φ y/a y-(1-ρ)
    rw [hy]
  have hc := signedPrincipalSpectrum_continuousAt g f hdim hp
  have hbr := (((hc 1).add (hc 2)).div (hc 0) hw).eventually (gt_mem_nhds hinner)
  have hU : (U' : M → ℝ) =ᶠ[𝓝 x] U := by
    filter_upwards [hbr,hQ] with y hy hyQ
    change (1-ρ)*a y + a y*J (Q y) = (1-ρ)*a y+_
    rw [hyQ]
    change _ = (1-ρ)*a y+(if b y/w y < 4*δ then a y*J (q y) else 0)
    simp only [show b y/w y < 4*δ from hy,ite_true]
  have hident := calibrationOperator_eq_of_smooth_germ g f U'
    (U'.contMDiff.contMDiffAt.congr_of_eventuallyEq hU.symm) hU
  have hchain := calibrationOperator_signed_maximum g f a T han (1-ρ) hJ.smooth x
  change calibrationOperator g f U' x = ((1-ρ)*(1-deriv J (Q x))+J (Q x)-Q x*deriv J (Q x))*
    calibrationOperator g f a x + deriv J (Q x)*calibrationOperator g f T x -
      a x*deriv (deriv J) (Q x)*normGradSqFun g Q x at hchain
  have hnorm : normGradSqFun g Q x = normGradSqFun g q x := by
    rw [normGradSqFun_def,normGradSqFun_def,hgrad hQ]
  rw [hident,hQ.self_of_nhds,hnorm] at hchain
  have hθ := (signed_ramp_bounds (show 0 < ρ/4 by positivity) hJ.convex
    (hJ.smooth.differentiable (by simp)) hJ.left_zero hJ.right_id (q x)).1
  apply hchain.trans_le
  dsimp only [θ]
  linarith only [mul_le_mul_of_nonneg_left hrow' hθ]

end RicciFlow.VolumeDichotomy
