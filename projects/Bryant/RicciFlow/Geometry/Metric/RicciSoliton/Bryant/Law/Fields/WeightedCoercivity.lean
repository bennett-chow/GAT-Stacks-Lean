/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.End.LawCorrection
import DifferentialGeometry.Analysis.Integration.WeightedLaplacian

/-! # A weighted Poincaré inequality for compactly supported tangent sections

The divergence of `exp(f) |V|² ∇f` and the identity `Δf + |∇f|² = 1` give
an exhaustion-independent estimate already using only the derivative in the
gradient direction. This supplies coercivity for the zero Dirichlet energy.
-/

noncomputable section
open Bundle Filter Set Manifold MeasureTheory
open scoped Topology Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Integral.DivergenceTheorem

namespace BryantBlueprint

local notation "I₄" => 𝓘(ℝ, Euc 4)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (Euc 4) M]
  [IsManifold I₄ ∞ M] [T3Space M] [SigmaCompactSpace M] {g : SmoothRiemannianMetric I₄ M}
  {f : C^∞⟮I₄, M; ℝ⟯}
local notation "Vec" => Cₛ^∞⟮I₄; Euc 4, (TangentSpace I₄ : M → Type _)⟯
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The weighted squared norm of a test section is controlled by its directional
energy along the outward potential gradient. -/
theorem PositiveSolitonChart.weighted_directional_poincare (h : PositiveSolitonChart g f)
    (V : Vec) (hV : HasCompactSupport V) :
    ∫ x, Real.exp (f x) * g.inner x (V x) (V x) ∂(riemannianVolumeMeasure I₄ M g) ≤
      4 * ∫ x, Real.exp (f x) * g.inner x ((LeviCivita g) V x (gradFun g f x))
        ((LeviCivita g) V x (gradFun g f x)) ∂(riemannianVolumeMeasure I₄ M g) := by
  classical
  let μ := riemannianVolumeMeasure I₄ M g
  let X := gradG g f
  let D := smoothNablaAlong g X V
  let e := fun x => Real.exp (f x)
  have he : ContMDiff I₄ 𝓘(ℝ, ℝ) ∞ e := Real.contDiff_exp.contMDiff.comp f.contMDiff
  let q := vectorPairing g V V
  let w := fun x => e x * q x
  let d := fun x => e x * vectorPairing g D D x
  have hw : ContMDiff I₄ 𝓘(ℝ, ℝ) ∞ w := he.mul q.contMDiff
  let Y := smoothSmul (I := I₄) w hw X
  have hzero (x : M) (hx : x ∉ tsupport V) : V x = 0 := image_eq_zero_of_notMem_tsupport hx
  have hdz (x : M) (hx : x ∉ tsupport V) : D x = 0 := by
    let cov := LeviCivita g
    have hlocal : ∀ᶠ y in 𝓝 x, V y = (0 : TangentSpace I₄ y) :=
      Filter.eventually_of_mem ((isClosed_tsupport V).isOpen_compl.mem_nhds hx)
        (fun y hy => hzero y hy)
    have hcov := cov.isCovariantDerivativeOnUniv.congr_of_eventuallyEq
      V.mdifferentiableAt ((0 : Vec).mdifferentiableAt (x := x)) Filter.univ_mem hlocal
    change (cov V x) (X x) = 0
    exact congrArg (fun L : TangentSpace I₄ x →L[ℝ] TangentSpace I₄ x => L (X x))
      (hcov.trans (congrFun cov.zero x))
  have hws : HasCompactSupport w :=
    HasCompactSupport.of_support_subset_isCompact hV fun x hx => by
      by_contra hn
      exact hx (by simp [w, q, vectorPairing, hzero x hn])
  have hds : HasCompactSupport d :=
    HasCompactSupport.of_support_subset_isCompact hV fun x hx => by
      by_contra hn
      exact hx (by simp [d, vectorPairing, hdz x hn])
  have hYs : HasCompactSupport Y :=
    HasCompactSupport.of_support_subset_isCompact hV fun x hx => by
      by_contra hn
      exact hx (by change w x • X x = 0; simp [w, q, vectorPairing, hzero x hn])
  have hwi : Integrable w μ :=
    Continuous.integrable_of_hasCompactSupport_riemannianVolumeMeasure g hw.continuous hws
  have hdi : Integrable d μ := Continuous.integrable_of_hasCompactSupport_riemannianVolumeMeasure g
    (he.continuous.mul (vectorPairing g D D).contMDiff.continuous) hds
  have hYi : Integrable (divergenceG g Y) μ :=
    Continuous.integrable_of_hasCompactSupport_riemannianVolumeMeasure g
      (divergence_g_contMDiff g Y).continuous (hasCompactSupport_divergence_g g hYs)
  have hdiv (x : M) : divergenceG g Y x = w x + 2 * e x * g.inner x (D x) (V x) := by
    have hacte : tangentSectionAction X e x = e x * tangentSectionAction X f x := by
      have hd := (Real.hasDerivAt_exp (f x)).hasFDerivAt.hasMFDerivAt.comp x
        ((f.contMDiff x).mdifferentiableAt (by simp)).hasMFDerivAt
      change mfderiv I₄ 𝓘(ℝ, ℝ) (Real.exp ∘ (f : M → ℝ)) x (X x) = _
      rw [hd.mfderiv]
      change tangentSectionAction X f x * e x = _
      ring
    have hactq : tangentSectionAction X q x = 2 * g.inner x (D x) (V x) := by
      have hc := (LeviCivita_isMetricCompatible g).mvfderiv_inner (X x)
        V.mdifferentiableAt V.mdifferentiableAt
      change mvfderiv I₄ (fun y => g.inner y (V y) (V y)) x (X x) = _
      rw [hc, g.symm x (V x)]
      change g.inner x (D x) (V x) + g.inner x (D x) (V x) = _
      ring
    have hX : divergenceG g X x + tangentSectionAction X f x = 1 := by
      rw [tangentSectionAction_eq_inner_grad_g]
      change ΔG g f x + g.inner x (gradFun g f x) (gradFun g f x) = 1
      have htr := (laplacian_levi_eq g f.contMDiff x).symm.trans (h.laplacian_potential x)
      exact (congrArg (· + g.inner x (gradFun g f x) (gradFun g f x)) htr).trans
        (h.hamilton x)
    rw [show Y = smoothSmul (I := I₄) w hw X from rfl, divergence_g_smoothSmul]
    change w x * divergenceG g X x + tangentSectionAction X (e * (q : M → ℝ)) x = _
    rw [tangentSectionAction_mul X he q.contMDiff, hacte, hactq]
    dsimp only [w]
    nlinarith only [congrArg (fun z : ℝ => e x * q x * z) hX]
  have hp (x : M) : w x ≤ 2 * divergenceG g Y x + 4 * d x := by
    have hs := metric_inner_self_nonneg g x (V x + (2 : ℝ) • D x)
    simp only [map_add, add_apply, map_smul, smul_apply, smul_eq_mul,
      g.symm x (V x) (D x)] at hs
    rw [hdiv]
    change e x * g.inner x (V x) (V x) ≤
      2 * (e x * g.inner x (V x) (V x) + 2 * e x * g.inner x (D x) (V x)) +
        4 * (e x * g.inner x (D x) (D x))
    nlinarith only [mul_nonneg (Real.exp_pos (f x)).le hs]
  have hle := integral_mono hwi ((hYi.const_mul 2).add (hdi.const_mul 4)) hp
  change ∫ x, w x ∂μ ≤ ∫ x, 2 * divergenceG g Y x + 4 * d x ∂μ at hle
  rw [integral_add (hYi.const_mul 2) (hdi.const_mul 4), integral_const_mul,
    integral_const_mul, integral_divergence_eq_zero_of_hasCompactSupport g Y hYs,
    mul_zero, zero_add] at hle
  exact hle

/-- The normalized complete soliton specialization. -/
theorem NormalizedSmoothSoliton.weighted_directional_poincare (h : NormalizedSmoothSoliton g f)
    (V : Vec) (hV : HasCompactSupport V) :
    ∫ x, Real.exp (f x) * g.inner x (V x) (V x) ∂(riemannianVolumeMeasure I₄ M g) ≤
      4 * ∫ x, Real.exp (f x) * g.inner x ((LeviCivita g) V x (gradFun g f x))
        ((LeviCivita g) V x (gradFun g f x)) ∂(riemannianVolumeMeasure I₄ M g) :=
  h.toChart.weighted_directional_poincare V hV

end BryantBlueprint
