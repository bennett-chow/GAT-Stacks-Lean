/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.VolumeDichotomy.ModelCaloricPotential
import RicciFlow.VolumeDichotomy.CutoffScalarProfile

/-! # Heat residual and squared-gradient error of the actual cutoff -/
noncomputable section
open Set Filter DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow.Soliton
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [T2Space (TangentBundle I M)] [SigmaCompactSpace M] [ConnectedSpace M]
  {g : SmoothRiemannianMetric I M} {f : C^∞⟮I, M; ℝ⟯}

private theorem centered_as_affine (hn : normalizedGradientRicciSoliton g f)
    (hdim : Module.finrank ℝ E = 4) {Q : ℝ} (hQ : 0 < Q) (x y : M) (s : ℝ) :
    let a := Q / Real.sqrt (Q * f x)
    localSignCenteredPotential hn Q (f x) s y =
      a * scalarCanonicalPotential hn (s / Q) y + a * (2*(s/Q) - f x) := by
  rw [rescaled_centered_eq_heat hn hdim hQ]
  unfold scalarCanonicalHeat
  ring

/-- Exact residual of Uχ(F/L). This is evaluated on the scaled shrinker metric
and uses the original uncentered potential inside the cutoff. -/
theorem cutoffCenteredCoordinate_heat_residual (hn : normalizedGradientRicciSoliton g f)
    (hdim : Module.finrank ℝ E = 4) {Q s : ℝ} (hQ : 0 < Q) (hs : s < Q) (x y : M)
    {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) (L : ℝ) :
    let a := Q / Real.sqrt (Q * f x)
    let F := scalarCanonicalPotential hn (s / Q)
    let U := localSignCenteredPotential hn Q (f x) s y
    let G := localSignScaledMetric hn Q hQ s
    let v := cutoffCenteredCoordinate hn Q x χ L
    deriv (fun r => v r y) s - laplacian (LeviCivita G) G (v s) y =
      -(2/Q) * U * deriv χ (F y/L)/L -
      (2*a*deriv χ (F y/L)/L + U*deriv (deriv χ) (F y/L)/L^2) * normGradSqFun G F y := by
  intro a F U G v
  let b := fun r => a * (2*(r/Q)-f x)
  have hU (r : ℝ) (z : M) := centered_as_affine hn hdim hQ x z r
  have hsF := scaledPotential_forced_heat hn hdim hQ hs y
  let d := laplacian (LeviCivita G) G F y - 2/Q
  have hd : HasDerivAt (fun r => scalarCanonicalPotential hn (r/Q) y) d s := hsF
  have hU' := (hd.const_mul a).add
    (((((hasDerivAt_id s).div_const Q).const_mul 2).sub_const (f x)).const_mul a)
  have hcut := ((hχ.differentiable (by simp) (F y/L)).hasDerivAt).comp s (hd.div_const L)
  have he : ∀ r z, v r z =
      (a * scalarCanonicalPotential hn (r/Q) z + b r) *
        χ (scalarCanonicalPotential hn (r/Q) z / L) :=
    fun r z => congrArg (· * χ (scalarCanonicalPotential hn (r/Q) z / L)) (hU r z)
  have htime : deriv (fun r => v r y) s =
      (a*d + a*(2*(1/Q))) * χ (F y/L) +
        (a*F y+b s) * (deriv χ (F y/L) * (d/L)) := by
    rw [show (fun r => v r y) = _ from funext (fun r => he r y)]
    exact (hU'.mul hcut).deriv.trans (by dsimp only [Function.comp_apply,Pi.add_apply,id_eq,b,F])
  have hp : ContDiff ℝ ∞ (potentialCutoffProfile χ a (b s) L) :=
    ((contDiff_const.mul contDiff_id).add contDiff_const).mul
      (hχ.comp (contDiff_id.div_const L))
  have hF := scalarCanonicalPotential_smooth hn (s/Q)
  have hlap := laplacian_comp (LeviCivita G) G (hp.differentiable (by simp))
    (((contDiff_infty_iff_deriv.mp hp).2.differentiable (by simp)) (F y))
    (hF.mdifferentiable (by simp)) ((gradientFun_contMDiffAt G hF.contMDiffAt).mdifferentiableAt
      (by simp : ∞ ≠ 0))
  have hv : v s = fun z => potentialCutoffProfile χ a (b s) L (F z) := funext (he s)
  rw [htime,hv,hlap,
    potentialCutoffProfile_deriv hχ, potentialCutoffProfile_second hχ]
  simp only [gradient_eq_gradFun, ← normGradSqFun_def]
  rw [show U = a * F y + b s from hU s y]
  dsimp only [d,Function.comp_apply,id_eq,b,F]
  ring

/-- Spatial Gram entries for k=1 are squared gradient norms. This formula
controls the difference from the uncut coordinate at the same row and time. -/
theorem cutoffCenteredCoordinate_gradient (hn : normalizedGradientRicciSoliton g f)
    (hdim : Module.finrank ℝ E = 4) {Q : ℝ} (hQ : 0 < Q) (s : ℝ) (x y : M)
    {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) (L : ℝ) :
    let a := Q / Real.sqrt (Q * f x)
    let F := scalarCanonicalPotential hn (s / Q)
    let U := localSignCenteredPotential hn Q (f x) s y
    let G := localSignScaledMetric hn Q hQ s
    normGradSqFun G (cutoffCenteredCoordinate hn Q x χ L s) y =
      (a * χ (F y/L) + U * deriv χ (F y/L)/L)^2 * normGradSqFun G F y := by
  intro a F U G
  let b := a * (2*(s/Q)-f x)
  let P := potentialCutoffProfile χ a b L
  have hp : ContDiff ℝ ∞ P := ((contDiff_const.mul contDiff_id).add contDiff_const).mul
    (hχ.comp (contDiff_id.div_const L))
  have hF := scalarCanonicalPotential_smooth hn (s/Q)
  have hu (z : M) := centered_as_affine hn hdim hQ x z s
  have he : cutoffCenteredCoordinate hn Q x χ L s = fun z => P (F z) :=
    funext fun z => congrArg (· * χ (F z/L)) (hu z)
  rw [he]
  simp only [normGradSqFun_def, ← gradient_eq_gradFun]
  rw [gradientFun_comp G ((hp.differentiable (by simp)) _) ((hF.mdifferentiable (by simp)) y)]
  simp only [map_smul,smul_apply,smul_eq_mul]
  rw [show deriv P (F y) = _ from potentialCutoffProfile_deriv hχ a b L (F y),
    show U = a * F y + b from hu y]
  ring

end RicciFlow.VolumeDichotomy
