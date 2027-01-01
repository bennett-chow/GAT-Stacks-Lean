/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import DifferentialGeometry.Geometry.Connection.LeviCivita.Defs
import DifferentialGeometry.Geometry.Connection.ChartBridge.Scalar.Gradient
import RicciFlow.VolumeDichotomy.PositiveSourceSaturationProfile
import DifferentialGeometry.Geometry.Operator.Gradient.Regularity
import DifferentialGeometry.Geometry.Operator.Gradient.NormSquared

/-! # Pointwise heat calculus with smooth spatial rows and time-line derivatives -/
noncomputable section
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open scoped Manifold ContDiff
namespace RicciFlow.VolumeDichotomy
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

omit [FiniteDimensional ℝ E] in
/-- Square completion in the actual metric. No sign condition on the cutoff
value is needed, and no upper bound on the untruncated gradient is assumed. -/
theorem positiveSourceSaturation_metric_square
    (g : SmoothRiemannianMetric I M) (x : M) (v w : TangentSpace I x)
    (z : ℝ) {L : ℝ} (hL : 0 < L) :
    -4 * L * g.inner x w w ≤ z^2 / L * g.inner x v v - 4 * z * g.inner x w v := by
  have hp := metric_inner_self_nonneg g x (z • v - (2*L) • w)
  have he : g.inner x (z • v - (2*L) • w) (z • v - (2*L) • w) =
      z^2 * g.inner x v v - 4*L*z*g.inner x w v + 4*L^2*g.inner x w w := by
    simp only [map_sub, sub_apply, map_smul, smul_apply, smul_eq_mul]
    rw [g.symm x v w]
    ring
  rw [he] at hp
  have hd : 0 ≤ z^2 / L * g.inner x v v - 4*z*g.inner x w v +
      4*L*g.inner x w w := by
    have heq : z^2 / L * g.inner x v v - 4*z*g.inner x w v +
        4*L*g.inner x w w =
        (z^2 * g.inner x v v - 4*L*z*g.inner x w v + 4*L^2*g.inner x w w)/L := by
      field_simp [hL.ne']
    rw [heq]
    exact div_nonneg hp hL.le
  linarith

/-- The exact residual of the genuine squared-cutoff saturation. Only the
current spatial rows and the two ordinary time-line derivatives are used. -/
theorem positiveSourceSaturation_cutoff_residual
    (g : SmoothRiemannianMetric I M) {U ζ : ℝ → M → ℝ} {t L : ℝ} (hL : 0 < L)
    (hU : ContMDiff I 𝓘(ℝ) ∞ (U t)) (hζ : ContMDiff I 𝓘(ℝ) ∞ (ζ t))
    (x : M) (htU : DifferentiableAt ℝ (fun s => U s x) t)
    (htζ : DifferentiableAt ℝ (fun s => ζ s x) t) :
    let χ := fun s y => (ζ s y)^2
    let V := fun s y => positiveSourceSaturation L (U s y)
    let e := positiveSourceSaturationSlope L (U t x)
    deriv (fun s => χ s x * V s x) t -
        laplacian (LeviCivita g) g (fun y => χ t y * V t y) x =
      χ t x * e * (deriv (fun s => U s x) t - laplacian (LeviCivita g) g (U t) x) +
      χ t x * e / L * normGradSqFun g (U t) x +
      V t x * (deriv (fun s => χ s x) t - laplacian (LeviCivita g) g (χ t) x) -
      4 * ζ t x * e * g.inner x (gradientFun g (ζ t) x) (gradientFun g (U t) x) := by
  intro χ V e
  have hχ : ContMDiff I 𝓘(ℝ) ∞ (χ t) := hζ.pow 2
  have hV : ContMDiff I 𝓘(ℝ) ∞ (V t) :=
    (positiveSourceSaturation_contDiff L).contMDiff.comp hU
  have htχ : DifferentiableAt ℝ (fun s => χ s x) t := htζ.pow 2
  have htV := (positiveSourceSaturation_hasDerivAt hL (U t x)).comp t htU.hasDerivAt
  have hfirst : deriv (positiveSourceSaturation L) = positiveSourceSaturationSlope L :=
    funext fun z => (positiveSourceSaturation_hasDerivAt hL z).deriv
  have hlV := laplacian_comp (LeviCivita g) g
    ((positiveSourceSaturation_contDiff L).differentiable (by simp))
    (by rw [hfirst]; exact (positiveSourceSaturationSlope_hasDerivAt L (U t x)).differentiableAt)
    (hU.mdifferentiable (by simp))
    ((gradientFun_contMDiffAt g hU.contMDiffAt).mdifferentiableAt (by simp))
  rw [hfirst, (positiveSourceSaturationSlope_hasDerivAt L (U t x)).deriv] at hlV
  have hχ' := hχ.mdifferentiable (by simp)
  have hV' := hV.mdifferentiable (by simp)
  have hgχ := (gradientFun_contMDiffAt g (x₀ := x) hχ.contMDiffAt).mdifferentiableAt (by simp)
  have hgV := (gradientFun_contMDiffAt g (x₀ := x) hV.contMDiffAt).mdifferentiableAt (by simp)
  have hlprod := laplacian_mul (LeviCivita g) g hχ' hV' hgχ hgV
    ((hχ' x).smul_section hgV) ((hV' x).smul_section hgχ)
  have hgχeq : gradientFun g (χ t) x = (2*ζ t x) • gradientFun g (ζ t) x := by
    simpa only [χ, Nat.reduceAdd, Nat.cast_ofNat, pow_one] using
      gradientFun_pow g 1 (hζ.mdifferentiable (by simp) x)
  have hgVeq : gradientFun g (V t) x = e • gradientFun g (U t) x := by
    rw [gradientFun_comp g (positiveSourceSaturation_hasDerivAt hL (U t x)).differentiableAt
      (hU.mdifferentiable (by simp) x), (positiveSourceSaturation_hasDerivAt hL (U t x)).deriv]
  have htprod := (htχ.hasDerivAt.mul htV).deriv
  change deriv (fun s => χ s x * V s x) t = _ at htprod
  rw [htprod, hlprod, hlV, hgχeq, hgVeq]
  simp only [map_smul, smul_apply, smul_eq_mul, gradient_eq_gradFun, ← normGradSqFun_def]
  dsimp only [e, V, Function.comp_def]
  ring

end RicciFlow.VolumeDichotomy
