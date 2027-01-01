/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.VolumeDichotomy.GaussianExhaustion
import RicciFlow.VolumeDichotomy.ScalarTailSoliton

/-! # Vanishing of the actual radial scalar-tail boundary flux

Source: `VolumeDichotomy02.tex`, §3, proof of `lem:tail` after
`eq:scalar-cut`. The flux is paired with the gradient of the actual smooth
potential cutoff; its vanishing is a dominated convergence statement for
the scalar contraction density, not an assumed boundary limit.
-/
noncomputable section
open MeasureTheory Filter Set DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Integral.Measure
open scoped Topology ContDiff Manifold
namespace RicciFlow.VolumeDichotomy

section Geometry
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The compact potential cutoff, without the Gaussian factor. -/
def scalarTailExteriorCutoff (f : C^∞⟮I, M; ℝ⟯) (n : ℕ) : C^∞⟮I, M; ℝ⟯ :=
  ⟨fun x => gaussianExhaustionCutoff (f x / (n+1 : ℕ)),
    gaussianExhaustionCutoff.contDiff.contMDiff.comp (f.contMDiff.div_const _)⟩

/-- The genuine exterior boundary flux of `ξ a h'(S) ∇S`. -/
def scalarTailExteriorFlux (g : SmoothRiemannianMetric I M)
    (f S : C^∞⟮I, M; ℝ⟯) (b : M → ℝ) (n : ℕ) (x : M) : ℝ :=
  g.inner x (gradientFun g (scalarTailExteriorCutoff f n) x)
    (b x • gradientFun g S x)

omit [T2Space M] [SigmaCompactSpace M] in
/-- The chain rule identifies the boundary term with an inverse-scale
bounded radial multiplier of the uncut scalar contraction. -/
theorem scalarTailExteriorFlux_eq (g : SmoothRiemannianMetric I M)
    (f S : C^∞⟮I, M; ℝ⟯) (b : M → ℝ) (n : ℕ) (x : M) :
    scalarTailExteriorFlux g f S b n x =
      (deriv gaussianExhaustionCutoff (f x / (n+1 : ℕ)) / (n+1 : ℕ)) *
        (b x * g.inner x (gradientFun g f x) (gradientFun g S x)) := by
  have hχ : ContDiff ℝ ∞ (gaussianExhaustionCutoff : ℝ → ℝ) :=
    gaussianExhaustionCutoff.contDiff
  have hc := gradientFun_comp g
    (hχ.differentiable (by simp) (f x / (n+1 : ℕ)))
    ((f.contMDiff.div_const ((n+1 : ℕ) : ℝ)).mdifferentiableAt (by simp))
  have hg := gradientFun_comp g (x := x) (differentiableAt_id.div_const ((n+1 : ℕ) : ℝ))
    (f.contMDiff.mdifferentiableAt (by simp))
  simp only [deriv_div_const, id_eq, deriv_id'', one_div] at hg
  change g.inner x (gradientFun g (fun y => gaussianExhaustionCutoff
    (f y / (n+1 : ℕ))) x) (b x • gradientFun g S x) = _
  rw [hc, hg]
  simp only [map_smul, smul_apply, smul_eq_mul]
  ring

/-- Every intermediate boundary pairing is integrable and its limit is
zero, once the uncut Gaussian contraction density is integrable. The
coefficient `b` is in particular `ξ * a * h'(S)` in `eq:scalar-cut`. -/
theorem scalarTailExteriorFlux_tendsto_zero (g : SmoothRiemannianMetric I M)
    (f S : C^∞⟮I, M; ℝ⟯) (b : M → ℝ) (T : ℝ)
    (hi : Integrable (fun x =>
      (b x * g.inner x (gradientFun g f x) (gradientFun g S x)) *
        gaussianWeight (f : M → ℝ) T x) (riemannianVolumeMeasure I M g)) :
    (∀ n, Integrable (fun x => scalarTailExteriorFlux g f S b n x *
      gaussianWeight (f : M → ℝ) T x) (riemannianVolumeMeasure I M g)) ∧
    Tendsto (fun n => ∫ x, scalarTailExteriorFlux g f S b n x *
      gaussianWeight (f : M → ℝ) T x ∂riemannianVolumeMeasure I M g)
      atTop (𝓝 0) := by
  obtain ⟨C, _, _, hC, _⟩ := gaussianExhaustionCutoff_bounds
  have hh := integral_radial_profile_tendsto (riemannianVolumeMeasure I M g)
    (f : M → ℝ) _ f.contMDiff.continuous.measurable hi
    (deriv gaussianExhaustionCutoff)
    ((contDiff_infty_iff_deriv.mp gaussianExhaustionCutoff.contDiff).2.continuous) hC 1
  simpa only [scalarTailExteriorFlux_eq, pow_one, mul_assoc, zero_pow,
    mul_zero, zero_mul] using hh

/-- Polynomial growth of the actual scalar contraction suffices for the
boundary limit. The polynomial moment can be obtained independently from
sublevel volume growth; no boundary decay is an input. -/
theorem scalarTailExteriorFlux_tendsto_zero_of_polynomial_bound
    (g : SmoothRiemannianMetric I M) (f S : C^∞⟮I, M; ℝ⟯)
    (b : M → ℝ) (T : ℝ) (k : ℕ) {C : ℝ} (_hC : 0 ≤ C)
    (hm : AEStronglyMeasurable (fun x =>
      b x * g.inner x (gradientFun g f x) (gradientFun g S x))
        (riemannianVolumeMeasure I M g))
    (hbound : ∀ x, |b x * g.inner x (gradientFun g f x) (gradientFun g S x)| ≤
      C * (1 + f x) ^ k)
    (hi : Integrable (fun x => (1 + f x) ^ k * gaussianWeight (f : M → ℝ) T x)
      (riemannianVolumeMeasure I M g)) :
    (∀ n, Integrable (fun x => scalarTailExteriorFlux g f S b n x *
      gaussianWeight (f : M → ℝ) T x) (riemannianVolumeMeasure I M g)) ∧
    Tendsto (fun n => ∫ x, scalarTailExteriorFlux g f S b n x *
      gaussianWeight (f : M → ℝ) T x ∂riemannianVolumeMeasure I M g)
      atTop (𝓝 0) := by
  apply scalarTailExteriorFlux_tendsto_zero g f S b T
  have hw : Measurable (gaussianWeight (f : M → ℝ) T) :=
    Real.measurable_exp.comp (f.contMDiff.continuous.measurable.neg.div_const T)
  apply (hi.const_mul C).mono' (hm.mul hw.aestronglyMeasurable)
  filter_upwards with x
  change |(b x * g.inner x (gradientFun g f x) (gradientFun g S x)) *
    gaussianWeight (f : M → ℝ) T x| ≤ _
  rw [abs_mul, abs_of_pos (show 0 < gaussianWeight (f : M → ℝ) T x from Real.exp_pos _)]
  simpa only [mul_assoc, gaussianWeight] using
    mul_le_mul_of_nonneg_right (hbound x) (Real.exp_pos (-(f x) / T)).le

end Geometry
end RicciFlow.VolumeDichotomy
