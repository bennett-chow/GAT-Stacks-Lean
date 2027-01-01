/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Operator.EntropyLocalization
import DifferentialGeometry.Analysis.Integration.DivergenceTheorem.Green.Energy

/-!
# Exact entropy localization for smooth compactly supported factors

The pointwise identity integrates against actual Riemannian volume. The proof
constructs the actual smooth compactly supported flux, identifies its
Levi-Civita divergence, and applies the pinned global divergence theorem.
All four integrability statements are conclusions, proved from continuity and
compact support; the ambient manifold need not be compact or complete.

The cutoff factor may have either sign, and the potential is merely continuous.
The time-scale and additive normalization are arbitrary real numbers. In the
pseudolocality application they specialize to positive backward time, scalar
curvature, and the usual entropy constant. The extension to Lipschitz factors
still requires the separate uniform and strong-gradient approximation theorem.
-/

set_option autoImplicit false
noncomputable section
open Bundle Filter Manifold MeasureTheory Set DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open RicciFlow.Geometry.Operator
open scoped Manifold ContDiff Topology
namespace RicciFlow.Analysis.Entropy
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
section Smooth
variable [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Integral.DivergenceTheorem

omit [SigmaCompactSpace M] in
private theorem continuous_laplacian (g : SmoothRiemannianMetric I M)
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) :
    Continuous (laplacian (LeviCivita g) g f) := by
  have h := (Δ_g_contMDiff (I := I) g ⟨f, hf⟩).continuous
  exact h.congr (fun x => (laplacian_levi_eq g hf x).symm)

omit [I.Boundaryless] [SigmaCompactSpace M] in
private theorem hasCompactSupport_gradient_energy (g : SmoothRiemannianMetric I M)
    {η : M → ℝ} (hηc : HasCompactSupport η) :
    HasCompactSupport (fun x => g.inner x (gradientFun g η x) (gradientFun g η x)) := by
  apply HasCompactSupport.of_support_subset_isCompact hηc
  intro x hx
  by_contra hxη
  have hz : gradientFun g η x = 0 := by
    apply gradientFun_eq_zero_of_mfderiv_eq_zero
    have he : η =ᶠ[𝓝 x] fun _ => (0 : ℝ) := notMem_tsupport_iff_eventuallyEq.mp hxη
    rw [he.mfderiv_eq, mfderiv_const]
    rfl
  exact hx (by simp only [hz, map_zero])

/-- Exact integrated localization for a smooth compactly supported factor, together with
integrability of the bracket, weighted gradient error, entropy error and entropy density. -/
theorem integral_entropy_density_localization_of_smooth
    (g : SmoothRiemannianMetric I M) {f η V : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) (hη : ContMDiff I 𝓘(ℝ, ℝ) ∞ η)
    (hηc : HasCompactSupport η) (hV : Continuous V) (τ c : ℝ) :
    let ψ : M → ℝ := fun x => Real.exp (-f x / 2) * η x
    let A : M → ℝ := fun x => Real.exp (-f x) * η x ^ 2 *
      (τ * (2 * laplacian (LeviCivita g) g f x -
        g.inner x (gradientFun g f x) (gradientFun g f x) + V x) + f x - c)
    let B : M → ℝ := fun x => Real.exp (-f x) *
      g.inner x (gradientFun g η x) (gradientFun g η x)
    let C : M → ℝ := fun x => Real.exp (-f x) * Real.negMulLog (η x ^ 2)
    let W : M → ℝ := fun x => 4 * τ * g.inner x (gradientFun g ψ x) (gradientFun g ψ x) +
      τ * V x * ψ x ^ 2 + Real.negMulLog (ψ x ^ 2) - c * ψ x ^ 2
    Integrable A (riemannianVolumeMeasure I M g) ∧
    Integrable B (riemannianVolumeMeasure I M g) ∧
    Integrable C (riemannianVolumeMeasure I M g) ∧
    Integrable W (riemannianVolumeMeasure I M g) ∧
    (∫ x, W x ∂riemannianVolumeMeasure I M g) =
      (∫ x, A x ∂riemannianVolumeMeasure I M g) +
        4 * τ * (∫ x, B x ∂riemannianVolumeMeasure I M g) +
        ∫ x, C x ∂riemannianVolumeMeasure I M g := by
  let μ := riemannianVolumeMeasure I M g
  let : IsFiniteMeasureOnCompacts μ := riemannianVolumeMeasure_isFiniteMeasureOnCompacts g
  let ψ : M → ℝ := fun x => Real.exp (-f x / 2) * η x
  let A : M → ℝ := fun x => Real.exp (-f x) * η x ^ 2 *
    (τ * (2 * laplacian (LeviCivita g) g f x -
      g.inner x (gradientFun g f x) (gradientFun g f x) + V x) + f x - c)
  let B : M → ℝ := fun x => Real.exp (-f x) *
    g.inner x (gradientFun g η x) (gradientFun g η x)
  let C : M → ℝ := fun x => Real.exp (-f x) * Real.negMulLog (η x ^ 2)
  let W : M → ℝ := fun x => 4 * τ * g.inner x (gradientFun g ψ x) (gradientFun g ψ x) +
    τ * V x * ψ x ^ 2 + Real.negMulLog (ψ x ^ 2) - c * ψ x ^ 2
  have hu : ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun x => Real.exp (-f x)) :=
    Real.contDiff_exp.contMDiff.comp hf.neg
  have hηsq : ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun x => η x ^ 2) := by
    have hh := hη.mul hη
    change ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun x => η x * η x) at hh
    simpa only [pow_two] using hh
  have hηcsq : HasCompactSupport (fun x => η x ^ 2) := by
    have hh := hηc.mul_right (f' := η)
    change HasCompactSupport (fun x => η x * η x) at hh
    simpa only [pow_two] using hh
  have hA : Integrable A μ := by
    have hc : Continuous A := by
      exact ((hu.continuous.mul (hη.continuous.pow 2)).mul
        (((((continuous_laplacian g hf).const_mul 2).sub
          (normGradSqFun_continuous g hf)).add hV).const_mul τ |>.add hf.continuous |>.sub
            continuous_const))
    exact hc.integrable_of_hasCompactSupport ((hηcsq.mul_left).mul_right)
  have hB : Integrable B μ :=
    (hu.continuous.mul (normGradSqFun_continuous g hη)).integrable_of_hasCompactSupport
      (hasCompactSupport_gradient_energy g hηc).mul_left
  have hC : Integrable C μ := by
    have hc : Continuous C := hu.continuous.mul
      (Real.continuous_negMulLog.comp (hη.continuous.pow 2))
    have hs : HasCompactSupport C := by
      apply HasCompactSupport.of_support_subset_isCompact hηc
      intro x hx
      by_contra hxη
      exact hx (by simp only [C, image_eq_zero_of_notMem_tsupport hxη,
        zero_pow (by decide : 2 ≠ 0), Real.negMulLog_zero, mul_zero])
    exact hc.integrable_of_hasCompactSupport hs
  let Z : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ :=
    smoothSmul (fun x => Real.exp (-f x) * η x ^ 2) (hu.mul hηsq) (gradG g ⟨f, hf⟩)
  have hZc : HasCompactSupport Z := (hηcsq.mul_left).smul_right
  let D : M → ℝ := divergenceG g Z
  have hD : Integrable D μ :=
    (divergence_g_contMDiff g Z).continuous.integrable_of_hasCompactSupport
      (hasCompactSupport_divergence_g g hZc)
  have hD0 : (∫ x, D x ∂μ) = 0 := integral_divergence_eq_zero_of_hasCompactSupport g Z hZc
  have hid (x : M) : W x = A x + (4 * τ) * B x + C x - (2 * τ) * D x := by
    have he := entropy_density_localization (LeviCivita g) g
      (hf.mdifferentiable (by simp) x) (hη.mdifferentiable (by simp) x)
      (gradientFun_mdiffAt g hf x) τ (V x) c
    have hdiv : divergence (LeviCivita g)
        (fun y => (Real.exp (-f y) * η y ^ 2) • gradientFun g f y) x = D x :=
      divergence_levi_eq g Z x
    dsimp only [W, A, B, C]
    rw [← hdiv]
    convert he using 1
    ring
  have hW : Integrable W μ := ((hA.add (hB.const_mul (4 * τ))).add hC).sub
    (hD.const_mul (2 * τ)) |>.congr (Filter.Eventually.of_forall (fun x => (hid x).symm))
  refine ⟨hA, hB, hC, hW, ?_⟩
  calc
    (∫ x, W x ∂μ) = ∫ x, A x + (4 * τ) * B x + C x - (2 * τ) * D x ∂μ :=
      integral_congr_ae (Filter.Eventually.of_forall hid)
    _ = _ := by
      rw [integral_sub (f := fun x => A x + (4 * τ) * B x + C x)
          (g := fun x => (2 * τ) * D x)
          ((hA.add (hB.const_mul (4 * τ))).add hC) (hD.const_mul (2 * τ)),
        integral_add (f := fun x => A x + (4 * τ) * B x) (g := C)
          (hA.add (hB.const_mul (4 * τ))) hC,
        integral_add hA (hB.const_mul (4 * τ)), integral_const_mul, integral_const_mul, hD0]
      ring

end Smooth

end RicciFlow.Analysis.Entropy
