/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.ParametrixCoefficients

/-!
# The actual heat-operator product rule in time-pole-space variables

Time differentiation keeps both geometric points fixed. The potential appears
only once in the product identity. Joint C2 regularity is sufficient.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Set Filter Bundle Manifold
open scoped ContDiff Topology Manifold
open DifferentialGeometry
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection
namespace HeatParametrix
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- The scalar commutator of the actual heat operator and multiplication by `a`.
It contains no potential term. -/
def coefficientHeatCommutator (g : ℝ → SmoothRiemannianMetric I M)
    (a f : ℝ × (M × M) → ℝ) (q : ℝ × (M × M)) : ℝ :=
  (deriv (fun r => a (r, q.2.1, q.2.2)) q.1 -
      laplacian (LeviCivita (g q.1)) (g q.1) (fun x => a (q.1, q.2.1, x)) q.2.2) * f q -
    2 * (g q.1).inner q.2.2
      (gradientFun (g q.1) (fun x => a (q.1, q.2.1, x)) q.2.2)
      (gradientFun (g q.1) (fun x => f (q.1, q.2.1, x)) q.2.2)

/-- Exact actual heat-operator multiplication law, with fixed-point time
derivatives and the canonical metric Laplacian. -/
theorem coefficientHeatOperator_mul
    (g : ℝ → SmoothRiemannianMetric I M) (Q : ℝ → M → ℝ)
    {a f : ℝ × (M × M) → ℝ} {q : ℝ × (M × M)}
    (ha : ContMDiffAt (𝓘(ℝ, ℝ).prod (I.prod I)) 𝓘(ℝ, ℝ) 2 a q)
    (hf : ContMDiffAt (𝓘(ℝ, ℝ).prod (I.prod I)) 𝓘(ℝ, ℝ) 2 f q) :
    coefficientHeatOperator g Q (fun z => a z * f z) q =
      a q * coefficientHeatOperator g Q f q + coefficientHeatCommutator g a f q := by
  have hi : ContMDiffAt I (𝓘(ℝ, ℝ).prod (I.prod I)) 2
      (fun x => (q.1, q.2.1, x)) q.2.2 :=
    contMDiffAt_const.prodMk (contMDiffAt_const.prodMk contMDiffAt_id)
  have hsA := ha.comp q.2.2 hi
  have hsF := hf.comp q.2.2 hi
  have ht : ContMDiffAt 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod (I.prod I)) 2
      (fun r => (r, q.2.1, q.2.2)) q.1 := contMDiffAt_id.prodMk contMDiffAt_const
  have htA := (ha.comp q.1 ht).contDiffAt.differentiableAt (by norm_num)
  have htF := (hf.comp q.1 ht).contDiffAt.differentiableAt (by norm_num)
  have hD := (htA.hasDerivAt.mul htF.hasDerivAt).deriv
  have hL := laplacian_mul_at (LeviCivita (g q.1)) (g q.1)
    (((contMDiffAt_iff_contMDiffAt_nhds (by norm_num)).mp hsA).mono
      fun y hy => hy.mdifferentiableAt (by norm_num))
    (((contMDiffAt_iff_contMDiffAt_nhds (by norm_num)).mp hsF).mono
      fun y hy => hy.mdifferentiableAt (by norm_num))
    ((gradientFun_contMDiffAt_one (g q.1) hsA).mdifferentiableAt one_ne_zero)
    ((gradientFun_contMDiffAt_one (g q.1) hsF).mdifferentiableAt one_ne_zero)
  simp only [Function.comp_def] at hD hL
  change deriv (fun r => a (r, q.2.1, q.2.2) * f (r, q.2.1, q.2.2)) q.1 = _ at hD
  unfold coefficientHeatOperator coefficientHeatCommutator
  rw [hD, hL]
  ring

/-- A zero germ has zero actual heat operator. No regularity outside that
germ, and no regularity of the potential, is required. -/
theorem coefficientHeatOperator_eq_zero_of_eventually_zero
    (g : ℝ → SmoothRiemannianMetric I M) (Q : ℝ → M → ℝ)
    {f : ℝ × (M × M) → ℝ} {q : ℝ × (M × M)} (hf : f =ᶠ[𝓝 q] 0) :
    coefficientHeatOperator g Q f q = 0 := by
  have h := coefficientHeatOperator_congr_of_eventuallyEq g Q
    (f := f) (h := fun _ => (0 : ℝ))
    (contMDiffAt_const.congr_of_eventuallyEq hf) contMDiffAt_const hf
  rw [h]
  simp only [coefficientHeatOperator, deriv_const, laplacian_const,
    sub_self, mul_zero, add_zero]

/-- Multiplication by a locally constant scalar has zero commutator with the
actual heat operator, even for an amplitude that is not smooth at the point. -/
theorem coefficientHeatCommutator_eq_zero_of_eventually_const
    (g : ℝ → SmoothRiemannianMetric I M) (f : ℝ × (M × M) → ℝ)
    {a : ℝ × (M × M) → ℝ} {q : ℝ × (M × M)} {c : ℝ}
    (ha : a =ᶠ[𝓝 q] fun _ => c) : coefficientHeatCommutator g a f q = 0 := by
  have ht : (fun r => a (r, q.2.1, q.2.2)) =ᶠ[𝓝 q.1] fun _ => c :=
    ha.comp_tendsto (continuous_id.prodMk continuous_const).continuousAt
  have hs : (fun x => a (q.1, q.2.1, x)) =ᶠ[𝓝 q.2.2] fun _ => c :=
    ha.comp_tendsto (continuous_const.prodMk (continuous_const.prodMk continuous_id)).continuousAt
  have hL := laplacian_congr_of_eventuallyEq (LeviCivita (g q.1)) (g q.1)
    (f := fun x => a (q.1, q.2.1, x)) (h := fun _ => c)
    (contMDiffAt_const.congr_of_eventuallyEq hs) contMDiffAt_const hs
  have hgrad : gradientFun (g q.1) (fun x => a (q.1, q.2.1, x)) q.2.2 = 0 := by
    apply gradientFun_eq_zero_of_mfderiv_eq_zero
    rw [hs.mfderiv_eq, mfderiv_const]
    simp
  simp only [coefficientHeatCommutator, ht.deriv_eq, deriv_const, hL, laplacian_const,
    sub_self, zero_mul, hgrad, map_zero, zero_apply, mul_zero]

end HeatParametrix
