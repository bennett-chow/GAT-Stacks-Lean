/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.Analysis.Integration.PotentialDifference
import Mathlib.Algebra.QuadraticDiscriminant

/-! Stability of actual Riemannian Dirichlet energies under vanishing difference
energy.  Measures and smooth members may vary, but each comparison uses the same
metric, measure and domain for both functions. -/

noncomputable section
open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff Topology
namespace RicciFlow.Analysis.Estimates
open DifferentialGeometry Geometry.Operator
open RicciFlow.Geometry.Operator

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [MeasurableSpace M] [BorelSpace M]

/-- Finite input energies give an integrable actual gradient difference and a
Cauchy–Schwarz bound for the difference of their energies.  The proof integrates
positivity of a quadratic in the actual gradient sum and difference. -/
theorem integrable_normGradSq_sub_and_energy_difference_le
    (g : SmoothRiemannianMetric I M) {μ : Measure M} {U : Set M} (hU : IsOpen U)
    {f h : M → ℝ} (hf : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ f U)
    (hh : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ h U)
    (hfi : IntegrableOn (normGradSqFun g f) U μ)
    (hhi : IntegrableOn (normGradSqFun g h) U μ) :
    IntegrableOn (normGradSqFun g (fun x => f x - h x)) U μ ∧
      ((∫ x in U, normGradSqFun g f x ∂μ) - ∫ x in U, normGradSqFun g h x ∂μ) ^ 2 ≤
        2 * ((∫ x in U, normGradSqFun g f x ∂μ) + ∫ x in U, normGradSqFun g h x ∂μ) *
          ∫ x in U, normGradSqFun g (fun y => f y - h y) x ∂μ := by
  let A := normGradSqFun g f
  let B := normGradSqFun g h
  let W := normGradSqFun g (fun x => f x - h x)
  have he (x : M) (hx : x ∈ U) : gradFun g (fun y => f y - h y) x =
      gradFun g f x - gradFun g h x := by
    have ha := gradFun_affine_two g 1 (-1) 0
      ((hf.contMDiffAt (hU.mem_nhds hx)).mdifferentiableAt (by simp))
      ((hh.contMDiffAt (hU.mem_nhds hx)).mdifferentiableAt (by simp))
    simpa only [one_mul, neg_one_mul, add_zero, one_smul, neg_one_smul,
      ← sub_eq_add_neg] using ha
  have hb (x : M) (hx : x ∈ U) : W x ≤ 2 * A x + 2 * B x := by
    have hp := metric_inner_self_nonneg g x (gradFun g f x + gradFun g h x)
    dsimp only [A, B, W, normGradSqFun]
    rw [he x hx]
    simp only [map_sub, sub_apply, map_add, add_apply] at hp ⊢
    linarith only [hp]
  have hsum : IntegrableOn (fun x => 2 * A x + 2 * B x) U μ :=
    (hfi.const_mul 2).add (hhi.const_mul 2)
  have hwi : IntegrableOn W U μ := hsum.mono_nonneg
    ((contMDiffOn_inner_gradFun g hU (hf.sub hh) (hf.sub hh)).continuousOn
      |>.aestronglyMeasurable hU.measurableSet)
    (Eventually.of_forall (normGradSqFun_nonneg g _))
    ((ae_restrict_mem hU.measurableSet).mono (fun x hx => hb x hx))
  refine ⟨hwi, ?_⟩
  have hpoint (t : ℝ) (x : M) (hx : x ∈ U) :
      0 ≤ (2 * A x + 2 * B x - W x) * (t * t) + 2 * (A x - B x) * t + W x := by
    have hp := metric_inner_self_nonneg g x
      ((gradFun g f x - gradFun g h x) + t • (gradFun g f x + gradFun g h x))
    dsimp only [A, B, W, normGradSqFun]
    rw [he x hx]
    simp only [map_sub, sub_apply, map_add, add_apply, map_smul, smul_apply, smul_eq_mul]
      at hp ⊢
    rw [g.symm x (gradFun g h x) (gradFun g f x)] at hp ⊢
    nlinarith only [hp]
  have hquad (t : ℝ) :
      0 ≤ (2 * (∫ x in U, A x ∂μ) + 2 * (∫ x in U, B x ∂μ) - ∫ x in U, W x ∂μ) *
        (t * t) + 2 * ((∫ x in U, A x ∂μ) - ∫ x in U, B x ∂μ) * t +
          ∫ x in U, W x ∂μ := by
    have hi := integral_nonneg_of_ae
      ((ae_restrict_mem (μ := μ) hU.measurableSet).mono (fun x hx => hpoint t x hx))
    have hpi : IntegrableOn (fun x => (2 * A x + 2 * B x - W x) * (t * t)) U μ :=
      (hsum.sub hwi).mul_const (t * t)
    have hqi : IntegrableOn (fun x => 2 * (A x - B x) * t) U μ :=
      ((hfi.sub hhi).const_mul 2).mul_const t
    have hsplit := integral_add (hpi.add hqi) hwi
    simp only [Pi.add_apply] at hsplit
    rw [hsplit, integral_add hpi hqi, integral_mul_const,
      integral_sub hsum hwi, integral_add (hfi.const_mul 2) (hhi.const_mul 2),
      integral_const_mul, integral_const_mul, integral_mul_const, integral_const_mul,
      integral_sub hfi hhi] at hi
    exact hi
  have hd := discrim_le_zero hquad
  unfold discrim at hd
  dsimp only [A, B, W] at hd
  nlinarith only [hd, sq_nonneg (∫ x in U, normGradSqFun g (fun y => f y - h y) x ∂μ)]

/-- Vanishing energy of the actual difference transfers the known energy limit
of comparison functions on the same smooth members.  The measures and domains
may vary; this does not identify gradients on a singular limit space. -/
theorem tendsto_normGradSq_integral_of_difference_energy_zero
    {ι : Type*} (N : ι → Type*)
    [∀ i, TopologicalSpace (N i)] [∀ i, ChartedSpace H (N i)]
    [∀ i, IsManifold I ∞ (N i)] [∀ i, T2Space (N i)]
    [∀ i, MeasurableSpace (N i)] [∀ i, BorelSpace (N i)]
    (g : ∀ i, SmoothRiemannianMetric I (N i)) (μ : ∀ i, Measure (N i))
    (U : ∀ i, Set (N i)) (hU : ∀ i, IsOpen (U i)) (f h : ∀ i, N i → ℝ)
    (hf : ∀ i, ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (f i) (U i))
    (hh : ∀ i, ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (h i) (U i))
    (hfi : ∀ i, IntegrableOn (normGradSqFun (g i) (f i)) (U i) (μ i))
    (hhi : ∀ i, IntegrableOn (normGradSqFun (g i) (h i)) (U i) (μ i))
    {l : Filter ι} {a : ℝ}
    (hknown : Tendsto (fun i => ∫ x in U i, normGradSqFun (g i) (h i) x ∂μ i) l (𝓝 a))
    (herror : Tendsto (fun i => ∫ x in U i, normGradSqFun (g i) (fun y => f i y - h i y) x
      ∂μ i) l (𝓝 0)) :
    Tendsto (fun i => ∫ x in U i, normGradSqFun (g i) (f i) x ∂μ i) l (𝓝 a) := by
  let A := fun i => ∫ x in U i, normGradSqFun (g i) (f i) x ∂μ i
  let B := fun i => ∫ x in U i, normGradSqFun (g i) (h i) x ∂μ i
  let W := fun i => ∫ x in U i, normGradSqFun (g i) (fun y => f i y - h i y) x ∂μ i
  have hW0 (i : ι) : 0 ≤ W i := integral_nonneg (normGradSqFun_nonneg (g i) _)
  have hbound (i : ι) : (A i - B i) ^ 2 ≤ 2 * (3 * B i + 2 * W i) * W i := by
    obtain ⟨hwi, hb⟩ := integrable_normGradSq_sub_and_energy_difference_le
      (g i) (hU i) (hf i) (hh i) (hfi i) (hhi i)
    have hsum : IntegrableOn (fun x => 2 * normGradSqFun (g i) (h i) x +
        2 * normGradSqFun (g i) (fun y => f i y - h i y) x) (U i) (μ i) :=
      ((hhi i).const_mul 2).add (hwi.const_mul 2)
    have hupper := integral_mono_ae (hfi i) hsum
      ((ae_restrict_mem (μ := μ i) (hU i).measurableSet).mono (fun x hx =>
        normGradSq_le_input_add_difference (g i)
          (((hh i).contMDiffAt ((hU i).mem_nhds hx)).mdifferentiableAt (by simp))
          (((hf i).contMDiffAt ((hU i).mem_nhds hx)).mdifferentiableAt (by simp))))
    rw [integral_add ((hhi i).const_mul 2) (hwi.const_mul 2),
      integral_const_mul, integral_const_mul] at hupper
    change A i ≤ 2 * B i + 2 * W i at hupper
    change (A i - B i) ^ 2 ≤ 2 * (A i + B i) * W i at hb
    exact hb.trans (mul_le_mul_of_nonneg_right (by linarith only [hupper]) (hW0 i))
  have hlim : Tendsto (fun i => 2 * (3 * B i + 2 * W i) * W i) l (𝓝 0) := by
    simpa only [mul_zero] using
      ((((hknown.const_mul 3).add (herror.const_mul 2)).const_mul 2).mul herror)
  have hsquare := squeeze_zero (fun i => sq_nonneg (A i - B i)) hbound hlim
  have habs : Tendsto (fun i => |A i - B i|) l (𝓝 0) := by
    have hs := (Real.continuous_sqrt.tendsto 0).comp hsquare
    change Tendsto (fun i => Real.sqrt ((A i - B i) ^ 2)) l (𝓝 (Real.sqrt 0)) at hs
    simpa only [Real.sqrt_sq_eq_abs, Real.sqrt_zero] using hs
  have hdiff : Tendsto (fun i => A i - B i) l (𝓝 0) :=
    (tendsto_zero_iff_abs_tendsto_zero _).mpr habs
  simpa only [A, B, sub_add_cancel, zero_add] using hdiff.add hknown

end RicciFlow.Analysis.Estimates
