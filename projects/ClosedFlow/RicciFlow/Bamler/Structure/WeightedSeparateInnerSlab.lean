/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.WeightedSeparateEvolution
import RicciFlow.Bamler.Structure.WeightedInnerSlab

/-! # Uniform separate differential energy bounds on the inner time slab -/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.PDE.RicciFlow.Entropy
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff

namespace RicciFlow.Bamler.Structure

/-- A dimension-only source constant for the weighted scalar expectation. -/
def weightedScalarSourceConstant (n : ℕ) : ℝ :=
  ((n : ℝ) / 2 + (n : ℝ) ^ 2 / 8) * Real.exp (11 * n)

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [I.Boundaryless]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

private theorem curvature_integrals
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b t T : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (hat : a ≤ t) (htT : t < T) (hTb : T ≤ b)
    (p : M) (α : ℝ) :
    let f := kernelPotential g K t T p
    let Hsq := fun x => normSq0S (g t) x 2 (hessTensorAt (g t) f x)
    let Asq := fun x => normSq0S (g t) x 2 (metricRicciAt (g t) x)
    let e := fun x => Real.exp (α * f x)
    let ν := conjugateKernelMeasure g K T p t
    0 ≤ (∫ x, e x * Hsq x ∂ν) ∧ 0 ≤ (∫ x, e x * Asq x ∂ν) ∧
      (∫ x, e x * (Hsq x + Asq x) ∂ν) =
        (∫ x, e x * Hsq x ∂ν) + ∫ x, e x * Asq x ∂ν := by
  let ν := conjugateKernelMeasure g K T p t
  let : IsProbabilityMeasure ν := hK.isProbabilityMeasure_conjugate hat htT.le hTb p
  have hf := kernelPotential_contMDiff hK hat htT hTb p
  have he : Continuous (fun x => Real.exp (α * kernelPotential g K t T p x)) :=
    Real.continuous_exp.comp (continuous_const.mul hf.continuous)
  have hH := (normSq_hessTensorAt_contMDiff (g t) hf).continuous
  have hA : Continuous (fun x => normSq0S (g t) x 2 (metricRicciAt (g t) x)) := by
    simpa only [metricRicci_apply] using
      (Tensor.RSTensor.normSq0S_smooth (g t) (metricRicci (g t))).continuous
  have hi {v : M → ℝ} (hc : Continuous v) : Integrable v ν :=
    hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  refine ⟨integral_nonneg (fun x => mul_nonneg (Real.exp_pos _).le (normSq0S_nonneg _ _ _ _)),
    integral_nonneg (fun x => mul_nonneg (Real.exp_pos _).le (normSq0S_nonneg _ _ _ _)), ?_⟩
  dsimp only
  simp_rw [mul_add]
  exact integral_add (hi (he.mul hH)) (hi (he.mul hA))

variable [NeZero (Module.finrank ℝ E)]

/-- Uniform separate scalar differential control, with no entropy or
connectedness hypothesis. All mass bounds come from the same kernel. -/
theorem neg_deriv_weighted_scalar_le_on_inner_slab
    {J : RealTimeInterval} (S : SolutionOn (I := I) (M := M) J) (hS : IsSolutionOn S)
    {a b t T r α : ℝ} (hflow : Ioo a T ⊆ J.regular) (hcarrier : Icc a T ⊆ J.carrier)
    (hg : MetricFamilyLocallySmoothOn S.base.metric a b)
    {K : KernelFunction M} (hK : IsEvolvingHeatKernel S.base.metric a b K)
    (ha : a ≤ T - 2 * r ^ 2) (hr : 0 < r) (hTb : T ≤ b)
    (ht : t ∈ Ico (T - (19 / 10) * r ^ 2) T) (p : M)
    (hα : α ∈ Icc (0 : ℝ) (1 / 4)) :
    let f := fun s => kernelPotential S.base.metric K s T p
    let R := fun s => metricScalarAt (S.base.metric s)
    let n : ℝ := Module.finrank ℝ E;
    -deriv (fun s => ∫ x, ((T - s) * R s x) * Real.exp (α * f s x)
      ∂conjugateKernelMeasure S.base.metric K T p s) t ≤
      weightedScalarSourceConstant (Module.finrank ℝ E) / (T - t) +
      (2 * (n + 4) * (T - t)) * ∫ x, Real.exp (α * f t x) *
        (normSq0S (S.base.metric t) x 2 (hessTensorAt (S.base.metric t) (f t) x) +
          normSq0S (S.base.metric t) x 2 (metricRicciAt (S.base.metric t) x))
        ∂conjugateKernelMeasure S.base.metric K T p t := by
  let n : ℝ := Module.finrank ℝ E
  let τ := T - t
  let f := kernelPotential S.base.metric K t T p
  let ν := conjugateKernelMeasure S.base.metric K T p t
  let Z := ∫ x, Real.exp (α * f x) ∂ν
  let H := ∫ x, Real.exp (α * f x) *
    normSq0S (S.base.metric t) x 2 (hessTensorAt (S.base.metric t) f x) ∂ν
  let A := ∫ x, Real.exp (α * f x) *
    normSq0S (S.base.metric t) x 2 (metricRicciAt (S.base.metric t) x) ∂ν
  have hn : 0 ≤ n := Nat.cast_nonneg _
  have hτ : 0 < τ := sub_pos.mpr ht.2
  have haα : 0 ≤ α := hα.1
  have hone : α ≤ 1 := hα.2.trans (by norm_num)
  have hat : a < t := by have hr2 := sq_pos_of_pos hr; linarith only [ha, ht.1, hr2]
  have hs := curvature_integrals hK hat.le ht.2 hTb p α
  have hH : 0 ≤ H := hs.1
  have hA : 0 ≤ A := hs.2.1
  have hm := integral_exp_kernelPotential_le_on_inner_slab S hS hflow hcarrier hg hK
    ha hr hTb ht p ⟨haα, hα.2.trans (by norm_num)⟩
  have hM : Z ≤ Real.exp (11 * n) := hm.trans (Real.exp_le_exp.mpr
    (mul_le_of_le_one_right (show 0 ≤ 11 * n by positivity) hone))
  have hc := mul_le_mul_of_nonneg_left hone (show 0 ≤ n ^ 2 / 8 by positivity)
  have hC : ((n / 2 + α * n ^ 2 / 8) / τ) * Z ≤
      weightedScalarSourceConstant (Module.finrank ℝ E) / τ := by
    calc
      _ ≤ ((n / 2 + α * n ^ 2 / 8) / τ) * Real.exp (11 * n) :=
        mul_le_mul_of_nonneg_left hM (by positivity)
      _ ≤ ((n / 2 + n ^ 2 / 8) / τ) * Real.exp (11 * n) := by
        apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
        apply div_le_div_of_nonneg_right _ hτ.le
        nlinarith only [hc]
      _ = _ := by dsimp only [weightedScalarSourceConstant, n]; ring
  have hslackH := mul_nonneg (show 0 ≤ 2 * (n + 4) * (1 - α) * τ by positivity) hH
  have hcoefA : 0 ≤ 2 * (n + 4) - 2 * n * α := by
    have hh := mul_le_mul_of_nonneg_left hone hn
    nlinarith only [hh]
  have hslackA := mul_nonneg (mul_nonneg hcoefA hτ.le) hA
  have hh := neg_deriv_integral_exp_kernelPotential_tau_scalar_le S hS hflow hg hK
    ⟨hat, ht.2⟩ hTb p hα
  dsimp only at hh ⊢
  rw [hs.2.2]
  change -deriv _ t ≤ weightedScalarSourceConstant (Module.finrank ℝ E) / τ +
    2 * (n + 4) * τ * (H + A)
  change -deriv _ t ≤ ((n / 2 + α * n ^ 2 / 8) / τ) * Z +
    (2 * (n + 4) * α * τ) * H + (2 * n * α * τ) * A at hh
  nlinarith only [hh, hC, hslackH, hslackA]

variable [ConnectedSpace M]

/-- Uniform separate bracket differential control from the one outer Nash
lower bound. The potential and mass bounds are derived from the actual kernel. -/
theorem neg_deriv_weighted_bracket_le_on_inner_slab
    {J : RealTimeInterval} (S : SolutionOn (I := I) (M := M) J) (hS : IsSolutionOn S)
    {a b t T r α Y : ℝ} (hflow : Ioo a T ⊆ J.regular) (hcarrier : Icc a T ⊆ J.carrier)
    (hg : MetricFamilyLocallySmoothOn S.base.metric a b)
    {K : KernelFunction M} (hK : IsEvolvingHeatKernel S.base.metric a b K)
    (ha : a ≤ T - 2 * r ^ 2) (hr : 0 < r) (hTb : T ≤ b)
    (ht : t ∈ Ico (T - (19 / 10) * r ^ 2) T) (p : M)
    (hα : α ∈ Icc (0 : ℝ) (1 / 4))
    (hN : -Y ≤ pointedNashEntropy S.base.metric K (T - 2 * r ^ 2) T p) :
    let f := fun s => kernelPotential S.base.metric K s T p
    let w := fun s => perelmanDifferentialBracket (S.base.metric s) (T - s) (f s)
    let n : ℝ := Module.finrank ℝ E;
    -deriv (fun s => ∫ x, Real.exp (α * f s x) * w s x
      ∂conjugateKernelMeasure S.base.metric K T p s) t ≤
      weightedEnergySourceConstant (Module.finrank ℝ E) Y / (T - t) +
      (320 * (n + 2) * (T - t)) * ∫ x, Real.exp (α * f t x) *
        (normSq0S (S.base.metric t) x 2 (hessTensorAt (S.base.metric t) (f t) x) +
          normSq0S (S.base.metric t) x 2 (metricRicciAt (S.base.metric t) x))
        ∂conjugateKernelMeasure S.base.metric K T p t := by
  let n : ℝ := Module.finrank ℝ E
  let B := weightedPotentialLowerConstant (Module.finrank ℝ E) Y
  let τ := T - t
  let f := kernelPotential S.base.metric K t T p
  let ν := conjugateKernelMeasure S.base.metric K T p t
  let Z := ∫ x, Real.exp (α * f x) ∂ν
  let H := ∫ x, Real.exp (α * f x) *
    normSq0S (S.base.metric t) x 2 (hessTensorAt (S.base.metric t) f x) ∂ν
  let A := ∫ x, Real.exp (α * f x) *
    normSq0S (S.base.metric t) x 2 (metricRicciAt (S.base.metric t) x) ∂ν
  have hn : 0 ≤ n := Nat.cast_nonneg _
  have hB : 0 ≤ B := le_max_left _ _
  have hτ : 0 < τ := sub_pos.mpr ht.2
  have haα : 0 ≤ α := hα.1
  have hone : α ≤ 1 := hα.2.trans (by norm_num)
  have hat : a < t := by have hr2 := sq_pos_of_pos hr; linarith only [ha, ht.1, hr2]
  have hs := curvature_integrals hK hat.le ht.2 hTb p α
  have hH : 0 ≤ H := hs.1
  have hA : 0 ≤ A := hs.2.1
  have hm := integral_exp_kernelPotential_le_on_inner_slab S hS hflow hcarrier hg hK
    ha hr hTb ht p ⟨haα, hα.2.trans (by norm_num)⟩
  have hM : Z ≤ Real.exp (11 * n) := hm.trans (Real.exp_le_exp.mpr
    (mul_le_of_le_one_right (show 0 ≤ 11 * n by positivity) hone))
  have hc := mul_le_mul_of_nonneg_right hone (show 0 ≤ 8 * B ^ 2 + 40 * n ^ 2 by positivity)
  have hC : (α * (8 * B ^ 2 + 40 * n ^ 2) / τ) * Z ≤
      weightedEnergySourceConstant (Module.finrank ℝ E) Y / τ := by
    calc
      _ ≤ (α * (8 * B ^ 2 + 40 * n ^ 2) / τ) * Real.exp (11 * n) :=
        mul_le_mul_of_nonneg_left hM (by positivity)
      _ ≤ ((8 * B ^ 2 + 40 * n ^ 2 + 5 * n / 8) / τ) * Real.exp (11 * n) := by
        apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
        apply div_le_div_of_nonneg_right _ hτ.le
        nlinarith only [hc, hn]
      _ = _ := by dsimp only [weightedEnergySourceConstant, B, n]; ring
  have hslackH := mul_nonneg (show 0 ≤ 320 * (n + 2) * (1 - α) * τ by positivity) hH
  have hcoefA : 0 ≤ 320 * (n + 2) - 40 * n * α := by
    have hh := mul_le_mul_of_nonneg_left hone hn
    nlinarith only [hh, hn]
  have hslackA := mul_nonneg (mul_nonneg hcoefA hτ.le) hA
  have hpot := kernelPotential_ge_on_inner_slab S hS hflow hcarrier hg hK ha hr hTb ht p hN
  have hh := neg_deriv_integral_exp_kernelPotential_bracket_le S hS hflow hg hK
    ⟨hat, ht.2⟩ hTb p hα hB hpot
  dsimp only at hh ⊢
  rw [hs.2.2]
  change -deriv _ t ≤ weightedEnergySourceConstant (Module.finrank ℝ E) Y / τ +
    320 * (n + 2) * τ * (H + A)
  change -deriv _ t ≤ (α * (8 * B ^ 2 + 40 * n ^ 2) / τ) * Z +
    (320 * (n + 2) * α * τ) * H + (40 * n * α * τ) * A at hh
  nlinarith only [hh, hC, hslackH, hslackA]

end RicciFlow.Bamler.Structure
