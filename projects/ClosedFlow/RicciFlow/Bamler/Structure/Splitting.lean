/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.ConservedMean

/-!
# Strong splitting maps and their normalization

Bamler III, arXiv:2009.03243v2, `Def_strong_splitting_map` and
`Lem_prop_3_strong_splitting`. The gradient Gram error is expressed as a
nonnegative extended integral so a divergent integral cannot satisfy the bound.
The canonical metric, scalar Laplacian, and conjugate measure are reused.
Heat equations at the two band endpoints use within-interval derivatives.
-/

noncomputable section

open Set MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open RicciFlow.Analysis.Heat.Evolving
open scoped Manifold ContDiff Topology ENNReal

namespace RicciFlow.Bamler.Structure

/-- Earlier endpoint of the splitting band. -/
def splittingStart (T ε r : ℝ) : ℝ := T - ε⁻¹ * r ^ 2

/-- Later endpoint of the splitting band. -/
def splittingEnd (T ε r : ℝ) : ℝ := T - ε * r ^ 2

/-- The source parameter range gives a nonempty, strictly backward time band. -/
theorem splitting_time_order {T ε r : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1) (hr : 0 < r) :
    splittingStart T ε r < splittingEnd T ε r ∧ splittingEnd T ε r < T := by
  have hi : 1 < ε⁻¹ := (one_lt_inv₀ hε₀).mpr hε₁
  have hsq : 0 < r ^ 2 := sq_pos_of_pos hr
  constructor
  · exact sub_lt_sub_left (mul_lt_mul_of_pos_right (hε₁.trans hi) hsq) T
  · exact sub_lt_self T (mul_pos hε₀ hsq)

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The actual scale-normalized, conjugate-weighted gradient Gram error. -/
def splittingGramError (g : ℝ → SmoothRiemannianMetric I M) (K : KernelFunction M)
    (T ε r : ℝ) (p : M) {k : ℕ} (y : Fin k → ℝ → M → ℝ) (i j : Fin k) : ℝ≥0∞ :=
  ENNReal.ofReal (r⁻¹ ^ 2) *
    ∫⁻ t in Icc (splittingStart T ε r) (splittingEnd T ε r),
      ∫⁻ x, ENNReal.ofReal |(g t).inner x
        (gradientFun (g t) (y i t) x) (gradientFun (g t) (y j t) x) -
        (if i = j then 1 else 0)| ∂conjugateKernelMeasure g K T p t

/-- A strong splitting map has heat components, small integrated gradient Gram
error, and zero conjugate mean. No pointwise gradient bound is imposed. -/
structure IsStrongSplittingMap (g : ℝ → SmoothRiemannianMetric I M) (K : KernelFunction M)
    (T ε r : ℝ) (p : M) {k : ℕ} (y : Fin k → ℝ → M → ℝ) : Prop where
  /-- Smoothness on the actual closed time band. -/
  smooth : ∀ i, ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (Function.uncurry (y i))
    (Icc (splittingStart T ε r) (splittingEnd T ε r) ×ˢ univ)
  /-- The actual heat equation, with one-sided endpoint derivatives. -/
  heat : ∀ i t, t ∈ Icc (splittingStart T ε r) (splittingEnd T ε r) → ∀ x,
    HasDerivWithinAt (fun s ↦ y i s x) (sliceLaplacian g t (y i t) x)
      (Icc (splittingStart T ε r) (splittingEnd T ε r)) t
  /-- Nonnegative integral form of the source's gradient Gram bound. -/
  gram : ∀ i j, splittingGramError g K T ε r p y i j ≤ ENNReal.ofReal ε
  /-- Normalization at every time, including both band endpoints. -/
  mean : ∀ i t, t ∈ Icc (splittingStart T ε r) (splittingEnd T ε r) →
    (∫ x, y i t x ∂conjugateKernelMeasure g K T p t) = 0

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M] [CompactSpace M] in
/-- A fixed-time slice of a splitting component is smooth on the whole manifold. -/
theorem splitting_component_contMDiff
    {T ε r t : ℝ} {u : ℝ → M → ℝ}
    (hu : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (Function.uncurry u)
      (Icc (splittingStart T ε r) (splittingEnd T ε r) ×ˢ univ))
    (ht : t ∈ Icc (splittingStart T ε r) (splittingEnd T ε r)) :
    ContMDiff I 𝓘(ℝ, ℝ) ∞ (u t) := by
  apply contMDiffOn_univ.mp
  exact hu.comp (contMDiffOn_const.prodMk contMDiffOn_id) (fun _ _ ↦ ⟨ht, mem_univ _⟩)

/-- Translating a smooth map by a constant vector leaves the complete
integrated gradient Gram error unchanged. -/
theorem splittingGramError_sub_const
    (g : ℝ → SmoothRiemannianMetric I M) (K : KernelFunction M)
    (T ε r : ℝ) (p : M) {k : ℕ} (y : Fin k → ℝ → M → ℝ) (v : Fin k → ℝ)
    (hy : ∀ i, ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (Function.uncurry (y i))
      (Icc (splittingStart T ε r) (splittingEnd T ε r) ×ˢ univ)) (i j : Fin k) :
    splittingGramError g K T ε r p (fun i t x ↦ y i t x - v i) i j =
      splittingGramError g K T ε r p y i j := by
  unfold splittingGramError
  congr 1
  apply setLIntegral_congr_fun measurableSet_Icc
  intro t ht
  apply lintegral_congr
  intro x
  have hgrad (m : Fin k) : gradientFun (g t) (fun x ↦ y m t x - v m) x =
      gradientFun (g t) (y m t) x := by
    rw [gradientFun_sub (g t)
      ((splitting_component_contMDiff (hy m) ht).mdifferentiableAt (by simp))
      mdifferentiableAt_const,
      gradientFun_const, sub_zero]
  rw [hgrad i, hgrad j]

variable [I.Boundaryless]

/-- Bamler III's splitting normalization: one vector normalizes every time,
while preserving both the heat equation and the gradient Gram bound.
The input is the original smooth map and the actual heat-kernel contract. -/
theorem exists_strongSplittingMap_sub_const
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b T ε r : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (has : a ≤ splittingStart T ε r) (hTb : T ≤ b)
    (hε₀ : 0 < ε) (hε₁ : ε < 1) (hr : 0 < r) (p : M) {k : ℕ}
    (y : Fin k → ℝ → M → ℝ)
    (hy : ∀ i, ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (Function.uncurry (y i))
      (Icc (splittingStart T ε r) (splittingEnd T ε r) ×ˢ univ))
    (hheat : ∀ i t, t ∈ Icc (splittingStart T ε r) (splittingEnd T ε r) → ∀ x,
      HasDerivWithinAt (fun s ↦ y i s x) (sliceLaplacian g t (y i t) x)
        (Icc (splittingStart T ε r) (splittingEnd T ε r)) t)
    (hgram : ∀ i j, splittingGramError g K T ε r p y i j ≤ ENNReal.ofReal ε) :
    ∃ v : Fin k → ℝ, IsStrongSplittingMap g K T ε r p (fun i t x ↦ y i t x - v i) := by
  let v := fun i ↦ ∫ x, y i (splittingStart T ε r) x
    ∂conjugateKernelMeasure g K T p (splittingStart T ε r)
  obtain ⟨hsd, hdT⟩ := splitting_time_order (T := T) hε₀ hε₁ hr
  refine ⟨v, ?_, ?_, ?_, ?_⟩
  · intro i
    exact (hy i).sub contMDiffOn_const
  · intro i t ht x
    have h := (hheat i t ht x).sub_const (v i)
    apply h.congr_deriv
    exact (laplacian_sub_const (LeviCivita (g t)) (g t) (v i)
      (fun z ↦ (splitting_component_contMDiff (hy i) ht).mdifferentiableAt (by simp)) x).symm
  · intro i j
    rw [splittingGramError_sub_const g K T ε r p y v hy]
    exact hgram i j
  · intro i t ht
    exact hK.integral_heat_solution_sub_mean_eq_zero has hsd hdT.le hTb
      (isHeatSolution_of_contMDiffOn g _ _ (y i) (hy i) (hheat i)) p ht

/-- The mean-zero condition at one time suffices for the entire splitting band. -/
theorem splitting_mean_eq_zero_of_eq_zero_at
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b T ε r : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (has : a ≤ splittingStart T ε r) (hTb : T ≤ b)
    (hε₀ : 0 < ε) (hε₁ : ε < 1) (hr : 0 < r) (p : M)
    {u : ℝ → M → ℝ}
    (hu : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (Function.uncurry u)
      (Icc (splittingStart T ε r) (splittingEnd T ε r) ×ˢ univ))
    (hheat : ∀ t, t ∈ Icc (splittingStart T ε r) (splittingEnd T ε r) → ∀ x,
      HasDerivWithinAt (fun s ↦ u s x) (sliceLaplacian g t (u t) x)
        (Icc (splittingStart T ε r) (splittingEnd T ε r)) t)
    {t t' : ℝ} (ht : t ∈ Icc (splittingStart T ε r) (splittingEnd T ε r))
    (ht' : t' ∈ Icc (splittingStart T ε r) (splittingEnd T ε r))
    (hzero : (∫ x, u t' x ∂conjugateKernelMeasure g K T p t') = 0) :
    (∫ x, u t x ∂conjugateKernelMeasure g K T p t) = 0 := by
  obtain ⟨hsd, hdT⟩ := splitting_time_order (T := T) hε₀ hε₁ hr
  exact hK.integral_heat_solution_eq_zero_of_eq_zero has hsd hdT.le hTb
    (isHeatSolution_of_contMDiffOn g _ _ u hu hheat) p ht ht' hzero

/-- If the original map extends as a heat solution to the pole time, every
normalizing vector equals its value at the pole. This is the second assertion
of `Lem_prop_3_strong_splitting`. -/
theorem splitting_normalizing_vector_eq_pole_value
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b T ε r : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (has : a ≤ splittingStart T ε r) (hTb : T ≤ b)
    (hε₀ : 0 < ε) (hε₁ : ε < 1) (hr : 0 < r) (p : M) {k : ℕ}
    {y y' : Fin k → ℝ → M → ℝ} {v : Fin k → ℝ}
    (hstrong : IsStrongSplittingMap g K T ε r p (fun i t x ↦ y i t x - v i))
    (hext : ∀ i, IsHeatSolution g (splittingStart T ε r) T
      (y' i (splittingStart T ε r)) (y' i))
    (heq : ∀ i t, t ∈ Icc (splittingStart T ε r) (splittingEnd T ε r) →
      ∀ x, y i t x = y' i t x) : v = fun i ↦ y' i T p := by
  obtain ⟨hsd, hdT⟩ := splitting_time_order (T := T) hε₀ hε₁ hr
  let s := splittingStart T ε r
  have hs : s ∈ Icc (splittingStart T ε r) (splittingEnd T ε r) := ⟨le_rfl, hsd.le⟩
  have hsT : s < T := hsd.trans hdT
  let := hK.isProbabilityMeasure_conjugate has hsT.le hTb p
  funext i
  have hi : Integrable (y' i s) (conjugateKernelMeasure g K T p s) :=
    ((hext i).continuous_slice ⟨le_rfl, hsT.le⟩).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hz := hstrong.mean i s hs
  have he : y i s = y' i s := funext (heq i s hs)
  change (∫ x, y i s x - v i ∂conjugateKernelMeasure g K T p s) = 0 at hz
  rw [he, integral_sub hi (integrable_const _), integral_const] at hz
  simp only [Measure.real, measure_univ, ENNReal.toReal_one, one_smul] at hz
  have hv := hK.integral_heat_solution_eq_pole_value has hsT hTb (hext i) p
    (show s ∈ Icc s T from ⟨le_rfl, hsT.le⟩)
  linarith

end RicciFlow.Bamler.Structure
