/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.Splitting
import RicciFlow.Analysis.Heat.Evolving.KernelWeakContinuity
import RicciFlow.Geometry.Operator.Gradient.PairingContinuity

/-!
# The gradient Gram error equals the source's finite real integral

Smoothness on the actual closed time band proves all integrability obligations.
Thus the nonnegative extended-integral definition of strong splitting has the
same gradient bound as the real integral in Bamler III.
-/

noncomputable section

open Set MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Operator
open RicciFlow.Analysis.Heat.Evolving
open scoped Manifold ContDiff Topology ENNReal

namespace RicciFlow.Bamler.Structure

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [CompactSpace M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Smooth data make the actual weighted gradient Gram integral finite and
identify the extended integral with the real integral in the source. -/
theorem splittingGramError_eq_ofReal_integral
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b T ε r : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (has : a ≤ splittingStart T ε r) (hTb : T ≤ b)
    (hε₀ : 0 < ε) (hε₁ : ε < 1) (hr : 0 < r) (p : M) {k : ℕ}
    (y : Fin k → ℝ → M → ℝ)
    (hy : ∀ i, ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (Function.uncurry (y i))
      (Icc (splittingStart T ε r) (splittingEnd T ε r) ×ˢ univ)) (i j : Fin k) :
    splittingGramError g K T ε r p y i j = ENNReal.ofReal (r⁻¹ ^ 2 *
      ∫ t in Icc (splittingStart T ε r) (splittingEnd T ε r),
        ∫ x, |(g t).inner x (gradientFun (g t) (y i t) x)
          (gradientFun (g t) (y j t) x) - (if i = j then 1 else 0)|
          ∂conjugateKernelMeasure g K T p t) := by
  let J := Icc (splittingStart T ε r) (splittingEnd T ε r)
  let F := fun t x ↦ |(g t).inner x (gradientFun (g t) (y i t) x)
    (gradientFun (g t) (y j t) x) - (if i = j then 1 else 0)|
  obtain ⟨hsd, hdT⟩ := splitting_time_order (T := T) hε₀ hε₁ hr
  have hJ : J ⊆ Icc a T := fun t ht ↦ ⟨has.trans ht.1, ht.2.trans hdT.le⟩
  have hmetric := hg.contMDiffOn.mono
    (Set.prod_mono (hJ.trans (Icc_subset_Icc le_rfl hTb)) Subset.rfl)
  have hF : ContinuousOn (Function.uncurry F) (J ×ˢ univ) :=
    ((gradient_pairing_continuousOn_family g hmetric (y i) (y j) (hy i) (hy j)).sub
      continuousOn_const).abs
  have hFi (t : ℝ) (ht : t ∈ J) : Integrable (F t) (conjugateKernelMeasure g K T p t) := by
    let := hK.isProbabilityMeasure_conjugate (hJ ht).1 (hJ ht).2 hTb p
    have hc : Continuous (F t) := continuousOn_univ.mp (ContinuousOn.uncurry_left t ht hF)
    exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hmean := hK.continuousOn_conjugate_moving_integral hg
    (has.trans_lt (hsd.trans hdT)) hTb p hJ F hF
  have hi := hmean.integrableOn_Icc (μ := volume)
  have hnn : ∀ t, 0 ≤ ∫ x, F t x ∂conjugateKernelMeasure g K T p t :=
    fun t ↦ integral_nonneg (fun x ↦ abs_nonneg _)
  unfold splittingGramError
  rw [ENNReal.ofReal_mul (sq_nonneg _)]
  congr 1
  calc
    _ = ∫⁻ t in J, ENNReal.ofReal (∫ x, F t x ∂conjugateKernelMeasure g K T p t) := by
      apply setLIntegral_congr_fun measurableSet_Icc
      intro t ht
      exact (ofReal_integral_eq_lintegral_ofReal (hFi t ht)
        (Filter.Eventually.of_forall (fun x ↦ abs_nonneg _))).symm
    _ = _ := (ofReal_integral_eq_lintegral_ofReal hi (Filter.Eventually.of_forall hnn)).symm

/-- The normalization lemma with the source's real gradient-integral hypothesis.
All finiteness is derived from smoothness, compactness and the actual kernel. -/
theorem exists_strongSplittingMap_sub_const_of_integral_bound
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b T ε r : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (has : a ≤ splittingStart T ε r) (hTb : T ≤ b)
    (hε₀ : 0 < ε) (hε₁ : ε < 1) (hr : 0 < r) (p : M) {k : ℕ}
    (y : Fin k → ℝ → M → ℝ)
    (hy : ∀ i, ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (Function.uncurry (y i))
      (Icc (splittingStart T ε r) (splittingEnd T ε r) ×ˢ univ))
    (hheat : ∀ i t, t ∈ Icc (splittingStart T ε r) (splittingEnd T ε r) → ∀ x,
      HasDerivWithinAt (fun s ↦ y i s x) (sliceLaplacian g t (y i t) x)
        (Icc (splittingStart T ε r) (splittingEnd T ε r)) t)
    (hgram : ∀ i j, r⁻¹ ^ 2 *
      (∫ t in Icc (splittingStart T ε r) (splittingEnd T ε r),
        ∫ x, |(g t).inner x (gradientFun (g t) (y i t) x)
          (gradientFun (g t) (y j t) x) - (if i = j then 1 else 0)|
          ∂conjugateKernelMeasure g K T p t) ≤ ε) :
    ∃ v : Fin k → ℝ, IsStrongSplittingMap g K T ε r p (fun i t x ↦ y i t x - v i) := by
  apply exists_strongSplittingMap_sub_const hK has hTb hε₀ hε₁ hr p y hy hheat
  intro i j
  rw [splittingGramError_eq_ofReal_integral hK hg has hTb hε₀ hε₁ hr p y hy i j]
  exact ENNReal.ofReal_le_ofReal (hgram i j)

end RicciFlow.Bamler.Structure
