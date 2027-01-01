/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.PotentialSplittingDimensionOnlyParameters
import RicciFlow.Bamler.Structure.PotentialSeparationDimensionOnly
import RicciFlow.Bamler.Structure.PotentialDifferenceGradientInner
import RicciFlow.Bamler.Structure.PotentialDifferenceSourceHeatError
import RicciFlow.Bamler.Structure.WeakSplittingFromEnergySeparation
import RicciFlow.Bamler.Structure.WeakSplittingMonotonicity

import RicciFlow.Bamler.Structure.SplittingMixedTimeTransport

/-! # Dimension-only distance for original-family unit splitting

The original mixed-time pole data produces the common-time transport needed by
H31b, which supplies coefficient-one energy separation. All other source budgets
and the cardinality constant are unchanged. The primary theorem includes the
positive-dimensional k=n endpoint beyond the source range k<n.
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.PDE.RicciFlow.Entropy
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff ENNReal

namespace RicciFlow.Bamler.Structure

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [ConnectedSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Original all-indices mixed-time transport and earlier pole separation
produce an actual weak splitting map for every positive target tolerance.
The distance and pole-gap coefficients depend only on dimension; all numerical
choices precede the original family. The k=n endpoint requires positive rank. -/
theorem exists_weakSplittingMap_of_dimensionOnly_separated_selfsimilar_poles
    {ι : Type*} [Fintype ι] {J : RealTimeInterval}
    {S : SolutionOn (I := I) (M := M) J} {K : KernelFunction M}
    {a b δ Y D ε ℓ D₀ : ℝ} (U : ι → ℝ) (p : ι → M) (i₀ : ι) (k : ℕ)
    (h : ∀ i, IsAlmostSelfsimilar S K (U i) δ 1 (p i))
    (hS : IsSolutionOn S) (hK : IsEvolvingHeatKernel S.base.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.base.metric a b)
    (hflow : Ioo a b ⊆ J.regular) (hcarrier : Icc a b ⊆ J.carrier)
    (ha : a ≤ splittingStart (U i₀) δ 1) (hUb : ∀ i, U i ≤ b)
    (hε : 0 < ε) (hℓ : ℓ ∈ Ioc (0 : ℝ) 1) (hk : k ≤ Module.finrank ℝ E)
    (horder : ∀ i, U i₀ ≤ U i)
    (hgap : ∀ i, U i - U i₀ ≤ almostStaticFluctuationPoleGap (Module.finrank ℝ E) * ℓ ^ 2)
    (hDsep : potentialSeparationDimensionOnlyDistance (Module.finrank ℝ E) ≤ D₀)
    (hcard : potentialSplittingCardinalityThreshold (Module.finrank ℝ E) Y D *
      (ℓ⁻¹) ^ k ≤ (Fintype.card ι : ℝ))
    (hsmall : δ ≤ potentialSplittingDimensionOnlySelfsimilarThreshold (Module.finrank ℝ E) Y D ε ℓ)
    (hanchor : ∀ i, -Y ≤ pointedNashEntropy S.base.metric K (U i - 1) (U i) (p i)) :
    let hav : a ≤ U i₀ - 10 := by
      have hδ10 : δ ≤ 1 / 10 := ((hsmall.trans (min_le_right _ _)).trans
        (min_le_left _ _)).trans (min_le_left _ _)
      have hinv := inv_anti₀ (h i₀).epsilon_pos hδ10
      norm_num at hinv
      have hh : a ≤ U i₀ - δ⁻¹ := by
        simpa only [splittingStart, one_pow, mul_one] using ha
      linarith only [hh, hinv]
    let haw : a ≤ U i₀ - 1 := hav.trans (by linarith)
    let hwT : U i₀ - 1 ≤ U i₀ := by linarith
    let hvT : U i₀ - 10 ≤ U i₀ := by linarith
    (∀ i, (riemannianWassersteinOne (S.base.metric (U i₀ - 1))
      (conjugateKernelProbability S.base.metric K hK haw (hwT.trans (horder i)) (hUb i) (p i))
      (conjugateKernelProbability S.base.metric K hK hav hvT (hUb i₀) (p i₀))).toReal ≤ D) →
    let havℓ : a ≤ U i₀ - 2 * ℓ ^ 2 := by
      have hh : ℓ ^ 2 ≤ 1 := by simpa using pow_le_pow_left₀ hℓ.1.le hℓ.2 2
      exact hav.trans (by linarith only [hh])
    let hvℓT : U i₀ - 2 * ℓ ^ 2 ≤ U i₀ := by nlinarith only [sq_nonneg ℓ]
    Pairwise (fun i j => D₀ * ℓ ≤
      (riemannianWassersteinOne (S.base.metric (U i₀ - 2 * ℓ ^ 2))
        (conjugateKernelProbability S.base.metric K hK havℓ
          (hvℓT.trans (horder i)) (hUb i) (p i))
        (conjugateKernelProbability S.base.metric K hK havℓ
          (hvℓT.trans (horder j)) (hUb j) (p j))).toReal) →
    ∃ y : Fin (k + 1) → ℝ → M → ℝ,
      IsWeakSplittingMap S.base.metric K (U i₀) ε 1 (p i₀) y := by
  classical
  dsimp only
  intro hD hseparation
  let n := Module.finrank ℝ E
  let T := U i₀
  let A := 1 + |potentialDifferenceBaseGradientEnergyBound n Y D|
  let θ := min ε (1 / 2)
  let η := weakSplittingErrorTolerance (n + 1) A ℓ θ
  let C := weakSplittingCoefficientSumBound (n + 1) A ℓ
  let u := fun i => kernelPotentialDifference S.base.metric K T (U i) 1 (p i₀) (p i)
  have hA : 0 < A := by
    dsimp only [A]
    linarith only [abs_nonneg (potentialDifferenceBaseGradientEnergyBound n Y D)]
  have hθ : θ ∈ Ioc (0 : ℝ) (1 / 2) := ⟨lt_min hε (by norm_num), min_le_right _ _⟩
  have hθ₁ : θ ∈ Ioc (0 : ℝ) 1 := ⟨hθ.1, hθ.2.trans (by norm_num)⟩
  have hηspec := weakSplittingErrorTolerance_spec (n + 1) A ℓ hθ₁
  have hη : 0 < η := hηspec.1
  have hcaps : δ ≤ θ ∧
      δ ≤ potentialDifferenceSourceLargeBudgetThreshold n Y D 1 2 ∧
      δ ≤ almostStaticFluctuationSelfsimilarThreshold n Y D (ℓ ^ 2) ∧
      δ ≤ potentialDifferenceInnerThreshold n Y D θ η ∧
      δ ≤ potentialDifferenceSourceSmallBudgetThreshold n Y D θ θ⁻¹ η := by
    simpa only [θ, A, η] using
      potentialSplittingDimensionOnlySelfsimilarThreshold_spec n Y D ε ℓ hsmall
  obtain ⟨hδθ, hδbase, hδsep, hδinner, hδheat⟩ := hcaps
  have has : a ≤ T - θ⁻¹ := by
    have hh := ha.trans (sub_le_sub_left (mul_le_mul_of_nonneg_right
      (inv_anti₀ (h i₀).epsilon_pos hδθ) (sq_nonneg (1 : ℝ))) T)
    simpa only [splittingStart, one_pow, mul_one] using hh
  have hdT : T - θ < T := sub_lt_self T hθ.1
  have hlength : θ ≤ θ⁻¹ := hθ₁.2.trans ((one_le_inv₀ hθ.1).mpr hθ₁.2)
  have hρ : ℓ ^ 2 ∈ Ioc (0 : ℝ) 1 :=
    ⟨sq_pos_of_pos hℓ.1, by simpa using pow_le_pow_left₀ hℓ.1.le hℓ.2 2⟩
  have htimegap (i : ι) : |T - U i| ≤ 1 := by
    have hβ : almostStaticFluctuationPoleGap n ≤ 1 / 10 :=
      (almostStaticFluctuationPoleGap_spec n).2.2.2
    have hh : U i - T ≤ 1 := (hgap i).trans
      ((mul_le_mul_of_nonneg_left hρ.2 (almostStaticFluctuationPoleGap_spec n).1.le).trans (by
        simpa only [mul_one] using hβ.trans (by norm_num)))
    rw [abs_of_nonpos (sub_nonpos.mpr (horder i))]
    linarith only [hh]
  have hu (i : ι) : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry (u i))
      (Icc (T - θ⁻¹) (T - θ) ×ˢ univ) :=
    (kernelPotentialDifference_contMDiffOn hK (hUb i₀) (hUb i) 1 (p i₀) (p i)).mono
      (prod_mono (fun t ht => ⟨has.trans ht.1,
        lt_min (ht.2.trans_lt hdT) ((ht.2.trans_lt hdT).trans_le (horder i))⟩) Subset.rfl)
  have henergy (i : ι) : (∫ t in (T - 2)..(T - 1), ∫ x,
      normGradSqFun (S.base.metric t) (u i t) x
        ∂conjugateKernelMeasure S.base.metric K T (p i₀) t) ≤ A ^ 2 := by
    have hh := (h i₀).kernelPotentialDifference_gradient_energy_on_base_band (h i) hS hK hg
      hflow hcarrier ha (hUb i₀) (hUb i) (horder i) hδbase
      (hanchor i₀) (hanchor i) (htimegap i) (hD i₀) (hD i)
    apply hh.2.trans
    dsimp only [A]
    nlinarith only [le_abs_self (potentialDifferenceBaseGradientEnergyBound n Y D),
      abs_nonneg (potentialDifferenceBaseGradientEnergyBound n Y D),
      sq_nonneg |potentialDifferenceBaseGradientEnergyBound n Y D|]
  have ha10 : a ≤ T - 10 := by
    have hδ10 : δ ≤ 1 / 10 := hδbase.trans (min_le_left _ _)
    have hinv := inv_anti₀ (h i₀).epsilon_pos hδ10
    norm_num at hinv
    have hh : a ≤ T - δ⁻¹ := by
      simpa only [splittingStart, one_pow, mul_one] using ha
    linarith only [hh, hinv]
  have haw : a ≤ T - 1 := ha10.trans (by linarith)
  have hwT : T - 1 ≤ T := by linarith
  have hcommon (i : ι) :
      (riemannianWassersteinOne (S.base.metric (T - 1))
        (conjugateKernelProbability S.base.metric K hK haw hwT (hUb i₀) (p i₀))
        (conjugateKernelProbability S.base.metric K hK haw
          (hwT.trans (horder i)) (hUb i) (p i))).toReal ≤ 2 * D := by
    have hh := splitting_common_time_wasserstein_le_of_source_bounds
      (r := 1) (D := D) hK (by simpa only [one_pow, mul_one] using ha10)
      (horder i) (hUb i₀) (hUb i) (p i₀) (p i)
      (by simpa only [one_pow, mul_one] using hD i₀)
      (by simpa only [one_pow, mul_one] using hD i)
    simpa only [one_pow, mul_one] using hh
  have hsep : Pairwise (fun i j => ℓ ^ 2 ≤ ∫ t in (T - 2)..(T - 1), ∫ x,
      normGradSqFun (S.base.metric t) (fun y => u i t y - u j t y) x
        ∂conjugateKernelMeasure S.base.metric K T (p i₀) t) := by
    intro i j hij
    apply (h i₀).kernelPotentialDifference_gradient_energy_ge_of_dimensionOnly_common_transport
      (h i) (h j) hS hK hg hflow hcarrier ha (hUb i₀) (hUb i) (hUb j)
      hρ (horder i) (horder j) hDsep hδsep (hanchor i₀) (hanchor i) (hanchor j)
      (hgap i) (hgap j) (hcommon i) (hcommon j)
    simpa only [Real.sqrt_sq hℓ.1.le] using hseparation hij
  have hheat (i : ι) : (∫ t in (T - θ⁻¹)..(T - θ), ∫ x,
      |deriv (fun r => u i r x) t - laplacian (LeviCivita (S.base.metric t))
        (S.base.metric t) (u i t) x| ∂conjugateKernelMeasure S.base.metric K T (p i₀) t) ≤
          η := by
    exact ((h i₀).kernelPotentialDifference_heat_error_of_source_transport (h i) hS hK hg
      hflow hcarrier ha (hUb i₀) (hUb i) hθ.1 hη hlength (horder i) hδheat
      (hanchor i₀) (hanchor i) (htimegap i) (hD i₀) (hD i)).2
  have hpair (i j : ι) : ∃ q : ℝ, (∫ t in (T - θ⁻¹)..(T - θ), ∫ x,
      |(S.base.metric t).inner x (gradientFun (S.base.metric t) (u i t) x)
        (gradientFun (S.base.metric t) (u j t) x) - q|
          ∂conjugateKernelMeasure S.base.metric K T (p i₀) t) ≤ η := by
    obtain ⟨q, _, _, _, hq⟩ :=
      (h i₀).kernelPotentialDifference_gradient_inner_almost_constant (h i) (h j) hS hK hg
        hflow hcarrier ha (hUb i₀) (hUb i) (hUb j) hθ₁ hη (horder i) (horder j) hδinner
        (hanchor i₀) (hanchor i) (hanchor j) (htimegap i) (htimegap j) (hD i₀) (hD i) (hD j)
    exact ⟨q, hq⟩
  let m := Nat.ceil ((16 * A / ℓ + 1) ^ k) + 1
  let B := InnerProductSpace.orthonormalCoefficientBound A ℓ (k + 1)
  have hcoef : (m : ℝ) * B ≤ C :=
    selected_coefficient_sum_bound_le (Nat.lt_succ_of_le hk) hA hℓ.1
  have hcoef0 : 0 ≤ (m : ℝ) * B := mul_nonneg (Nat.cast_nonneg _)
    (InnerProductSpace.orthonormalCoefficientBound_nonneg A ℓ (k + 1))
  have hheatBudget : (m : ℝ) * B * η ≤ θ :=
    (mul_le_mul_of_nonneg_right hcoef hη.le).trans hηspec.2.1
  have hfactor : 0 ≤ 1 + (θ⁻¹ - θ) := by
    have hh := (one_le_inv₀ hθ.1).mpr hθ₁.2
    linarith only [hh, hθ₁.2]
  have hgramBudget : ((m : ℝ) * B) ^ 2 * (1 + (θ⁻¹ - θ)) * η ≤ θ :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ hcoef0 hcoef 2) hfactor) hη.le).trans hηspec.2.2
  obtain ⟨y, hy⟩ := exists_weakSplittingMap_of_energy_separation hK hg has (hUb i₀) hθ
    hη.le (p i₀) u hu k hA hℓ.1 henergy hsep
    (ceil_packing_lt_of_potentialSplitting_cardinality Y D hk hℓ hcard)
    hheat hpair hheatBudget hgramBudget
  exact ⟨y, hy.mono hθ.1 (min_le_left _ _)⟩

end RicciFlow.Bamler.Structure
