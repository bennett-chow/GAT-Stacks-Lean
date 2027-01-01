/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.CommonAlmostEuclideanSplitting
import RicciFlow.Bamler.Structure.WeakToStrongRicciFlow

/-! # Strong splitting from separated poles and common-time transport -/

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

/-- Original selfsimilar poles with actual common-time transport
bounds and earlier Wasserstein separation produce an actual strong
(k+1,epsilon,1)-splitting map. All thresholds are chosen before the pole
family and are uniform in k<=n and its cardinality. The endpoint k=n supplies the
dimension obstruction needed by the later covering argument. -/
theorem exists_strongSplittingMap_of_common_transport_poles
    {ι : Type*} [Fintype ι] {J : RealTimeInterval}
    {S : SolutionOn (I := I) (M := M) J} {K : KernelFunction M}
    {a b δ Y D ε ℓ D₀ w : ℝ} (U : ι → ℝ) (p : ι → M) (i₀ : ι) (k : ℕ)
    (h : ∀ i, IsAlmostSelfsimilar S K (U i) δ 1 (p i))
    (hS : IsSolutionOn S) (hK : IsEvolvingHeatKernel S.base.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.base.metric a b)
    (hflow : Ioo a b ⊆ J.regular) (hcarrier : Icc a b ⊆ J.carrier)
    (ha : a ≤ splittingStart (U i₀) δ 1) (hUb : ∀ i, U i ≤ b)
    (hε : 0 < ε) (hℓ : ℓ ∈ Ioc (0 : ℝ) 1) (hk : k ≤ Module.finrank ℝ E)
    (horder : ∀ i, U i₀ ≤ U i)
    (hgap : ∀ i, U i - U i₀ ≤ potentialSeparationPoleGap (Module.finrank ℝ E) * ℓ ^ 2)
    (hDsep : potentialSeparationDistanceThreshold (Module.finrank ℝ E) Y ≤ D₀)
    (hcard : potentialCommonSplittingCardinalityThreshold (Module.finrank ℝ E) Y D *
      (ℓ⁻¹) ^ k ≤ (Fintype.card ι : ℝ))
    (hsmall : δ ≤ potentialCommonSplittingSelfsimilarThreshold (Module.finrank ℝ E) Y D
      (weakToStrongSplittingThreshold ε) ℓ)
    (hanchor : ∀ i, -Y ≤ pointedNashEntropy S.base.metric K (U i - 1) (U i) (p i))
    (hw : w ∈ Icc (U i₀ - 2) (U i₀)) :
    let hav : a ≤ U i₀ - 10 := by
      have hδsep : δ ≤ potentialSeparationCommonThreshold
          (Module.finrank ℝ E) Y D (1 / 2) (ℓ ^ 2) :=
        ((hsmall.trans (min_le_right _ _)).trans (min_le_right _ _)).trans (min_le_left _ _)
      have hδ10 : δ ≤ 1 / 10 := ((hδsep.trans (min_le_left _ _)).trans
        (min_le_right _ _)).trans (min_le_left _ _)
      have hinv := inv_anti₀ (h i₀).epsilon_pos hδ10
      norm_num at hinv
      have hh : a ≤ U i₀ - δ⁻¹ := by
        simpa only [splittingStart, one_pow, mul_one] using ha
      linarith only [hh, hinv]
    let haw : a ≤ w := hav.trans (by linarith only [hw.1])
    (∀ i, (riemannianWassersteinOne (S.base.metric w)
      (conjugateKernelProbability S.base.metric K hK haw hw.2 (hUb i₀) (p i₀))
      (conjugateKernelProbability S.base.metric K hK haw (hw.2.trans (horder i))
        (hUb i) (p i))).toReal ≤ D) →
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
      IsStrongSplittingMap S.base.metric K (U i₀) ε 1 (p i₀) y := by
  dsimp only
  intro htransport hsep
  have hβ : 0 < weakToStrongSplittingThreshold ε := weakToStrongSplittingThreshold_pos ε
  obtain ⟨y, hy⟩ := exists_weakSplittingMap_of_common_transport_poles
    U p i₀ k h hS hK hg hflow hcarrier ha hUb hβ hℓ hk horder hgap hDsep hcard hsmall
    hanchor hw htransport hsep
  have hδβ : δ ≤ weakToStrongSplittingThreshold ε :=
    (hsmall.trans (min_le_left _ _)).trans (min_le_left _ _)
  have hstart : splittingStart (U i₀) δ 1 ≤
      splittingStart (U i₀) (weakToStrongSplittingThreshold ε) 1 :=
    sub_le_sub_left (mul_le_mul_of_nonneg_right
      (inv_anti₀ (h i₀).epsilon_pos hδβ) (sq_nonneg (1 : ℝ))) (U i₀)
  exact exists_strongSplittingMap_of_weak_ricciFlow hS hK hg hflow (ha.trans hstart)
    (hUb i₀) hε hβ (by norm_num) le_rfl hy

end RicciFlow.Bamler.Structure
