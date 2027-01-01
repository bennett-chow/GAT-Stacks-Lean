/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.AlmostEuclideanSplittingDimensionOnlyScale
import RicciFlow.Geometry.Flow.RicciFlow.IntervalSolution
import RicciFlow.Analysis.Heat.Evolving.IntervalKernel
import RicciFlow.Analysis.Heat.Evolving.KernelConnected
import Mathlib.Data.Finset.Max

/-! # Dimension-only original-interval weak splitting from literal pole data

The dimension-only gap and separation distance retain the original data.
The same original Ricci flow and interval kernel supply the common analytic
slab internally. The full target carrier is retained. The primary theorem
has the stronger positive-dimensional k=n endpoint; the strict corollary
has the source's k<n range and derives positive dimension.
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.Evolving.Pseudolocality
open RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff ENNReal

namespace RicciFlow.Bamler.Structure

/-- Actual original interval geometry derives the complete slab and weak map.
This primary includes the stronger k=n endpoint in positive dimension. -/
theorem exists_weakSplittingMap_of_dimensionOnly_separated_selfsimilar_poles_on_interval
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [T2Space M] [CompactSpace M]
    {ι : Type*} [Fintype ι] {J : RealTimeInterval}
    {S : SolutionOn (I := I) (M := M) J}
    (hinterval : OrdConnected J.carrier) (hregular : interior J.carrier ⊆ J.regular)
    (hflow : RicciFlow.Geometry.Flow.IsRicciFlowOn S.base.metric J.carrier)
    {K : KernelFunction M} (hK : IsEvolvingHeatKernelOn S.base.metric J.carrier K)
    {δ r Y D ε ℓ β D₀ : ℝ} (U : ι → ℝ) (p : ι → M) (i₀ : ι) (k : ℕ)
    (h : ∀ i, IsAlmostSelfsimilar S K (U i) δ r (p i))
    (hε : 0 < ε) (hℓ : ℓ ∈ Ioc (0 : ℝ) 1) (hk : k ≤ Module.finrank ℝ E)
    (horder : ∀ i, U i₀ ≤ U i)
    (hβ : β ≤ almostStaticFluctuationPoleGap (Module.finrank ℝ E))
    (hgap : ∀ i, U i - U i₀ ≤ β * (ℓ * r) ^ 2)
    (hDsep : potentialSeparationDimensionOnlyDistance (Module.finrank ℝ E) ≤ D₀)
    (hcard : potentialSplittingCardinalityThreshold (Module.finrank ℝ E) Y D *
      (ℓ⁻¹) ^ k ≤ (Fintype.card ι : ℝ))
    (hsmall : δ ≤ potentialSplittingDimensionOnlySelfsimilarThreshold (Module.finrank ℝ E) Y D ε ℓ)
    (hanchor : ∀ i, -Y ≤ pointedNashEntropy S.base.metric K (U i - r ^ 2) (U i) (p i)) :
    let a := splittingStart (U i₀) δ r
    let haT : a < U i₀ := sub_lt_self (U i₀)
      (mul_pos (inv_pos.mpr (h i₀).epsilon_pos) (sq_pos_of_pos (h i₀).radius_pos))
    let haU : ∀ i, splittingStart (U i) δ r < U i := fun i =>
      sub_lt_self (U i) (mul_pos (inv_pos.mpr (h i).epsilon_pos)
        (sq_pos_of_pos (h i).radius_pos))
    let hslab : ∀ i, Icc a (U i) ⊆ J.carrier := fun i =>
      hinterval.out ((h i₀).time_domain ⟨le_rfl, haT.le⟩)
        ((h i).time_domain ⟨(haU i).le, le_rfl⟩)
    let hKs := fun i => hK a (U i) (haT.trans_le (horder i)) (hslab i)
    letI : PreconnectedSpace M := (hKs i₀).preconnectedSpace (haT.trans_le (horder i₀))
    let hav : a ≤ U i₀ - 10 * r ^ 2 := by
      have hδ10 : δ ≤ 1 / 10 := ((hsmall.trans (min_le_right _ _)).trans
        (min_le_left _ _)).trans (min_le_left _ _)
      have hinv := inv_anti₀ (h i₀).epsilon_pos hδ10
      norm_num at hinv
      have hm := mul_le_mul_of_nonneg_right hinv (sq_nonneg r)
      change U i₀ - δ⁻¹ * r ^ 2 ≤ _
      linarith only [hm]
    let haw : a ≤ U i₀ - r ^ 2 := hav.trans (by nlinarith only [sq_nonneg r])
    let hwT : U i₀ - r ^ 2 ≤ U i₀ := sub_le_self _ (sq_nonneg r)
    let hvT : U i₀ - 10 * r ^ 2 ≤ U i₀ := sub_le_self _ (by positivity)
    (∀ i, (riemannianWassersteinOne (S.base.metric (U i₀ - r ^ 2))
      (conjugateKernelProbability S.base.metric K (hKs i) haw (hwT.trans (horder i)) le_rfl (p i))
      (conjugateKernelProbability S.base.metric K (hKs i₀) hav hvT le_rfl (p i₀))).toReal ≤ D * r) →
    let havℓ : a ≤ U i₀ - 2 * ℓ ^ 2 * r ^ 2 := by
      have hh : ℓ ^ 2 ≤ 1 := by simpa using pow_le_pow_left₀ hℓ.1.le hℓ.2 2
      have hm := mul_le_mul_of_nonneg_right hh (sq_nonneg r)
      exact hav.trans (by nlinarith only [hm, sq_nonneg r])
    let hvℓT : U i₀ - 2 * ℓ ^ 2 * r ^ 2 ≤ U i₀ := sub_le_self _ (by positivity)
    Pairwise (fun i j => D₀ * ℓ * r ≤
      (riemannianWassersteinOne (S.base.metric (U i₀ - 2 * ℓ ^ 2 * r ^ 2))
        (conjugateKernelProbability S.base.metric K (hKs i) havℓ
          (hvℓT.trans (horder i)) le_rfl (p i))
        (conjugateKernelProbability S.base.metric K (hKs j) havℓ
          (hvℓT.trans (horder j)) le_rfl (p j))).toReal) →
    Icc (splittingStart (U i₀) ε r) (U i₀) ⊆ J.carrier ∧
    ∃ y : Fin (k + 1) → ℝ → M → ℝ,
      IsWeakSplittingMap S.base.metric K (U i₀) ε r (p i₀) y := by
  classical
  dsimp only
  intro hD hsep
  let a := splittingStart (U i₀) δ r
  have haT : a < U i₀ := sub_lt_self (U i₀)
    (mul_pos (inv_pos.mpr (h i₀).epsilon_pos) (sq_pos_of_pos (h i₀).radius_pos))
  have haU (i : ι) : splittingStart (U i) δ r < U i :=
    sub_lt_self (U i) (mul_pos (inv_pos.mpr (h i).epsilon_pos)
      (sq_pos_of_pos (h i).radius_pos))
  have hslab (i : ι) : Icc a (U i) ⊆ J.carrier :=
    hinterval.out ((h i₀).time_domain ⟨le_rfl, haT.le⟩)
      ((h i).time_domain ⟨(haU i).le, le_rfl⟩)
  have hKs (i : ι) := hK a (U i) (haT.trans_le (horder i)) (hslab i)
  let : PreconnectedSpace M := (hKs i₀).preconnectedSpace (haT.trans_le (horder i₀))
  let : ConnectedSpace M := ⟨⟨p i₀⟩⟩
  obtain ⟨imax, _, hmax⟩ := Finset.exists_max_image Finset.univ U
    ⟨i₀, Finset.mem_univ i₀⟩
  have hUb (i : ι) : U i ≤ U imax := hmax i (Finset.mem_univ i)
  have hab : a < U imax := haT.trans_le (hUb i₀)
  have hS : IsSolutionOn S :=
    hflow.isSolutionOn_of_ordConnected hinterval hab (hslab imax)
  have hg : MetricFamilyLocallySmoothOn S.base.metric a (U imax) :=
    metricFamilyLocallySmoothOn_of_locallySmoothOn hflow.metric_local_extension
      (hslab imax)
  have hreg : Ioo a (U imax) ⊆ J.regular :=
    ((isOpen_Ioo.subset_interior_iff).mpr
      (Ioo_subset_Icc_self.trans (hslab imax))).trans hregular
  have hδε : δ ≤ ε := (hsmall.trans (min_le_left _ _)).trans (min_le_left _ _)
  have hstart : a ≤ splittingStart (U i₀) ε r :=
    sub_le_sub_left (mul_le_mul_of_nonneg_right
      (inv_anti₀ (h i₀).epsilon_pos hδε) (sq_nonneg r)) (U i₀)
  refine ⟨(Icc_subset_Icc hstart le_rfl).trans (h i₀).time_domain, ?_⟩
  apply exists_weakSplittingMap_of_dimensionOnly_separated_selfsimilar_poles_at_scale
    U p i₀ k h hS
    (hKs imax) hg hreg (hslab imax) le_rfl hUb hε hℓ hk horder hβ hgap hDsep hcard
    hsmall hanchor
  · simpa only [conjugateKernelProbability] using hD
  · simpa only [conjugateKernelProbability] using hsep

/-- The printed k<n source range needs no separate positive-dimension premise. -/
theorem
    exists_weakSplittingMap_of_dimensionOnly_separated_selfsimilar_poles_on_interval_of_lt_finrank
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [T2Space M] [CompactSpace M]
    {ι : Type*} [Fintype ι] {J : RealTimeInterval}
    {S : SolutionOn (I := I) (M := M) J}
    (hinterval : OrdConnected J.carrier) (hregular : interior J.carrier ⊆ J.regular)
    (hflow : RicciFlow.Geometry.Flow.IsRicciFlowOn S.base.metric J.carrier)
    {K : KernelFunction M} (hK : IsEvolvingHeatKernelOn S.base.metric J.carrier K)
    {δ r Y D ε ℓ β D₀ : ℝ} (U : ι → ℝ) (p : ι → M) (i₀ : ι) (k : ℕ)
    (h : ∀ i, IsAlmostSelfsimilar S K (U i) δ r (p i))
    (hε : 0 < ε) (hℓ : ℓ ∈ Ioc (0 : ℝ) 1) (hk : k < Module.finrank ℝ E)
    (horder : ∀ i, U i₀ ≤ U i)
    (hβ : β ≤ almostStaticFluctuationPoleGap (Module.finrank ℝ E))
    (hgap : ∀ i, U i - U i₀ ≤ β * (ℓ * r) ^ 2)
    (hDsep : potentialSeparationDimensionOnlyDistance (Module.finrank ℝ E) ≤ D₀)
    (hcard : potentialSplittingCardinalityThreshold (Module.finrank ℝ E) Y D *
      (ℓ⁻¹) ^ k ≤ (Fintype.card ι : ℝ))
    (hsmall : δ ≤ potentialSplittingDimensionOnlySelfsimilarThreshold (Module.finrank ℝ E) Y D ε ℓ)
    (hanchor : ∀ i, -Y ≤ pointedNashEntropy S.base.metric K (U i - r ^ 2) (U i) (p i)) :
    let a := splittingStart (U i₀) δ r
    let haT : a < U i₀ := sub_lt_self (U i₀)
      (mul_pos (inv_pos.mpr (h i₀).epsilon_pos) (sq_pos_of_pos (h i₀).radius_pos))
    let haU : ∀ i, splittingStart (U i) δ r < U i := fun i =>
      sub_lt_self (U i) (mul_pos (inv_pos.mpr (h i).epsilon_pos)
        (sq_pos_of_pos (h i).radius_pos))
    let hslab : ∀ i, Icc a (U i) ⊆ J.carrier := fun i =>
      hinterval.out ((h i₀).time_domain ⟨le_rfl, haT.le⟩)
        ((h i).time_domain ⟨(haU i).le, le_rfl⟩)
    let hKs := fun i => hK a (U i) (haT.trans_le (horder i)) (hslab i)
    letI : PreconnectedSpace M := (hKs i₀).preconnectedSpace (haT.trans_le (horder i₀))
    let hav : a ≤ U i₀ - 10 * r ^ 2 := by
      have hδ10 : δ ≤ 1 / 10 := ((hsmall.trans (min_le_right _ _)).trans
        (min_le_left _ _)).trans (min_le_left _ _)
      have hinv := inv_anti₀ (h i₀).epsilon_pos hδ10
      norm_num at hinv
      have hm := mul_le_mul_of_nonneg_right hinv (sq_nonneg r)
      change U i₀ - δ⁻¹ * r ^ 2 ≤ _
      linarith only [hm]
    let haw : a ≤ U i₀ - r ^ 2 := hav.trans (by nlinarith only [sq_nonneg r])
    let hwT : U i₀ - r ^ 2 ≤ U i₀ := sub_le_self _ (sq_nonneg r)
    let hvT : U i₀ - 10 * r ^ 2 ≤ U i₀ := sub_le_self _ (by positivity)
    (∀ i, (riemannianWassersteinOne (S.base.metric (U i₀ - r ^ 2))
      (conjugateKernelProbability S.base.metric K (hKs i) haw (hwT.trans (horder i)) le_rfl (p i))
      (conjugateKernelProbability S.base.metric K (hKs i₀) hav hvT le_rfl (p i₀))).toReal ≤ D * r) →
    let havℓ : a ≤ U i₀ - 2 * ℓ ^ 2 * r ^ 2 := by
      have hh : ℓ ^ 2 ≤ 1 := by simpa using pow_le_pow_left₀ hℓ.1.le hℓ.2 2
      have hm := mul_le_mul_of_nonneg_right hh (sq_nonneg r)
      exact hav.trans (by nlinarith only [hm, sq_nonneg r])
    let hvℓT : U i₀ - 2 * ℓ ^ 2 * r ^ 2 ≤ U i₀ := sub_le_self _ (by positivity)
    Pairwise (fun i j => D₀ * ℓ * r ≤
      (riemannianWassersteinOne (S.base.metric (U i₀ - 2 * ℓ ^ 2 * r ^ 2))
        (conjugateKernelProbability S.base.metric K (hKs i) havℓ
          (hvℓT.trans (horder i)) le_rfl (p i))
        (conjugateKernelProbability S.base.metric K (hKs j) havℓ
          (hvℓT.trans (horder j)) le_rfl (p j))).toReal) →
    Icc (splittingStart (U i₀) ε r) (U i₀) ⊆ J.carrier ∧
    ∃ y : Fin (k + 1) → ℝ → M → ℝ,
      IsWeakSplittingMap S.base.metric K (U i₀) ε r (p i₀) y := by
  let : NeZero (Module.finrank ℝ E) := ⟨Nat.ne_of_gt ((Nat.zero_le k).trans_lt hk)⟩
  exact exists_weakSplittingMap_of_dimensionOnly_separated_selfsimilar_poles_on_interval
    hinterval hregular hflow hK U p i₀ k h hε hℓ hk.le horder hβ hgap hDsep hcard
    hsmall hanchor

end RicciFlow.Bamler.Structure
