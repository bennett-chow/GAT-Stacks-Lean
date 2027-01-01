/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.ParabolicClusterParameters
import RicciFlow.Bamler.Structure.CommonAlmostEuclideanSplitting
import RicciFlow.Analysis.Heat.Evolving.ParabolicTransport

/-! # Actual splitting from a close-in-time cluster of disjoint P-star balls

Bamler III, arXiv:2009.03243v2, `Cl_case_all_ti_close`. This is the
unit-scale compact connected positive-dimensional claim, with actual
common transport distance 2 and constants uniform in k<=n. The proof
uses the original selfsimilarity radius and Nash anchors throughout.
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.PDE.RicciFlow.Entropy
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff ENNReal NNReal

namespace RicciFlow.Bamler.Structure

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [ConnectedSpace M]

/-- A sufficiently large close-in-time family of selfsimilar points in
one actual unit P-star ball, with disjoint small P-star balls, produces
actual weak (k+1,epsilon,1) coordinates at its earliest pole. No transport
bound or separation inequality is supplied independently of these balls. -/
theorem exists_weakSplittingMap_of_disjoint_parabolicBall_cluster
    {ι : Type*} [Fintype ι] {J : RealTimeInterval}
    {S : SolutionOn (I := I) (M := M) J} {K : KernelFunction M}
    {a b δ Y ε σ : ℝ} (U : ι → ℝ) (p : ι → M) (i₀ : ι) (k : ℕ) (o : M × ℝ)
    (h : ∀ i, IsAlmostSelfsimilar S K (U i) δ 1 (p i))
    (hS : IsSolutionOn S) (hK : IsEvolvingHeatKernel S.base.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.base.metric a b)
    (hflow : Ioo a b ⊆ J.regular) (hcarrier : Icc a b ⊆ J.carrier)
    (ha : a ≤ splittingStart (U i₀) δ 1)
    (hε : 0 < ε) (hσ : σ ∈ Ioc (0 : ℝ) 1) (hk : k ≤ Module.finrank ℝ E)
    (horder : ∀ i, U i₀ ≤ U i)
    (hspread : ∀ i, U i - U i₀ ≤ parabolicClusterPoleGap (Module.finrank ℝ E) Y * σ ^ 2)
    (hcard : parabolicClusterCardinalityThreshold (Module.finrank ℝ E) Y *
      (σ⁻¹) ^ k ≤ (Fintype.card ι : ℝ))
    (hsmall : δ ≤ parabolicClusterSelfsimilarThreshold (Module.finrank ℝ E) Y ε σ)
    (hanchor : ∀ i, -Y ≤ pointedNashEntropy S.base.metric K (U i - 1) (U i) (p i))
    (hmem : ∀ i, (p i, U i) ∈ kernelParabolicBall hK o 1) :
    let r : ℝ≥0 := ⟨σ / 10, div_nonneg hσ.1.le (by norm_num)⟩
    Pairwise (fun i j => Disjoint (kernelParabolicBall hK (p i, U i) r)
      (kernelParabolicBall hK (p j, U j) r)) →
    ∃ y : Fin (k + 1) → ℝ → M → ℝ,
      IsWeakSplittingMap S.base.metric K (U i₀) ε 1 (p i₀) y := by
  dsimp only
  intro hdis
  let n := Module.finrank ℝ E
  let T := U i₀
  let D := parabolicClusterSeparation n Y
  let C := 100 * D
  let ℓ := σ / C
  let r : ℝ≥0 := ⟨σ / 10, div_nonneg hσ.1.le (by norm_num)⟩
  let β := parabolicClusterPoleGap n Y
  have hD : 100 ≤ D := (parabolicClusterSeparation_spec n Y).1
  have hC : 0 < C := by dsimp only [C]; linarith only [hD]
  have hC100 : 100 ≤ C := by dsimp only [C]; linarith only [hD]
  have hℓ : ℓ ∈ Ioc (0 : ℝ) 1 :=
    ⟨div_pos hσ.1 hC, (div_le_one hC).mpr (hσ.2.trans (by linarith only [hC100]))⟩
  have hℓσ : ℓ ≤ σ / 100 := by
    apply (div_le_iff₀ hC).mpr
    have hh := mul_le_mul_of_nonneg_left hC100 (div_nonneg hσ.1.le (by norm_num : (0 : ℝ) ≤ 100))
    nlinarith only [hh]
  have hβcap : β ≤ 1 / 1000 := min_le_right _ _
  have hscale : β * σ ^ 2 + 2 * ℓ ^ 2 ≤ (σ / 10) ^ 2 := by
    have hp := pow_le_pow_left₀ hℓ.1.le hℓσ 2
    have hb := mul_le_mul_of_nonneg_right hβcap (sq_nonneg σ)
    nlinarith only [hp, hb, sq_nonneg σ]
  have hgap (i : ι) : U i - T ≤ potentialSeparationPoleGap n * ℓ ^ 2 := by
    calc
      _ ≤ β * σ ^ 2 := hspread i
      _ ≤ (potentialSeparationPoleGap n / C ^ 2) * σ ^ 2 :=
        mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg σ)
      _ = _ := by dsimp only [ℓ]; rw [div_pow]; ring
  have hcard' : potentialCommonSplittingCardinalityThreshold n Y 2 * (ℓ⁻¹) ^ k ≤
      (Fintype.card ι : ℝ) := by
    have hinv : ℓ⁻¹ = C * σ⁻¹ := by dsimp only [ℓ]; rw [inv_div, div_eq_mul_inv]
    have hp : C ^ k ≤ C ^ n := pow_le_pow_right₀ (by linarith only [hC100]) hk
    calc
      _ = potentialCommonSplittingCardinalityThreshold n Y 2 * C ^ k * (σ⁻¹) ^ k := by
        rw [hinv, mul_pow]; ring
      _ ≤ potentialCommonSplittingCardinalityThreshold n Y 2 * C ^ n * (σ⁻¹) ^ k :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp
          (potentialCommonSplittingCardinalityThreshold_pos n Y 2).le)
          (pow_nonneg (inv_nonneg.mpr hσ.1.le) k)
      _ ≤ _ := hcard
  have hsmall' : δ ≤ potentialCommonSplittingSelfsimilarThreshold n Y 2 ε ℓ := hsmall
  have hδsep : δ ≤ potentialSeparationCommonThreshold n Y 2 (1 / 2) (ℓ ^ 2) :=
    ((hsmall'.trans (min_le_right _ _)).trans (min_le_right _ _)).trans (min_le_left _ _)
  have hδ10 : δ ≤ 1 / 10 := ((hδsep.trans (min_le_left _ _)).trans
    (min_le_right _ _)).trans (min_le_left _ _)
  have ha10 : a ≤ T - 10 := by
    have hinv := inv_anti₀ (h i₀).epsilon_pos hδ10
    norm_num at hinv
    have hh : a ≤ T - δ⁻¹ := by simpa only [splittingStart, one_pow, mul_one] using ha
    linarith only [hh, hinv]
  have hUb (i : ι) : U i ≤ b := (kernelParabolicNeighborhood_time_bounds hK (hmem i)).2.2.2.1
  have hSR : ∀ t ∈ Ioo a b, ∀ (q : M) (v : TangentSpace I q),
      -2 * ricciTensor (S.base.metric t) q v v ≤
        deriv (fun s => (S.base.metric s).inner q v v) t := by
    intro t ht q v
    have hh := metricDerivAt S hS ⟨t, hflow ht⟩ q v v
    change HasDerivAt _ (-2 * metricRicciAt (S.base.metric t) q (vec2 v v)) t at hh
    simpa only [SolutionOn.family_metric,
      DifferentialGeometry.metricRicciAt_apply_eq_ricciTensor] using hh.deriv.ge
  have hσsq : σ ^ 2 ≤ 1 := by simpa using pow_le_pow_left₀ hσ.1.le hσ.2 2
  have hrSq : ((r ^ 2 : ℝ≥0) : ℝ) ≤ 1 := by
    change (σ / 10) ^ 2 ≤ 1
    nlinarith only [hσsq]
  have hbase (i : ι) : a ≤ U i - (r ^ 2 : ℝ≥0) :=
    ha10.trans (by linarith only [horder i, hrSq])
  have hr : 0 < r := by
    change (0 : ℝ) < σ / 10
    exact div_pos hσ.1 (by norm_num)
  refine exists_weakSplittingMap_of_common_transport_poles U p i₀ k h hS hK hg hflow hcarrier
    ha hUb hε hℓ hk horder hgap (parabolicClusterSeparation_spec n Y).2 hcard' hsmall'
    hanchor (show T - 2 ∈ Icc (T - 2) T from ⟨le_rfl, by linarith⟩) ?_ ?_
  · intro i
    have hu : T ≤ o.2 + 1 := by
      simpa only [one_pow, NNReal.coe_one] using
        (kernelParabolicNeighborhood_time_bounds hK (hmem i₀)).2.2.2.2
    have hw : T - 2 ∈ Icc a (o.2 - (1 ^ 2 : ℝ≥0)) := by
      constructor
      · linarith only [ha10]
      · simpa only [one_pow, NNReal.coe_one] using (show T - 2 ≤ o.2 - 1 by linarith only [hu])
    have hh := wassersteinOne_lt_two_mul_of_mem_kernelParabolicNeighborhood
      hK hg hSR (hmem i₀) (hmem i) hw
    simpa only [NNReal.coe_one, mul_one] using hh.le
  · intro i j hij
    have hupper : U j ≤ U i + (r ^ 2 : ℝ≥0) := by
      change U j ≤ U i + (σ / 10) ^ 2
      linarith only [hspread j, horder i, hscale, sq_nonneg ℓ]
    have ht : T - 2 * ℓ ^ 2 ∈ Icc (U i - (r ^ 2 : ℝ≥0)) (min (U i) (U j)) := by
      constructor
      · change U i - (σ / 10) ^ 2 ≤ T - 2 * ℓ ^ 2
        linarith only [hspread i, hscale]
      · exact le_min (by linarith only [horder i, sq_nonneg ℓ])
          (by linarith only [horder j, sq_nonneg ℓ])
    have hsep := radius_le_wassersteinOne_of_disjoint_kernelParabolicBalls
      hK hg hSR (p i, U i) (p j, U j) r hr (hUb i) (hUb j) (hbase i) (hbase j)
      hupper ht (hdis hij)
    have hrel : ℓ * (100 * D) = σ := div_mul_cancel₀ _ hC.ne'
    have hDell : D * ℓ ≤ (r : ℝ) := by
      change D * ℓ ≤ σ / 10
      nlinarith only [hrel, hσ.1]
    exact hDell.trans hsep

end RicciFlow.Bamler.Structure
