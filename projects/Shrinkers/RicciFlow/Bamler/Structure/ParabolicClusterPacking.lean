/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.ParabolicClusterSplitting
import Mathlib.Data.Finset.Max

/-! # Packing bound for a close-time nonsplitting pole cluster -/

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

/-- A close-time family of selfsimilar nonsplitting poles in one unit
P-star ball, with pairwise disjoint sigma/10 balls, has the uniform
power-law cardinality bound. The empty family is included; the earliest
pole is selected from the given finite family, not supplied as extra data. -/
theorem card_lt_of_disjoint_parabolicBall_cluster_not_split
    {ι : Type*} [Fintype ι] {J : RealTimeInterval}
    {S : SolutionOn (I := I) (M := M) J} {K : KernelFunction M}
    {a b δ Y ε σ : ℝ} (U : ι → ℝ) (p : ι → M) (k : ℕ) (o : M × ℝ)
    (h : ∀ i, IsAlmostSelfsimilar S K (U i) δ 1 (p i))
    (hS : IsSolutionOn S) (hK : IsEvolvingHeatKernel S.base.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.base.metric a b)
    (hflow : Ioo a b ⊆ J.regular) (hcarrier : Icc a b ⊆ J.carrier)
    (ha : ∀ i, a ≤ splittingStart (U i) δ 1)
    (hε : 0 < ε) (hσ : σ ∈ Ioc (0 : ℝ) 1) (hk : k ≤ Module.finrank ℝ E)
    (hdiam : ∀ i j, |U i - U j| ≤ parabolicClusterPoleGap (Module.finrank ℝ E) Y * σ ^ 2)
    (hsmall : δ ≤ parabolicClusterSelfsimilarThreshold (Module.finrank ℝ E) Y ε σ)
    (hanchor : ∀ i, -Y ≤ pointedNashEntropy S.base.metric K (U i - 1) (U i) (p i))
    (hmem : ∀ i, (p i, U i) ∈ kernelParabolicBall hK o 1)
    (hnot : ∀ i, ¬ IsWeaklySplit S.base.metric K (U i) ε 1 (p i) ((k : ℤ) + 1)) :
    let r : ℝ≥0 := ⟨σ / 10, div_nonneg hσ.1.le (by norm_num)⟩
    Pairwise (fun i j => Disjoint (kernelParabolicBall hK (p i, U i) r)
      (kernelParabolicBall hK (p j, U j) r)) →
    (Fintype.card ι : ℝ) < parabolicClusterCardinalityThreshold (Module.finrank ℝ E) Y *
      (σ⁻¹) ^ k := by
  classical
  dsimp only
  intro hdis
  by_contra hbad
  have hcard := le_of_not_gt hbad
  have hpositive : 0 < parabolicClusterCardinalityThreshold (Module.finrank ℝ E) Y *
      (σ⁻¹) ^ k := mul_pos (parabolicClusterCardinalityThreshold_pos _ _)
        (pow_pos (inv_pos.mpr hσ.1) k)
  have hcardpos : 0 < Fintype.card ι := by exact_mod_cast hpositive.trans_le hcard
  let : Nonempty ι := Fintype.card_pos_iff.mp hcardpos
  obtain ⟨i₀, _, hmin⟩ := Finset.exists_min_image Finset.univ U Finset.univ_nonempty
  have horder (i : ι) : U i₀ ≤ U i := hmin i (Finset.mem_univ _)
  have hspread (i : ι) : U i - U i₀ ≤
      parabolicClusterPoleGap (Module.finrank ℝ E) Y * σ ^ 2 :=
    (le_abs_self _).trans (hdiam i i₀)
  obtain ⟨y, hy⟩ := exists_weakSplittingMap_of_disjoint_parabolicBall_cluster U p i₀ k o
    h hS hK hg hflow hcarrier (ha i₀) hε hσ hk horder hspread hcard hsmall hanchor hmem hdis
  apply hnot i₀
  have hidx : ((k : ℤ) + 1).toNat = k + 1 := by omega
  unfold IsWeaklySplit
  rw [hidx]
  exact ⟨y, hy⟩

end RicciFlow.Bamler.Structure
