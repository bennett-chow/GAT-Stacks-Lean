/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.GeometricPatternAssembly
import RicciFlow.Bamler.Structure.SelfsimilarScaleCount
import RicciFlow.Bamler.Entropy.NashLowerTransport
import RicciFlow.Combinatorics.InitialExceptions

/-! # Geometric-scale stratum covers from pointwise entropy bounds

The entropy scale count and a finite initial exceptional block supply
all pattern data. No bad-scale count or local covering hypothesis is
supplied by the caller. Staticity is explicitly scale-normalized.
-/

set_option autoImplicit false
noncomputable section
open Set DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy RicciFlow.Bamler.Volume
open scoped Manifold ContDiff NNReal ENNReal

namespace RicciFlow.Bamler.Structure

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [ConnectedSpace M]

/-- Every geometric terminal scale has a normalized-stratum cover from
pointwise entropy bounds at the first refinement scale sigma*R. The polynomial-geometric cardinality
bound is explicit. All time-band conditions and the uniform exceptional
count are derived from the original two-radius-squared past buffer. The
stratum lower endpoint may be any r₁ strictly below sigma^m*R, so the
statement also supports terminal radii between successive powers. -/
theorem exists_finset_geometric_stratum_cover_of_entropy
    {J : RealTimeInterval} {S : SolutionOn (I := I) (M := M) J} {K : KernelFunction M}
    {a b δ Y ε σ r₁ : ℝ} (k : ℕ) (o : M × ℝ) (R : ℝ≥0) (hR : 0 < (R : ℝ))
    (hσ : σ ∈ Ioc (0 : ℝ) (1 / 2)) (hδ : δ ∈ Ioo (0 : ℝ) 1)
    (hS : IsSolutionOn S) (hK : IsEvolvingHeatKernel S.base.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.base.metric a b)
    (hflow : Ioo a b ⊆ J.regular) (hcarrier : Icc a b ⊆ J.carrier)
    (hε : ε ∈ Ioo (0 : ℝ) 1)
    (hsmall : δ ≤ parabolicPreparationSelfsimilarThreshold (Module.finrank ℝ E) Y ε σ)
    (m : ℕ) (hr₁ : r₁ < σ ^ m * R) (Q : Set (M × ℝ))
    (hQ : Q ⊆ scaleNormalizedWeakQuantitativeStratum S K ε k
      r₁ (ENNReal.ofReal (ε * R)) ∩ kernelParabolicBall hK o R)
    (hN : ∀ z ∈ Q, -Y ≤ pointedNashEntropy S.base.metric K (z.2 - (σ * (R : ℝ)) ^ 2) z.2 z.1)
    (hao : a ≤ o.2 - 2 * (R : ℝ) ^ 2) :
    let σ₀ : ℝ≥0 := ⟨σ, hσ.1.le⟩
    let L := geometricWindowLength σ (min δ (ε / 2))
    let q := L + selfsimilarBadScaleBound (Module.finrank ℝ E) Y δ σ
    let G := max 1 (parabolicPreparationCardinalityThreshold (Module.finrank ℝ E) Y *
      (σ⁻¹) ^ k)
    let H := max 1 (transportCoveringConstant (Module.finrank ℝ E) 1 1 1 1 /
      σ ^ (Module.finrank ℝ E + 2))
    ∃ u : Finset (M × ℝ), (u : Set (M × ℝ)) ⊆ Q ∧
      (u.card : ℝ) ≤ ((q + 1) * (m + 1) ^ q : ℕ) * H ^ (q + 1) * G ^ m ∧
      Q ⊆ ⋃ z ∈ u, kernelParabolicBall hK z (σ₀ ^ (m + 1) * R) := by
  classical
  dsimp only
  let L := geometricWindowLength σ (min δ (ε / 2))
  let q₀ := selfsimilarBadScaleBound (Module.finrank ℝ E) Y δ σ
  let ρ := fun j : ℕ => σ ^ (j + 1) * (R : ℝ)
  let bad := fun j (z : M × ℝ) =>
    j < L ∨ ¬ IsAlmostSelfsimilar S K z.2 δ (ρ j) z.1
  have hσ1 : σ < 1 := hσ.2.trans_lt (by norm_num)
  have hσ' : σ ∈ Ioo (0 : ℝ) 1 := ⟨hσ.1, hσ1⟩
  have hρpos (j : ℕ) : 0 < ρ j := mul_pos (pow_pos hσ.1 _) hR
  have hpone (j : ℕ) : σ ^ (j + 1) ≤ 1 := pow_le_one₀ hσ.1.le hσ1.le
  have hphalf (j : ℕ) : σ ^ (j + 1) ≤ 1 / 2 := by
    have hh := pow_le_pow_of_le_one hσ.1.le hσ1.le (Nat.succ_le_succ (Nat.zero_le j))
    have hs : σ ^ (j + 1) ≤ σ := by simpa only [pow_one] using hh
    exact hs.trans hσ.2
  have hρle (j : ℕ) : ρ j ≤ R := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right (hpone j) R.coe_nonneg
  have hρsq (j : ℕ) : (ρ j) ^ 2 ≤ (R : ℝ) ^ 2 :=
    pow_le_pow_left₀ (hρpos j).le (hρle j) 2
  have hzb (z : M × ℝ) (hz : z ∈ Q) : z.2 ≤ b :=
    (kernelParabolicNeighborhood_time_bounds hK (hQ hz).2).2.2.2.1
  have hbase (z : M × ℝ) (hz : z ∈ Q) : a ≤ z.2 - (R : ℝ) ^ 2 := by
    have ht := (kernelParabolicNeighborhood_time_bounds hK (hQ hz).2).2.2.1
    change o.2 - (R : ℝ) ^ 2 ≤ z.2 at ht
    linarith only [hao, ht]
  have hlocalflow (z : M × ℝ) (hz : z ∈ Q) : Ioo a z.2 ⊆ J.regular :=
    (Ioo_subset_Ioo le_rfl (hzb z hz)).trans hflow
  have hlocalcarrier (z : M × ℝ) (hz : z ∈ Q) : Icc a z.2 ⊆ J.carrier :=
    (Icc_subset_Icc le_rfl (hzb z hz)).trans hcarrier
  have hρinit (j : ℕ) : ρ j ≤ σ * R := by
    have hp : σ ^ (j + 1) ≤ σ := by
      simpa only [pow_one] using
        pow_le_pow_of_le_one hσ.1.le hσ1.le (Nat.succ_le_succ (Nat.zero_le j))
    exact mul_le_mul_of_nonneg_right hp R.coe_nonneg
  have hanchor (j : ℕ) (z : M × ℝ) (hz : z ∈ Q) :
      -Y ≤ pointedNashEntropy S.base.metric K (z.2 - (ρ j) ^ 2) z.2 z.1 :=
    pointedNashEntropy_ge_of_reference_le S hS hK hg (hzb z hz)
      (hlocalflow z hz) (hlocalcarrier z hz) (NeZero.pos (Module.finrank ℝ E))
      ((hbase z hz).trans (sub_le_sub_left (by simpa only [ρ, zero_add, pow_one] using hρsq 0) z.2))
      (sub_le_sub_left (pow_le_pow_left₀ (hρpos j).le (hρinit j) 2) z.2)
      (sub_lt_self _ (sq_pos_of_pos (hρpos j))) z.1 (hN z hz)
  have hcount (z : M × ℝ) (hz : z ∈ Q) :
      ((Finset.range m).filter (fun j => bad j z)).card ≤ L + q₀ := by
    have hh := card_not_selfsimilar_geometric_scales_le S hS hK hg (hzb z hz)
      (hlocalflow z hz) (hlocalcarrier z hz)
      ((hbase z hz).trans (sub_le_sub_left (hρsq 0) z.2)) hδ (hρpos 0) hσ' z.1
      (hanchor 0 z hz) m
    have hb : ((Finset.range m).filter
        (fun j => ¬ IsAlmostSelfsimilar S K z.2 δ (ρ j) z.1)).card ≤ q₀ := by
      simpa only [ρ, zero_add, pow_one, pow_succ, pow_zero, one_mul, mul_assoc] using hh
    exact Finset.card_filter_initial_or_le _ m L q₀ hb
  have hlate (j : ℕ) (hj : L ≤ j) : σ ^ (j + 1) ≤ min δ (ε / 2) :=
    (pow_le_pow_of_le_one hσ.1.le hσ1.le (hj.trans (Nat.le_succ j))).trans
      (pow_geometricWindowLength_le hσ' (lt_min hδ.1 (half_pos hε.1)))
  have hgoodband (j : ℕ) (hj : L ≤ j) : δ⁻¹ * (ρ j) ^ 2 ≤ (R : ℝ) ^ 2 := by
    have hpδ := (hlate j hj).trans (min_le_left _ _)
    have hp0 := (pow_pos hσ.1 (j + 1)).le
    have hp2 : (σ ^ (j + 1)) ^ 2 ≤ δ := by nlinarith only [hpδ, hp0, hpone j]
    apply (inv_mul_le_iff₀' hδ.1).mpr
    calc
      (ρ j) ^ 2 = (σ ^ (j + 1)) ^ 2 * (R : ℝ) ^ 2 := mul_pow _ _ _
      _ ≤ δ * (R : ℝ) ^ 2 := mul_le_mul_of_nonneg_right hp2 (sq_nonneg _)
      _ = _ := mul_comm _ _
  apply exists_finset_stratum_cover_of_bad_scale_count k o R hR ⟨hσ.1, hσ1.le⟩
    hS hK hg hflow hcarrier hε hsmall m (L + q₀) bad Q hQ
    (by intro z hz; simpa only [bad, ρ] using hcount z hz)
  · intro j hj z hz hb
    have hjL : L ≤ j := Nat.le_of_not_gt (fun hh => hb (Or.inl hh))
    refine ⟨hr₁.trans_le (mul_le_mul_of_nonneg_right
      (pow_le_pow_of_le_one hσ.1.le hσ1.le (Nat.succ_le_of_lt hj)) R.coe_nonneg), ?_⟩
    apply (ENNReal.ofReal_lt_ofReal_iff (mul_pos hε.1 hR)).mpr
    apply mul_lt_mul_of_pos_right _ hR
    exact ((hlate j hjL).trans (min_le_right _ _)).trans_lt (half_lt_self hε.1)
  · intro j _ z _ hb
    exact not_not.mp (fun hh => hb (Or.inr hh))
  · intro j _ z hz
    exact hanchor j z hz
  · intro j _ z hz hb
    exact (hbase z hz).trans (sub_le_sub_left
      (hgoodband j (Nat.le_of_not_gt (fun hh => hb (Or.inl hh)))) z.2)
  · intro j _ z hz
    have hrhalf : ρ j ≤ (R : ℝ) / 2 := by
      have hh := mul_le_mul_of_nonneg_right (hphalf j) R.coe_nonneg
      change σ ^ (j + 1) * (R : ℝ) ≤ _
      linarith only [hh]
    have hs : 2 * (ρ j) ^ 2 ≤ (R : ℝ) ^ 2 := by
      nlinarith only [hrhalf, (hρpos j).le, R.coe_nonneg, sq_nonneg (ρ j)]
    exact (hbase z hz).trans (sub_le_sub_left hs z.2)
  · exact hao

end RicciFlow.Bamler.Structure
