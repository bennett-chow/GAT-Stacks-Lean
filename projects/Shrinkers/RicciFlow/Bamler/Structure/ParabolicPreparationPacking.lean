/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.ParabolicPreparationParameters
import RicciFlow.Bamler.Structure.ParabolicClusterPacking
import RicciFlow.Bamler.Structure.ParabolicPolesStatic
import RicciFlow.Combinatorics.RealIntervalClusters

/-! # Finite actual P-star packing for the preparation set

Bamler III, `Lem_quant_strat_preparation`, unit-scale packing step.
The final time cluster is separated from earlier static poles; the
latter are counted in short time bins. This avoids median rounding.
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

/-- The actual preparation set has the uniform finite packing bound
for every nonnegative splitting index k. All analytic conditions concern
the original selfsimilar poles; no cluster count, staticity conclusion,
transport comparison or dimension obstruction is assumed. -/
theorem card_le_of_disjoint_parabolicBall_preparation
    {ι : Type*} [Fintype ι] {J : RealTimeInterval}
    {S : SolutionOn (I := I) (M := M) J} {K : KernelFunction M}
    {a b δ Y ε σ : ℝ} (U : ι → ℝ) (p : ι → M) (k : ℕ) (o : M × ℝ)
    (h : ∀ i, IsAlmostSelfsimilar S K (U i) δ 1 (p i))
    (hS : IsSolutionOn S) (hK : IsEvolvingHeatKernel S.base.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.base.metric a b)
    (hflow : Ioo a b ⊆ J.regular) (hcarrier : Icc a b ⊆ J.carrier)
    (ha : ∀ i, a ≤ splittingStart (U i) δ 1)
    (hε : ε ∈ Ioo (0 : ℝ) 1) (hσ : σ ∈ Ioc (0 : ℝ) 1)
    (hsmall : δ ≤ parabolicPreparationSelfsimilarThreshold (Module.finrank ℝ E) Y ε σ)
    (hanchor : ∀ i, -Y ≤ pointedNashEntropy S.base.metric K (U i - 1) (U i) (p i))
    (hmem : ∀ i, (p i, U i) ∈ kernelParabolicBall hK o 1)
    (hnot : ∀ i, ¬ IsWeaklySplit S.base.metric K (U i) ε 1 (p i) ((k : ℤ) + 1))
    (hnotStatic : ∀ i, ¬ (IsAlmostStatic S K (U i) ε 1 (p i) ∧
      IsWeaklySplit S.base.metric K (U i) ε 1 (p i) ((k : ℤ) - 1))) :
    let r : ℝ≥0 := ⟨σ / 10, div_nonneg hσ.1.le (by norm_num)⟩
    Pairwise (fun i j => Disjoint (kernelParabolicBall hK (p i, U i) r)
      (kernelParabolicBall hK (p j, U j) r)) →
    (Fintype.card ι : ℝ) ≤ parabolicPreparationCardinalityThreshold (Module.finrank ℝ E) Y *
      (σ⁻¹) ^ k := by
  classical
  dsimp only
  intro hdis
  let n := Module.finrank ℝ E
  let θ := min ε (weakSplittingDimensionThreshold n)
  let β := parabolicClusterPoleGap n Y
  let d := β * σ ^ 2
  let A := parabolicClusterCardinalityThreshold n Y
  have hθ : 0 < θ := lt_min hε.1 (weakSplittingDimensionThreshold_spec n).1
  have hθε : θ ≤ ε := min_le_left _ _
  have hθdim : θ ≤ weakSplittingDimensionThreshold n := min_le_right _ _
  have hθone : θ < 1 := hθdim.trans_lt (weakSplittingDimensionThreshold_spec n).2
  have hβ : 0 < β := parabolicClusterPoleGap_pos n Y
  have hA : 0 < A := parabolicClusterCardinalityThreshold_pos n Y
  have hd : 0 < d := mul_pos hβ (sq_pos_of_pos hσ.1)
  have hdhalf : d ≤ 1 / 2 := by
    have hs : σ ^ 2 ≤ 1 := by simpa using pow_le_pow_left₀ hσ.1.le hσ.2 2
    have hh := mul_le_mul_of_nonneg_left hs hβ.le
    have hb : β ≤ 1 / 1000 := min_le_right _ _
    dsimp only [d]
    nlinarith only [hh, hb]
  have hδθ : δ ≤ θ := hsmall.trans (min_le_left _ _)
  have hδcluster : δ ≤ parabolicClusterSelfsimilarThreshold n Y θ σ :=
    (hsmall.trans (min_le_right _ _)).trans (min_le_left _ _)
  have hδstatic : δ ≤ twoPoleAlmostStaticThreshold n Y 2 d θ :=
    (hsmall.trans (min_le_right _ _)).trans (min_le_right _ _)
  have haθ (i : ι) : a ≤ splittingStart (U i) θ 1 :=
    (ha i).trans (sub_le_sub_left (mul_le_mul_of_nonneg_right
      (inv_anti₀ (h i).epsilon_pos hδθ) (sq_nonneg (1 : ℝ))) (U i))
  have hUb (i : ι) : U i ≤ b := (kernelParabolicNeighborhood_time_bounds hK (hmem i)).2.2.2.1
  have htimes (i : ι) : U i ∈ Icc (o.2 - 1) (o.2 + 1) := by
    have ht := kernelParabolicNeighborhood_time_bounds hK (hmem i)
    simpa only [mem_Icc, one_pow, NNReal.coe_one] using And.intro ht.2.2.1 ht.2.2.2.2
  have hcluster (v : Finset ι) (q : ℕ) (hq : q ≤ n)
      (hvdiam : ∀ i ∈ v, ∀ j ∈ v, |U i - U j| ≤ d)
      (hvnot : ∀ i ∈ v, ¬ IsWeaklySplit S.base.metric K (U i) θ 1 (p i) ((q : ℤ) + 1)) :
      (v.card : ℝ) ≤ A * (σ⁻¹) ^ q := by
    have hh := card_lt_of_disjoint_parabolicBall_cluster_not_split
      (fun i : {i // i ∈ v} => U i.1) (fun i => p i.1) q o
      (fun i => h i.1) hS hK hg hflow hcarrier (fun i => ha i.1) hθ hσ hq
      (fun i j => hvdiam i.1 i.2 j.1 j.2) hδcluster (fun i => hanchor i.1)
      (fun i => hmem i.1) (fun i => hvnot i.1 i.2)
      (fun i j hij => hdis (fun he => hij (Subtype.ext he)))
    simpa only [Fintype.card_coe] using hh.le
  have hnotTop (i : ι) :
      ¬ IsWeaklySplit S.base.metric K (U i) θ 1 (p i) (((min k n : ℕ) : ℤ) + 1) := by
    intro hw
    by_cases hkn : k ≤ n
    · have hq : min k n = k := Nat.min_eq_left hkn
      apply hnot i
      simpa only [hq] using hw.mono hθ hθε
    · have hq : min k n = n := Nat.min_eq_right (by omega)
      rw [hq] at hw
      have hb := hw.dimension_le_of_small_epsilon hK hg (haθ i) (hUb i) hθ
        (by norm_num) hθdim
      omega
  have hσinv : 1 ≤ σ⁻¹ := (one_le_inv₀ hσ.1).mpr hσ.2
  by_cases hzero : Fintype.card ι = 0
  · rw [hzero, Nat.cast_zero]
    exact (mul_pos (parabolicPreparationCardinalityThreshold_pos n Y)
      (pow_pos (inv_pos.mpr hσ.1) k)).le
  let : Nonempty ι := Fintype.card_pos_iff.mp (Nat.pos_of_ne_zero hzero)
  obtain ⟨imax, _, hmax'⟩ := Finset.exists_max_image Finset.univ U Finset.univ_nonempty
  have hmax (i : ι) : U i ≤ U imax := hmax' i (Finset.mem_univ _)
  let late := Finset.univ.filter (fun i => U imax - U i < d)
  let early := Finset.univ.filter (fun i => ¬ U imax - U i < d)
  have hlate : (late.card : ℝ) ≤ A * (σ⁻¹) ^ k := by
    have hh : (late.card : ℝ) ≤ A * (σ⁻¹) ^ (min k n) :=
      hcluster late (min k n) (Nat.min_le_right _ _) (by
        intro i hi j hj
        have hi' := (Finset.mem_filter.mp hi).2
        have hj' := (Finset.mem_filter.mp hj).2
        apply abs_le.mpr
        constructor <;> linarith only [hi', hj', hmax i, hmax j]) (fun i _ => hnotTop i)
    exact hh.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ hσinv (Nat.min_le_left _ _)) hA.le)
  have hstatic (i : ι) (hi : i ∈ early) : IsAlmostStatic S K (U i) θ 1 (p i) :=
    (h i).isAlmostStatic_unit_of_parabolic_poles o (h imax) hS hK hg hflow hcarrier (ha i)
      ⟨hd, hdhalf⟩ ⟨hθ, hθone⟩ (le_of_not_gt (Finset.mem_filter.mp hi).2)
      hδstatic (hanchor i) (hmem i) (hmem imax)
  have hearly : (early.card : ℝ) ≤ (3 / β) * A * (σ⁻¹) ^ k := by
    by_cases hk2 : 2 ≤ k
    · have hclusters (v : Finset ι) (hv : v ⊆ early)
          (hvdiam : ∀ i ∈ v, ∀ j ∈ v, |U i - U j| ≤ d) :
          (v.card : ℝ) ≤ A * (σ⁻¹) ^ (k - 2) := by
        have hh : (v.card : ℝ) ≤ A * (σ⁻¹) ^ (min (k - 2) n) := by
          apply hcluster v (min (k - 2) n) (Nat.min_le_right _ _) hvdiam
          intro i hi hw
          by_cases hkn : k - 2 ≤ n
          · have hidx : ((min (k - 2) n : ℕ) : ℤ) + 1 = (k : ℤ) - 1 := by
              rw [Nat.min_eq_left hkn]
              omega
            apply hnotStatic i
            refine ⟨(hstatic i (hv hi)).mono hθε hε.2, ?_⟩
            simpa only [hidx] using hw.mono hθ hθε
          · rw [Nat.min_eq_right (by omega : n ≤ k - 2)] at hw
            have hb := hw.dimension_le_of_small_epsilon hK hg (haθ i) (hUb i) hθ
              (by norm_num) hθdim
            omega
        exact hh.trans (mul_le_mul_of_nonneg_left
          (pow_le_pow_right₀ hσinv (Nat.min_le_left _ _)) hA.le)
      have hcount := Finset.card_le_of_interval_cluster_bound early U
        (by linarith : o.2 - 1 ≤ o.2 + 1) hd (fun i _ => htimes i) hclusters
      have hcount' : (early.card : ℝ) ≤ (2 / d + 1) * (A * (σ⁻¹) ^ (k - 2)) := by
        simpa only [show (o.2 + 1) - (o.2 - 1) = (2 : ℝ) by ring] using hcount
      have hratio : 2 / d + 1 ≤ 3 / d := by
        apply (le_div_iff₀ hd).mpr
        rw [add_mul, div_mul_cancel₀ _ hd.ne', one_mul]
        linarith only [hdhalf]
      have hpow : (σ⁻¹) ^ k = (σ⁻¹) ^ (k - 2) * (σ⁻¹) ^ 2 := by
        rw [← pow_add, Nat.sub_add_cancel hk2]
      calc
        (early.card : ℝ) ≤ (3 / d) * (A * (σ⁻¹) ^ (k - 2)) :=
          hcount'.trans (mul_le_mul_of_nonneg_right hratio
            (mul_nonneg hA.le (pow_nonneg (inv_nonneg.mpr hσ.1.le) _)))
        _ = (3 / β) * A * (σ⁻¹) ^ k := by
          rw [hpow]
          dsimp only [d]
          simp only [div_eq_mul_inv, mul_inv_rev, inv_pow]
          ring
    · have he : early = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro i hi
        exact hnotStatic i ⟨(hstatic i hi).mono hθε hε.2,
          isWeaklySplit_of_nonpos S.base.metric K (U i) ε 1 (p i) (by omega)⟩
      rw [he, Finset.card_empty, Nat.cast_zero]
      exact (mul_nonneg (mul_nonneg (div_nonneg (by norm_num) hβ.le) hA.le)
        (pow_nonneg (inv_nonneg.mpr hσ.1.le) k))
  have hdecomp : (Fintype.card ι : ℝ) = (late.card : ℝ) + (early.card : ℝ) := by
    have hh := congrArg (fun m : ℕ => (m : ℝ))
      (Finset.card_filter_add_card_filter_not (s := Finset.univ) (fun i => U imax - U i < d))
    simpa only [late, early, Nat.cast_add, Finset.card_univ] using hh.symm
  calc
    (Fintype.card ι : ℝ) = (late.card : ℝ) + (early.card : ℝ) := hdecomp
    _ ≤ A * (σ⁻¹) ^ k + (3 / β) * A * (σ⁻¹) ^ k := add_le_add hlate hearly
    _ = _ := by dsimp only [A, β, parabolicPreparationCardinalityThreshold]; ring

end RicciFlow.Bamler.Structure
