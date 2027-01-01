/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.ParabolicPreparationPacking
import RicciFlow.Bamler.Structure.SplittingPreparationSet
import RicciFlow.Analysis.Heat.Evolving.ParabolicPacking

/-! # The unit-scale preparation cover with centers in the actual set

Bamler III, `Lem_quant_strat_preparation`, for 0<epsilon<1 and every k>=0
in the compact connected positive-dimensional setting. The original
selfsimilarity bands must lie in the certified physical kernel slab.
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

/-- Any subset of the actual unit preparation set inside a unit P-star
ball has a sigma-ball cover with at most C(n,Y)*sigma^-k centers, all in
the original subset. No maximal family or packing bound is supplied. -/
theorem exists_finset_parabolic_preparation_subset_cover
    {J : RealTimeInterval} {S : SolutionOn (I := I) (M := M) J} {K : KernelFunction M}
    {a b δ Y ε σ : ℝ} (k : ℕ) (o : M × ℝ)
    (hS : IsSolutionOn S) (hK : IsEvolvingHeatKernel S.base.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.base.metric a b)
    (hflow : Ioo a b ⊆ J.regular) (hcarrier : Icc a b ⊆ J.carrier)
    (hε : ε ∈ Ioo (0 : ℝ) 1) (hσ : σ ∈ Ioc (0 : ℝ) 1)
    (hsmall : δ ≤ parabolicPreparationSelfsimilarThreshold (Module.finrank ℝ E) Y ε σ)
    (Q : Set (M × ℝ))
    (hQ : Q ⊆ splittingPreparationSet S K δ ε 1 k ∩ kernelParabolicBall hK o 1)
    (hanchor : ∀ z ∈ Q,
      -Y ≤ pointedNashEntropy S.base.metric K (z.2 - 1) z.2 z.1)
    (ha : ∀ z ∈ Q, a ≤ splittingStart z.2 δ 1) :
    let R : ℝ≥0 := ⟨σ, hσ.1.le⟩
    ∃ u : Finset (M × ℝ), (u : Set (M × ℝ)) ⊆ Q ∧
      (u.card : ℝ) ≤ parabolicPreparationCardinalityThreshold (Module.finrank ℝ E) Y *
        (σ⁻¹) ^ k ∧ Q ⊆ ⋃ x ∈ u, kernelParabolicBall hK x R := by
  classical
  dsimp only
  let n := Module.finrank ℝ E
  let B := parabolicPreparationCardinalityThreshold n Y * (σ⁻¹) ^ k
  let N := Nat.floor B
  let R : ℝ≥0 := ⟨σ, hσ.1.le⟩
  let r : ℝ≥0 := ⟨σ / 10, div_nonneg hσ.1.le (by norm_num)⟩
  have hB : 0 ≤ B := (mul_pos (parabolicPreparationCardinalityThreshold_pos n Y)
    (pow_pos (inv_pos.mpr hσ.1) k)).le
  have hSR : ∀ t ∈ Ioo a b, ∀ (p : M) (v : TangentSpace I p),
      -2 * ricciTensor (S.base.metric t) p v v ≤
        deriv (fun s => (S.base.metric s).inner p v v) t := by
    intro t ht p v
    have hh := metricDerivAt S hS ⟨t, hflow ht⟩ p v v
    change HasDerivAt _ (-2 * metricRicciAt (S.base.metric t) p (vec2 v v)) t at hh
    simpa only [SolutionOn.family_metric,
      DifferentialGeometry.metricRicciAt_apply_eq_ricciTensor] using hh.deriv.ge
  have hr : 0 < r := div_pos hσ.1 (by norm_num)
  have hR : 3 * r ≤ R := by
    change 3 * (σ / 10) ≤ σ
    linarith only [hσ.1]
  have hxb (z : M × ℝ) (hz : z ∈ Q) : z.2 ≤ b :=
    (kernelParabolicNeighborhood_time_bounds hK (hQ hz).2).2.2.2.1
  have hb (z : M × ℝ) (hz : z ∈ Q) : a ≤ z.2 - (R ^ 2 : ℝ≥0) := by
    have hi : 1 < δ⁻¹ := (one_lt_inv₀ (hQ hz).1.1.epsilon_pos).mpr (hQ hz).1.1.epsilon_lt_one
    have hs : σ ^ 2 ≤ 1 := by simpa using pow_le_pow_left₀ hσ.1.le hσ.2 2
    have hh : a ≤ z.2 - δ⁻¹ := by
      simpa only [splittingStart, one_pow, mul_one] using ha z hz
    change a ≤ z.2 - σ ^ 2
    linarith only [hh, hi, hs]
  have hbound (u : Finset (M × ℝ)) (hu : (u : Set (M × ℝ)) ⊆ Q)
      (hdis : (u : Set (M × ℝ)).PairwiseDisjoint (fun z => kernelParabolicBall hK z r)) :
      u.card ≤ N := by
    have hh := card_le_of_disjoint_parabolicBall_preparation
      (fun z : {z // z ∈ u} => z.1.2) (fun z => z.1.1) k o
      (fun z => (hQ (hu z.2)).1.1) hS hK hg hflow hcarrier (fun z => ha z.1 (hu z.2))
      hε hσ hsmall (fun z => hanchor z.1 (hu z.2)) (fun z => (hQ (hu z.2)).2)
      (fun z => (hQ (hu z.2)).1.2.1) (fun z => (hQ (hu z.2)).1.2.2)
      (fun i j hij => hdis i.2 j.2 (fun he => hij (Subtype.ext he)))
    have hh' : (u.card : ℝ) ≤ B := by simpa only [Fintype.card_coe] using hh
    exact Nat.le_floor hh'
  obtain ⟨u, huQ, _, huN, hcover⟩ :=
    exists_finset_kernelParabolicBall_cover_of_packing_bound hK hg hSR Q N hr hR hxb hb hbound
  refine ⟨u, huQ, ?_, hcover⟩
  exact (Nat.cast_le.mpr huN).trans (Nat.floor_le hB)

/-- The actual unit preparation set inside a unit P-star ball has a
sigma-ball cover with at most C(n,Y)*sigma^-k centers, all in that same
set. The set may be infinite or empty; no maximal family, packing bound
or compactness of the set is supplied by the caller. -/
theorem exists_finset_parabolic_preparation_cover
    {J : RealTimeInterval} {S : SolutionOn (I := I) (M := M) J} {K : KernelFunction M}
    {a b δ Y ε σ : ℝ} (k : ℕ) (o : M × ℝ)
    (hS : IsSolutionOn S) (hK : IsEvolvingHeatKernel S.base.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.base.metric a b)
    (hflow : Ioo a b ⊆ J.regular) (hcarrier : Icc a b ⊆ J.carrier)
    (hε : ε ∈ Ioo (0 : ℝ) 1) (hσ : σ ∈ Ioc (0 : ℝ) 1)
    (hsmall : δ ≤ parabolicPreparationSelfsimilarThreshold (Module.finrank ℝ E) Y ε σ)
    (hanchor : ∀ z ∈ kernelParabolicBall hK o 1,
      -Y ≤ pointedNashEntropy S.base.metric K (z.2 - 1) z.2 z.1)
    (ha : ∀ z ∈ splittingPreparationSet S K δ ε 1 k ∩ kernelParabolicBall hK o 1,
      a ≤ splittingStart z.2 δ 1) :
    let R : ℝ≥0 := ⟨σ, hσ.1.le⟩
    ∃ u : Finset (M × ℝ),
      (u : Set (M × ℝ)) ⊆ splittingPreparationSet S K δ ε 1 k ∩ kernelParabolicBall hK o 1 ∧
      (u.card : ℝ) ≤ parabolicPreparationCardinalityThreshold (Module.finrank ℝ E) Y *
        (σ⁻¹) ^ k ∧
      splittingPreparationSet S K δ ε 1 k ∩ kernelParabolicBall hK o 1 ⊆
        ⋃ x ∈ u, kernelParabolicBall hK x R := by
  exact exists_finset_parabolic_preparation_subset_cover k o hS hK hg hflow hcarrier
    hε hσ hsmall _ Subset.rfl (fun z hz => hanchor z hz.2) ha

end RicciFlow.Bamler.Structure
