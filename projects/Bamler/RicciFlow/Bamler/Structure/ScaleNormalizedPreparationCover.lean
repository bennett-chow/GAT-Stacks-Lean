/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.ParabolicPreparationCover
import RicciFlow.Bamler.Structure.ScaleNormalizedPreparationSet
import RicciFlow.Analysis.Heat.Evolving.KernelScaling
import RicciFlow.Analysis.Heat.Evolving.ParabolicNeighborhoodScaling

/-! # Preparation covers at every positive radius

The explicitly scale-normalized variant of Bamler III's
`Lem_quant_strat_preparation`. Its unit-radius case agrees with the
literal source. Centers belong to the chosen subset, even when that
subset is infinite or empty.
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.PDE.RicciFlow.Entropy
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.Evolving.Pseudolocality
open RicciFlow.Analysis.Parabolic RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff ENNReal NNReal

namespace RicciFlow.Bamler.Structure

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [ConnectedSpace M]

/-- At every positive radius, any subset of the scale-normalized
preparation set in an actual P-star ball admits a smaller-ball cover
with at most C(n,Y)*sigma^-k centers in that subset. The constants are
the same as at unit radius. Only original flow and kernel data occur
in the hypotheses; the proof constructs the rescaled flow and kernel. -/
theorem exists_finset_scaleNormalized_preparation_subset_cover
    {J : RealTimeInterval} {S : SolutionOn (I := I) (M := M) J} {K : KernelFunction M}
    {a b δ Y ε σ : ℝ} (k : ℕ) (o : M × ℝ) (r : ℝ≥0) (hr : 0 < (r : ℝ))
    (hS : IsSolutionOn S) (hK : IsEvolvingHeatKernel S.base.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.base.metric a b)
    (hflow : Ioo a b ⊆ J.regular) (hcarrier : Icc a b ⊆ J.carrier)
    (hε : ε ∈ Ioo (0 : ℝ) 1) (hσ : σ ∈ Ioc (0 : ℝ) 1)
    (hsmall : δ ≤ parabolicPreparationSelfsimilarThreshold (Module.finrank ℝ E) Y ε σ)
    (Q : Set (M × ℝ))
    (hQ : Q ⊆ scaleNormalizedSplittingPreparationSet S K δ ε r k ∩
      kernelParabolicBall hK o r)
    (hanchor : ∀ z ∈ Q,
      -Y ≤ pointedNashEntropy S.base.metric K (z.2 - (r : ℝ) ^ 2) z.2 z.1)
    (ha : ∀ z ∈ Q, a ≤ splittingStart z.2 δ r) :
    let R : ℝ≥0 := ⟨σ, hσ.1.le⟩ * r
    ∃ u : Finset (M × ℝ), (u : Set (M × ℝ)) ⊆ Q ∧
      (u.card : ℝ) ≤ parabolicPreparationCardinalityThreshold (Module.finrank ℝ E) Y *
        (σ⁻¹) ^ k ∧ Q ⊆ ⋃ x ∈ u, kernelParabolicBall hK x R := by
  classical
  dsimp only
  let R₀ : ℝ≥0 := ⟨σ, hσ.1.le⟩
  by_cases hQempty : Q = ∅
  · subst Q
    refine ⟨∅, by simp, ?_, by simp⟩
    simpa only [Finset.card_empty, Nat.cast_zero] using
      (mul_pos (parabolicPreparationCardinalityThreshold_pos (Module.finrank ℝ E) Y)
        (pow_pos (inv_pos.mpr hσ.1) k)).le
  have hxb (z : M × ℝ) (hz : z ∈ Q) : z.2 ≤ b :=
    (kernelParabolicNeighborhood_time_bounds hK (hQ hz).2).2.2.2.1
  have hab : a < b := by
    obtain ⟨z, hz⟩ := Set.nonempty_iff_ne_empty.mpr hQempty
    have hδ := (hQ hz).1.1.epsilon_pos
    have hs : splittingStart z.2 δ r < z.2 :=
      sub_lt_self _ (mul_pos (inv_pos.mpr hδ) (sq_pos_of_pos hr))
    exact ((ha z hz).trans_lt hs).trans_le (hxb z hz)
  let c : ℝ≥0 := r⁻¹ ^ 2
  have hc : 0 < (c : ℝ) := pow_pos (inv_pos.mpr hr) 2
  let t₀ := J.initial
  have ht₀ : t₀ ∈ J.carrier := J.initial_mem
  let e : M × ℝ ≃ M × ℝ := parabolicSpacetimeEquiv (c : ℝ) hc t₀
  let S' := parabolicSolution S t₀ (c : ℝ) hc ht₀
  let K' := rescaledKernel (Module.finrank ℝ E) K c t₀
  have hscale : Real.sqrt (c : ℝ) * (r : ℝ) = 1 := by
    change Real.sqrt ((r : ℝ)⁻¹ ^ 2) * (r : ℝ) = 1
    rw [Real.sqrt_sq (inv_nonneg.mpr r.coe_nonneg), inv_mul_cancel₀ hr.ne']
  have hscaleNN : NNReal.sqrt c * r = 1 := by
    apply NNReal.coe_injective
    simpa only [NNReal.coe_mul, Real.coe_sqrt, NNReal.coe_one] using hscale
  have hcR : (c : ℝ) * (r : ℝ) ^ 2 = 1 := by
    change (r : ℝ)⁻¹ ^ 2 * (r : ℝ) ^ 2 = 1
    field_simp [hr.ne']
  have hK' : IsEvolvingHeatKernel S'.base.metric
      (c * (a - t₀)) (c * (b - t₀)) K' := hK.rescaled hab hg hc t₀
  have hg' : MetricFamilyLocallySmoothOn S'.base.metric
      (c * (a - t₀)) (c * (b - t₀)) := hg.rescaled hc t₀
  have hS' : IsSolutionOn S' := parabolicSolution_isSolutionOn S hS t₀ c hc ht₀
  have hflow' : Ioo (c * (a - t₀)) (c * (b - t₀)) ⊆
      (parabolicInterval J t₀ c ht₀).regular := by
    intro t ht
    change t₀ + t / c ∈ J.regular
    apply hflow
    have hl := div_lt_div_of_pos_right ht.1 hc
    have hu := div_lt_div_of_pos_right ht.2 hc
    rw [mul_div_cancel_left₀ _ hc.ne'] at hl hu
    constructor <;> linarith only [hl, hu]
  have hcarrier' : Icc (c * (a - t₀)) (c * (b - t₀)) ⊆
      (parabolicInterval J t₀ c ht₀).carrier := by
    intro t ht
    change t₀ + t / c ∈ J.carrier
    apply hcarrier
    have hl := div_le_div_of_nonneg_right ht.1 hc.le
    have hu := div_le_div_of_nonneg_right ht.2 hc.le
    rw [mul_div_cancel_left₀ _ hc.ne'] at hl hu
    constructor <;> linarith only [hl, hu]
  let Q' := e '' Q
  have hQ' : Q' ⊆ splittingPreparationSet S' K' δ ε 1 k ∩
      kernelParabolicBall hK' (e o) 1 := by
    rintro _ ⟨z, hz, rfl⟩
    constructor
    · have hh := mem_scaleNormalizedSplittingPreparationSet_rescaled
        (hQ hz).1 hK (ha z hz) (hxb z hz) hε hc t₀ ht₀
      rw [hscale, scaleNormalizedSplittingPreparationSet_one] at hh
      exact hh
    · have hh := (Set.ext_iff.mp
        (preimage_kernelParabolicBall_rescaled hK c hc t₀ hK' o r) z).mpr (hQ hz).2
      rw [hscaleNN] at hh
      exact hh
  have hanchor' : ∀ z ∈ Q',
      -Y ≤ pointedNashEntropy S'.base.metric K' (z.2 - 1) z.2 z.1 := by
    rintro _ ⟨z, hz, rfl⟩
    have hδ := (hQ hz).1.1.epsilon_pos
    have hi : 1 ≤ δ⁻¹ := (one_le_inv₀ hδ).mpr (hQ hz).1.1.epsilon_lt_one.le
    have hm := mul_le_mul_of_nonneg_right hi (sq_nonneg (r : ℝ))
    have has := ha z hz
    dsimp only [splittingStart] at has
    have har : a ≤ z.2 - (r : ℝ) ^ 2 := by linarith only [has, hm]
    have ht : c * (z.2 - t₀) - 1 = c * (z.2 - (r : ℝ) ^ 2 - t₀) := by
      rw [← hcR]
      ring
    change -Y ≤ pointedNashEntropy (rescaledMetricFamily S.base.metric c hc t₀) K'
      (c * (z.2 - t₀) - 1) (c * (z.2 - t₀)) z.1
    rw [ht, pointedNashEntropy_rescaled hK har
      (sub_lt_self _ (sq_pos_of_pos hr)) (hxb z hz) hc t₀]
    exact hanchor z hz
  have ha' : ∀ z ∈ Q', c * (a - t₀) ≤ splittingStart z.2 δ 1 := by
    rintro _ ⟨z, hz, rfl⟩
    have hh := splittingStart_rescaled hc t₀ z.2 δ r
    rw [hscale] at hh
    change c * (a - t₀) ≤ splittingStart (c * (z.2 - t₀)) δ 1
    rw [hh]
    exact mul_le_mul_of_nonneg_left (sub_le_sub_right (ha z hz) t₀) hc.le
  obtain ⟨u, huQ, hcard, hcover⟩ := exists_finset_parabolic_preparation_subset_cover
    k (e o) hS' hK' hg' hflow' hcarrier' hε hσ hsmall Q' hQ' hanchor' ha'
  refine ⟨u.map e.symm.toEmbedding, ?_, ?_, ?_⟩
  · intro z hz
    obtain ⟨w, hw, rfl⟩ := Finset.mem_map.mp hz
    obtain ⟨x, hx, he⟩ := huQ hw
    change e.symm w ∈ Q
    rw [← he, Equiv.symm_apply_apply]
    exact hx
  · simpa only [Finset.card_map] using hcard
  · intro z hz
    obtain ⟨w, hw, hwz⟩ := Set.mem_iUnion₂.mp (hcover ⟨z, hz, rfl⟩)
    apply Set.mem_iUnion₂.mpr
    refine ⟨e.symm w, Finset.mem_map.mpr ⟨w, hw, rfl⟩, ?_⟩
    change e z ∈ kernelParabolicBall hK' w R₀ at hwz
    change z ∈ kernelParabolicBall hK (e.symm w) (R₀ * r)
    have hR : NNReal.sqrt c * (R₀ * r) = R₀ := by
      rw [mul_left_comm, hscaleNN, mul_one]
    apply (Set.ext_iff.mp (preimage_kernelParabolicBall_rescaled
      hK c hc t₀ hK' (e.symm w) (R₀ * r)) z).mp
    rw [hR]
    change e z ∈ kernelParabolicBall hK' (e (e.symm w)) R₀
    rw [Equiv.apply_symm_apply]
    exact hwz

/-- The scale-normalized preparation set in a radius-r P-star ball is
covered by C(n,Y)*sigma^-k balls of radius sigma*r, centered in that
same set. This is the full-set specialization of the subset theorem. -/
theorem exists_finset_scaleNormalized_preparation_cover
    {J : RealTimeInterval} {S : SolutionOn (I := I) (M := M) J} {K : KernelFunction M}
    {a b δ Y ε σ : ℝ} (k : ℕ) (o : M × ℝ) (r : ℝ≥0) (hr : 0 < (r : ℝ))
    (hS : IsSolutionOn S) (hK : IsEvolvingHeatKernel S.base.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.base.metric a b)
    (hflow : Ioo a b ⊆ J.regular) (hcarrier : Icc a b ⊆ J.carrier)
    (hε : ε ∈ Ioo (0 : ℝ) 1) (hσ : σ ∈ Ioc (0 : ℝ) 1)
    (hsmall : δ ≤ parabolicPreparationSelfsimilarThreshold (Module.finrank ℝ E) Y ε σ)
    (hanchor : ∀ z ∈ kernelParabolicBall hK o r,
      -Y ≤ pointedNashEntropy S.base.metric K (z.2 - (r : ℝ) ^ 2) z.2 z.1)
    (ha : ∀ z ∈ scaleNormalizedSplittingPreparationSet S K δ ε r k ∩
      kernelParabolicBall hK o r, a ≤ splittingStart z.2 δ r) :
    let R : ℝ≥0 := ⟨σ, hσ.1.le⟩ * r
    ∃ u : Finset (M × ℝ),
      (u : Set (M × ℝ)) ⊆ scaleNormalizedSplittingPreparationSet S K δ ε r k ∩
        kernelParabolicBall hK o r ∧
      (u.card : ℝ) ≤ parabolicPreparationCardinalityThreshold (Module.finrank ℝ E) Y *
        (σ⁻¹) ^ k ∧
      scaleNormalizedSplittingPreparationSet S K δ ε r k ∩ kernelParabolicBall hK o r ⊆
        ⋃ x ∈ u, kernelParabolicBall hK x R := by
  exact exists_finset_scaleNormalized_preparation_subset_cover k o r hr hS hK hg
    hflow hcarrier hε hσ hsmall _ Subset.rfl (fun z hz => hanchor z hz.2) ha

end RicciFlow.Bamler.Structure
