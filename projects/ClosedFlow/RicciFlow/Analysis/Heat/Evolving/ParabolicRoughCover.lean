/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Transport.KernelNeighborhoodBridge
import RicciFlow.Bamler.Volume.TransportCovering

/-! # The paper-I rough cover for actual ambient P-star balls

This supplies the exceptional-scale step in Bamler III's preliminary
stratification argument. No selfsimilarity or entropy bound is needed.
-/

set_option autoImplicit false
noncomputable section
open Set DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Bamler.Transport RicciFlow.Bamler.Volume
open scoped Manifold ContDiff NNReal

namespace RicciFlow.Analysis.Heat.Evolving

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [PreconnectedSpace M]

/-- Every subset of a radius-r actual P-star ball has a sigma*r cover
with centers in that subset and at most C(n)*sigma^(-n-2) centers.
The extra past interval is explicit. The result includes empty and
infinite subsets and derives all packing and volume bounds from the
original Ricci flow and kernel. -/
theorem exists_finset_kernelParabolicBall_subset_cover
    {J : RealTimeInterval} {S : SolutionOn (I := I) (M := M) J} {K : KernelFunction M}
    {a b σ : ℝ} (o : M × ℝ) (r : ℝ≥0) (hr : 0 < (r : ℝ))
    (hS : IsSolutionOn S) (hK : IsEvolvingHeatKernel S.base.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.base.metric a b)
    (hflow : Ioo a b ⊆ J.regular) (hcarrier : Icc a b ⊆ J.carrier)
    (hσ : σ ∈ Ioc (0 : ℝ) 1) (ha : a ≤ o.2 - 2 * (r : ℝ) ^ 2)
    (Q : Set (M × ℝ)) (hQ : Q ⊆ kernelParabolicBall hK o r) :
    let R : ℝ≥0 := ⟨σ, hσ.1.le⟩ * r
    ∃ u : Finset (M × ℝ), (u : Set (M × ℝ)) ⊆ Q ∧
      (u.card : ℝ) ≤ transportCoveringConstant (Module.finrank ℝ E) 1 1 1 1 /
        σ ^ (Module.finrank ℝ E + 2) ∧ Q ⊆ ⋃ x ∈ u, kernelParabolicBall hK x R := by
  classical
  dsimp only
  let R₀ : ℝ≥0 := ⟨σ, hσ.1.le⟩
  have hC : 0 < transportCoveringConstant (Module.finrank ℝ E) 1 1 1 1 :=
    lt_trans zero_lt_one (one_lt_transportCoveringConstant _ _ _ _ (by norm_num) (by norm_num))
  by_cases hQempty : Q = ∅
  · subst Q
    refine ⟨∅, by simp, ?_, by simp⟩
    simpa only [Finset.card_empty, Nat.cast_zero] using
      (div_pos hC (pow_pos hσ.1 _)).le
  have hbounds (z : M × ℝ) (hz : z ∈ Q) : z.2 ∈ Icc a b := by
    have hh := kernelParabolicNeighborhood_time_bounds hK (hQ hz)
    exact ⟨hh.1.trans hh.2.2.1, hh.2.2.2.1⟩
  have hob : o.2 ≤ b := by
    obtain ⟨z, hz⟩ := Set.nonempty_iff_ne_empty.mpr hQempty
    exact (kernelParabolicNeighborhood_time_bounds hK (hQ hz)).2.1
  have hao : a ≤ o.2 := ha.trans (sub_le_self _ (mul_nonneg (by norm_num) (sq_nonneg _)))
  let o' : SlabPoint M a b := (o.1, ⟨o.2, hao, hob⟩)
  let e := slabPointEmbedding M a b
  let Q' := e ⁻¹' Q
  have hQ' : Q' ⊆ transportNeighborhood S.base.metric K hK o'
      (1 * (r : ℝ)) (1 * (r : ℝ) ^ 2) (1 * (r : ℝ) ^ 2) := by
    intro z hz
    have hh := (Set.ext_iff.mp (preimage_kernelParabolicBall_slab hK o' r) z).mp (hQ hz)
    simpa only [one_mul, transportBall] using hh
  obtain ⟨u, huQ, _, hcard, hcover⟩ := exists_transportBall_cover S hS hK hg hflow hcarrier
    o' hr (by norm_num) (by norm_num) (by norm_num) (by norm_num : (0 : ℝ) < 1)
    (by simpa only [one_pow, one_add_one_eq_two] using ha) hσ.1 hσ.2
    (NeZero.pos (Module.finrank ℝ E)) Q' hQ'
  refine ⟨u.map e, ?_, ?_, ?_⟩
  · intro z hz
    obtain ⟨w, hw, rfl⟩ := Finset.mem_map.mp hz
    exact huQ hw
  · simpa only [Finset.card_map] using hcard
  · intro z hz
    let z' : SlabPoint M a b := (z.1, ⟨z.2, hbounds z hz⟩)
    have hz' : z' ∈ Q' := hz
    obtain ⟨w, hw, hwz⟩ := Set.mem_iUnion₂.mp (hcover hz')
    refine Set.mem_iUnion₂.mpr ⟨e w, Finset.mem_map.mpr ⟨w, hw, rfl⟩, ?_⟩
    have hh := (Set.ext_iff.mp
      (preimage_kernelParabolicBall_slab hK w (R₀ * r)) z').mpr hwz
    exact hh

end RicciFlow.Analysis.Heat.Evolving
