/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Transport.KernelNeighborhoodBridge
import RicciFlow.Bamler.Volume.TransportCovering

/-! # Rough covers of general actual kernel parabolic neighborhoods -/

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

/-- Every subset of a general actual parabolic neighborhood has a rough cover.
The original physical extents and maximum-radius past buffer remain explicit. -/
theorem exists_finset_kernelParabolicNeighborhood_subset_cover
    {J : RealTimeInterval} {S : SolutionOn (I := I) (M := M) J} {K : KernelFunction M}
    {a b : ℝ} (o : M × ℝ) (A Tm Tp lam : ℝ≥0) (Λ : ℝ)
    (hΛ : 0 < Λ) (hlam : (lam : ℝ) ∈ Ioc (0 : ℝ) Λ)
    (hS : IsSolutionOn S) (hK : IsEvolvingHeatKernel S.base.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.base.metric a b)
    (hflow : Ioo a b ⊆ J.regular) (hcarrier : Icc a b ⊆ J.carrier)
    (hpast : a ≤ o.2 - (Tm : ℝ) - Λ ^ 2)
    (Q : Set (M × ℝ)) (hQ : Q ⊆ kernelParabolicNeighborhood hK o A Tm Tp) :
    ∃ u : Finset (M × ℝ), (u : Set (M × ℝ)) ⊆ Q ∧
      (u.card : ℝ) ≤ transportCoveringConstant (Module.finrank ℝ E) A Tm Tp Λ /
        (lam : ℝ) ^ (Module.finrank ℝ E + 2) ∧
      Q ⊆ ⋃ z ∈ u, kernelParabolicBall hK z lam := by
  classical
  have hC : 0 < transportCoveringConstant (Module.finrank ℝ E) A Tm Tp Λ :=
    zero_lt_one.trans (one_lt_transportCoveringConstant _ _ _ _ hΛ
      (add_nonneg Tm.coe_nonneg Tp.coe_nonneg))
  by_cases hQempty : Q = ∅
  · subst Q
    refine ⟨∅, by simp, ?_, by simp⟩
    simpa only [Finset.card_empty, Nat.cast_zero] using
      (div_pos hC (pow_pos hlam.1 _)).le
  have hbounds (z : M × ℝ) (hz : z ∈ Q) : z.2 ∈ Icc a b := by
    have hh := kernelParabolicNeighborhood_time_bounds hK (hQ hz)
    exact ⟨hh.1.trans hh.2.2.1, hh.2.2.2.1⟩
  have hob : o.2 ≤ b := by
    obtain ⟨z, hz⟩ := Set.nonempty_iff_ne_empty.mpr hQempty
    exact (kernelParabolicNeighborhood_time_bounds hK (hQ hz)).2.1
  have hao : a ≤ o.2 := by
    linarith only [hpast, Tm.coe_nonneg, sq_nonneg Λ]
  let o' : SlabPoint M a b := (o.1, ⟨o.2, hao, hob⟩)
  let e := slabPointEmbedding M a b
  let Q' := e ⁻¹' Q
  have hQ' : Q' ⊆ transportNeighborhood S.base.metric K hK o'
      ((A : ℝ) * 1) ((Tm : ℝ) * 1 ^ 2) ((Tp : ℝ) * 1 ^ 2) := by
    intro z hz
    have hh := (Set.ext_iff.mp
      (preimage_kernelParabolicNeighborhood_slab hK o' A Tm Tp) z).mp (hQ hz)
    simpa only [one_pow, mul_one] using hh
  obtain ⟨u, huQ, _, hcard, hcover⟩ := exists_transportBall_cover S hS hK hg hflow hcarrier
    o' (by norm_num : (0 : ℝ) < 1) A.coe_nonneg Tm.coe_nonneg Tp.coe_nonneg hΛ
    (by simpa only [one_pow, mul_one, sub_add_eq_sub_sub] using hpast)
    hlam.1 hlam.2 (NeZero.pos (Module.finrank ℝ E)) Q' hQ'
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
    apply (Set.ext_iff.mp (preimage_kernelParabolicBall_slab hK w lam) z').mpr
    simp only [mul_one] at hwz
    exact hwz

end RicciFlow.Analysis.Heat.Evolving
