/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.Analysis.Parabolic.ViscosityComparison

/-! # Classical heat comparison with compact superlevel sets on a complete slab -/
noncomputable section
open Set Filter DifferentialGeometry DifferentialGeometry.Analysis.Parabolic
open scoped Manifold Topology ContDiff
namespace RicciFlow.VolumeDichotomy
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Spacetime continuity, derivative along each time line and twice smooth
spatial slices suffice for comparison. The space can be noncompact; a single
compact set must contain the possible positive differences throughout the slab. -/
theorem heat_le_of_compact_positive_difference
    (G : ℝ → SmoothRiemannianMetric I M) {a b : ℝ} (hab : a < b)
    (u v : ℝ → M → ℝ)
    (hu : ContinuousOn (Function.uncurry u) (Icc a b ×ˢ univ))
    (hv : ContinuousOn (Function.uncurry v) (Icc a b ×ˢ univ))
    (hut : ∀ t ∈ Ioo a b, ∀ x, DifferentiableAt ℝ (fun s => u s x) t)
    (hvt : ∀ t ∈ Ioo a b, ∀ x, DifferentiableAt ℝ (fun s => v s x) t)
    (hus : ∀ t ∈ Ioo a b, ∀ x, ContMDiffAt I 𝓘(ℝ) 2 (u t) x)
    (hvs : ∀ t ∈ Ioo a b, ∀ x, ContMDiffAt I 𝓘(ℝ) 2 (v t) x)
    (hP : ∀ t ∈ Ioo a b, ∀ x, heatOperator G u t x ≤ heatOperator G v t x)
    (hinit : ∀ x, u a x ≤ v a x)
    (hK : ∃ K : Set M, IsCompact K ∧ ∀ t ∈ Icc a b, ∀ x ∉ K, u t x ≤ v t x) :
    ∀ t ∈ Icc a b, ∀ x, u t x ≤ v t x := by
  obtain ⟨K, hcK, hfar⟩ := hK
  have hstrict (T : ℝ) (hT : T ∈ Ioo a b) (x : M) (ε : ℝ) (hε : 0 < ε) :
      u T x ≤ v T x + ε * (T - a) := by
    by_contra! hf
    let z := fun t y => v t y + ε * (t - a) + 0
    let F := fun p : ℝ × M => z p.1 p.2 - u p.1 p.2
    have hTx : F (T,x) < 0 := by dsimp [F,z]; linarith
    have hnonneg (t : ℝ) (ht : t ∈ Icc a T) (y : M) (hy : y ∉ K) : 0 ≤ F (t,y) := by
      have h := hfar t ⟨ht.1,ht.2.trans hT.2.le⟩ y hy
      dsimp [F,z]
      linarith [mul_nonneg hε.le (sub_nonneg.mpr ht.1)]
    have hx : x ∈ K := by
      by_contra hn
      exact hTx.not_ge (hnonneg T ⟨hT.1.le,le_rfl⟩ x hn)
    have hsub : Icc a T ×ˢ K ⊆ Icc a b ×ˢ univ :=
      prod_mono (Icc_subset_Icc_right hT.2.le) (subset_univ K)
    have hF : ContinuousOn F (Icc a T ×ˢ K) :=
      ((((hv.mono hsub).add
        (continuous_const.mul (continuous_fst.sub continuous_const)).continuousOn).add
          continuousOn_const).sub (hu.mono hsub))
    obtain ⟨p, hp, hm⟩ := (isCompact_Icc.prod hcK).exists_isMinOn
      (show (Icc a T ×ˢ K).Nonempty from ⟨(T,x),⟨hT.1.le,le_rfl⟩,hx⟩) hF
    have hneg := lt_of_le_of_lt (hm (show (T,x) ∈ Icc a T ×ˢ K from ⟨⟨hT.1.le,le_rfl⟩,hx⟩)) hTx
    have hpa : a < p.1 := by
      by_contra! hh
      have he := le_antisymm hh hp.1.1
      dsimp only [F,z] at hneg
      rw [he] at hneg
      linarith [hinit p.2]
    have hpt : p.1 ∈ Ioo a b := ⟨hpa,hp.1.2.trans_lt hT.2⟩
    have hlocal : IsLocalMinOn (fun q : ℝ × M => z q.1 q.2 - u q.1 q.2)
        {q | q.1 ∈ Icc a p.1} (p.1,p.2) := by
      filter_upwards [self_mem_nhdsWithin] with q hq
      have hqT : q.1 ∈ Icc a T := ⟨hq.1,hq.2.trans hp.1.2⟩
      by_cases hy : q.2 ∈ K
      · exact hm (show q ∈ Icc a T ×ˢ K from ⟨hqT,hy⟩)
      · exact hneg.le.trans (hnonneg q.1 hqT q.2 hy)
    have hc := heatOperator_le_of_past_min G (b := z) (ψ := u) hpa
      (BoundarylessManifold.isInteriorPoint (I := I) (x := p.2))
      (((hvt p.1 hpt p.2).add (((differentiableAt_id).sub_const a).const_mul ε)).add_const 0)
      (hut p.1 hpt p.2) (((hvs p.1 hpt p.2).add contMDiffAt_const).add contMDiffAt_const)
      (hus p.1 hpt p.2) hlocal
    rw [show z = (fun t y => v t y + ε * (t - a) + 0) by rfl,
      heatOperator_add_time_affine G (hvt p.1 hpt p.2) (hvs p.1 hpt p.2)] at hc
    linarith [hP p.1 hpt p.2]
  have hbefore (t : ℝ) (ht : t ∈ Ico a b) (x : M) : u t x ≤ v t x := by
    rcases ht.1.eq_or_lt with he | he
    · simpa only [← he] using hinit x
    apply le_of_forall_pos_le_add
    intro δ hδ
    have h := hstrict t ⟨he,ht.2⟩ x (δ / (t - a)) (div_pos hδ (sub_pos.mpr he))
    rwa [div_mul_cancel₀ δ (sub_ne_zero.mpr he.ne')] at h
  intro t ht x
  have hsub (s : ℝ) (hs : s ∈ Icc a b) : (s,x) ∈ Icc a b ×ˢ (univ : Set M) := ⟨hs,mem_univ _⟩
  have hh := le_on_closure (fun s hs => hbefore s hs x)
    (by simpa only [closure_Ico hab.ne, Function.comp_def, id_eq, Function.uncurry_apply_pair] using
          hu.comp (continuous_id.prodMk continuous_const).continuousOn hsub)
    (by simpa only [closure_Ico hab.ne, Function.comp_def, id_eq, Function.uncurry_apply_pair] using
          hv.comp (continuous_id.prodMk continuous_const).continuousOn hsub)
  exact hh (by simpa only [closure_Ico hab.ne] using ht)

end RicciFlow.VolumeDichotomy
