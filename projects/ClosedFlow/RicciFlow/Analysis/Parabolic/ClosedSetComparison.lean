/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Parabolic.ViscosityComparison

/-!
# Heat minimum principle on arbitrary closed spatial sets
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Set Filter Bundle Manifold MeasureTheory DifferentialGeometry
open scoped Topology ContDiff
open DifferentialGeometry.Geometry.Operator
namespace DifferentialGeometry.Analysis.Parabolic
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M]
/-- Heat supersolutions on a closed spatial set are controlled by initial and
topological-boundary data; no smoothness of that boundary is assumed. -/
theorem compact_heat_minimum_on_closed
    (g : ℝ → SmoothRiemannianMetric I M) {u : ℝ → M → ℝ} {a b L : ℝ}
    {Ω : Set M} (hΩ : IsClosed Ω)
    (hu : ContinuousOn (fun p : ℝ × M => u p.1 p.2) (Icc a b ×ˢ Ω))
    (hut : ∀ t ∈ Ioo a b, ∀ x ∈ interior Ω,
      DifferentiableAt ℝ (fun r => u r x) t)
    (hus : ∀ t ∈ Ioo a b, ∀ x ∈ interior Ω,
      ContMDiffAt I 𝓘(ℝ, ℝ) 2 (u t) x)
    (hheat : ∀ t ∈ Ioo a b, ∀ x ∈ interior Ω, 0 ≤ heatOperator g u t x)
    (hinit : ∀ x ∈ Ω, L ≤ u a x)
    (hboundary : ∀ t ∈ Icc a b, ∀ x ∈ frontier Ω, L ≤ u t x) :
    ∀ t ∈ Icc a b, ∀ x ∈ Ω, L ≤ u t x := by
  have hstrict (T : ℝ) (hT : T ∈ Ioo a b) (x₀ : M) (hx₀ : x₀ ∈ Ω)
      (ε : ℝ) (hε : 0 < ε) : L - u T x₀ ≤ ε * (T-a) := by
    by_contra hn
    have hneg : u T x₀ + ε*(T-a) - L < 0 := by linarith
    let w : ℝ × M → ℝ := fun p => u p.1 p.2 + ε*(p.1-a) - L
    have hmono : Icc a T ×ˢ Ω ⊆ Icc a b ×ˢ Ω :=
      fun p hp => ⟨⟨hp.1.1,hp.1.2.trans hT.2.le⟩,hp.2⟩
    have hw : ContinuousOn w (Icc a T ×ˢ Ω) :=
      ((hu.mono hmono).add
        (continuous_const.mul (continuous_fst.sub continuous_const)).continuousOn).sub
          continuousOn_const
    obtain ⟨p,hp,hmin⟩ := (isCompact_Icc.prod hΩ.isCompact).exists_isMinOn
      (show (Icc a T ×ˢ Ω).Nonempty from ⟨(T,x₀),⟨⟨hT.1.le,le_rfl⟩,hx₀⟩⟩) hw
    have hpneg : w p < 0 := (hmin (show (T,x₀) ∈ Icc a T ×ˢ Ω from
      ⟨⟨hT.1.le,le_rfl⟩,hx₀⟩)).trans_lt hneg
    have hpa : a < p.1 := by
      by_contra hn
      have he : p.1 = a := le_antisymm (le_of_not_gt hn) hp.1.1
      have hh := hinit p.2 hp.2
      dsimp only [w] at hpneg
      rw [he] at hpneg
      linarith
    have hpt : p.1 ∈ Ioo a b := ⟨hpa,hp.1.2.trans_lt hT.2⟩
    have hpint : p.2 ∈ interior Ω := by
      by_contra hn
      have hfront : p.2 ∈ frontier Ω := by
        rw [frontier,hΩ.closure_eq]; exact ⟨hp.2,hn⟩
      have hh := hboundary p.1 ⟨hp.1.1,hpt.2.le⟩ p.2 hfront
      dsimp only [w] at hpneg
      nlinarith [mul_nonneg hε.le (sub_nonneg.mpr hp.1.1)]
    let v : ℝ → M → ℝ := fun r y => u r y + ε*(r-a) + (-L)
    have hvt : DifferentiableAt ℝ (fun r => v r p.2) p.1 :=
      ((hut p.1 hpt p.2 hpint).add
        (((differentiableAt_id).sub_const a).const_mul ε)).add_const (-L)
    have hvs : ContMDiffAt I 𝓘(ℝ, ℝ) 2 (v p.1) p.2 :=
      ((hus p.1 hpt p.2 hpint).add contMDiffAt_const).add contMDiffAt_const
    have hspace : ∀ᶠ q : ℝ × M in 𝓝[{q | q.1 ∈ Icc a p.1}] p, q.2 ∈ Ω :=
      Filter.Eventually.filter_mono nhdsWithin_le_nhds
        (show ∀ᶠ q : ℝ × M in 𝓝 p, q.2 ∈ Ω from
          continuous_snd.continuousAt.preimage_mem_nhds
            (mem_interior_iff_mem_nhds.mp hpint))
    have hlocal : IsLocalMinOn (fun q : ℝ × M => v q.1 q.2 - (0:ℝ))
        {q | q.1 ∈ Icc a p.1} (p.1,p.2) := by
      change ∀ᶠ q : ℝ × M in 𝓝[{q | q.1 ∈ Icc a p.1}] p,
        v p.1 p.2 - 0 ≤ v q.1 q.2 - 0
      filter_upwards [self_mem_nhdsWithin,hspace] with q htime hq
      have hh := hmin (show q ∈ Icc a T ×ˢ Ω from
        ⟨⟨htime.1,htime.2.trans hp.1.2⟩,hq⟩)
      change w p ≤ w q at hh
      simpa only [w,v,sub_eq_add_neg,neg_zero,add_zero] using hh
    have hbox := heatOperator_le_of_past_min g (ψ := fun _ _ => (0:ℝ)) hpa
      (BoundarylessManifold.isInteriorPoint (I := I) (x := p.2))
      hvt (differentiableAt_const 0) hvs contMDiffAt_const hlocal
    have hzero : heatOperator g (fun _ _ => (0:ℝ)) p.1 p.2 = 0 := by
      unfold heatOperator
      dsimp only
      rw [deriv_const,laplacian_const,sub_self]
    rw [hzero,show v = (fun r y => u r y + ε*(r-a) + (-L)) from rfl,
      heatOperator_add_time_affine g (hut p.1 hpt p.2 hpint) (hus p.1 hpt p.2 hpint)] at hbox
    linarith [hheat p.1 hpt p.2 hpint]
  have hinterior (t : ℝ) (ht : t ∈ Ico a b) (x : M) (hx : x ∈ Ω) : L ≤ u t x := by
    rcases ht.1.eq_or_lt with he|he
    · simpa only [←he] using hinit x hx
    · apply le_of_forall_pos_le_add
      intro δ hδ
      have h := hstrict t ⟨he,ht.2⟩ x hx (δ/(t-a)) (div_pos hδ (sub_pos.mpr he))
      rw [div_mul_cancel₀ δ (sub_ne_zero.mpr he.ne')] at h
      linarith
  intro t ht x hx
  by_cases hab : a < b
  · have hu' : ContinuousOn (fun s => u s x) (Icc a b) :=
      hu.comp (continuous_id.prodMk continuous_const).continuousOn (fun s hs => ⟨hs,hx⟩)
    apply le_on_closure (fun s hs => hinterior s hs x hx) continuousOn_const
      (by simpa only [closure_Ico hab.ne] using hu')
    simpa only [closure_Ico hab.ne] using ht
  · have he : t = a := by linarith [ht.1,ht.2]
    simpa only [he] using hinit x hx
end DifferentialGeometry.Analysis.Parabolic
