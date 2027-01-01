/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import DifferentialGeometry.Analysis.Heat.MaximumPrinciple
import DifferentialGeometry.Topology.Manifold.LocalExtrema

/-!
# A parabolic weak maximum principle with drift and reaction terms

The maximum-principle step in Bamler's `Φ`-gradient estimate ([7, Theorem 4.1], used for
Property (6) in the proof of Bamler, *Compactness theory of the space of super Ricci flows*,
Inventiones 2023, Theorem 3.36) is applied to an inequality of the form
`∂_t u ≤ Δ_{g_t} u + ⟨b, ∇u⟩ - c u` with a drift and a nonlinear reaction term. The pinned
DifferentialGeometry library has `weak_maximum_principle_of_closed` only for `∂_t u ≤ Δ_g u`
and a fixed metric.

This file proves:
- `nonpos_of_deriv_nonpos_at_spatialMax`: a purely topological principle on a compact space.
  If `u` is continuous on `[0, T] × X`, differentiable in time at interior times, starts
  nonpositive, and `∂_t u ≤ 0` at every point where `u(t, ·)` attains a positive spatial
  maximum, then `u ≤ 0` on `[0, T] × X`. The proof perturbs by `-δ (t + 1)` and examines the
  space-time maximum on `[0, τ] × X`, `τ < T`; the endpoint `T` follows by continuity.
- `weak_maximum_principle_drift`: on a compact boundaryless manifold with a time-dependent
  metric `g_t`, the inequality `∂_t u ≤ Δ_{g_t} u + B(t, x, u, du)` with any `B` satisfying
  `B(t, x, r, 0) ≤ 0` for `r > 0` preserves `u ≤ 0`. This covers linear drifts
  `B = du(X_t)` and reaction terms that are nonpositive where `u > 0`.
-/

open Set Filter Function
open DifferentialGeometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Analysis.HeatEquation
open scoped Manifold ContDiff Topology

noncomputable section

namespace RicciFlow.Analysis.Parabolic

section Topological

variable {X : Type*} [TopologicalSpace X] [CompactSpace X]

/-- The `δ`-perturbed bound on a compact time window `[0, τ]`, `τ < T`. -/
private theorem le_mul_of_deriv_nonpos_at_spatialMax {T : ℝ} {u Du : ℝ → X → ℝ}
    (hu_cont : ContinuousOn (fun p : ℝ × X => u p.1 p.2) (Icc 0 T ×ˢ univ))
    (h_t_diff : ∀ t ∈ Ioo 0 T, ∀ x, HasDerivAt (fun s => u s x) (Du t x) t)
    (h_max : ∀ t ∈ Ioo 0 T, ∀ x, (∀ y, u t y ≤ u t x) → 0 < u t x → Du t x ≤ 0)
    (h_initial : ∀ x, u 0 x ≤ 0) {δ : ℝ} (hδ : 0 < δ) {τ : ℝ} (hτT : τ < T)
    {t : ℝ} (ht : t ∈ Icc 0 τ) (x : X) : u t x ≤ δ * (t + 1) := by
  set K : Set (ℝ × X) := Icc 0 τ ×ˢ univ with hK
  have hKc : IsCompact K := isCompact_Icc.prod isCompact_univ
  have hKsub : K ⊆ Icc 0 T ×ˢ univ := fun p hp => ⟨⟨hp.1.1, hp.1.2.trans hτT.le⟩, hp.2⟩
  set v : ℝ × X → ℝ := fun p => u p.1 p.2 - δ * (p.1 + 1) with hv
  have hvc : ContinuousOn v K :=
    (hu_cont.mono hKsub).sub
      (continuous_const.mul (continuous_fst.add continuous_const)).continuousOn
  obtain ⟨p₀, hp₀K, hp₀⟩ := hKc.exists_isMaxOn ⟨(t, x), ⟨ht, mem_univ x⟩⟩ hvc
  suffices hv₀ : v p₀ ≤ 0 by
    have : v (t, x) ≤ v p₀ := hp₀ (show (t, x) ∈ K from ⟨ht, mem_univ x⟩)
    simp only [hv] at this
    linarith
  by_contra hpos
  push Not at hpos
  obtain ⟨⟨h0, hτ⟩, -⟩ := hp₀K
  -- the maximum is not at the initial time
  have ht₀ : 0 < p₀.1 := by
    rcases h0.eq_or_lt with h | h
    · have := h_initial p₀.2
      simp only [hv, ← h] at hpos
      linarith
    · exact h
  have ht₀T : p₀.1 ∈ Ioo 0 T := ⟨ht₀, hτ.trans_lt hτT⟩
  -- a positive spatial maximum
  have hsp : ∀ y, u p₀.1 y ≤ u p₀.1 p₀.2 := fun y => by
    have : v (p₀.1, y) ≤ v p₀ := hp₀ (show (p₀.1, y) ∈ K from ⟨⟨h0, hτ⟩, mem_univ y⟩)
    simp only [hv] at this
    linarith
  have hupos : 0 < u p₀.1 p₀.2 := by
    have : 0 < δ * (p₀.1 + 1) := mul_pos hδ (by linarith)
    simp only [hv] at hpos
    linarith
  have hDu := h_max p₀.1 ht₀T p₀.2 hsp hupos
  -- the time derivative at a maximum over `[0, τ]` at a positive time is nonnegative
  set f : ℝ → ℝ := fun s => u s p₀.2 - δ * (s + 1) with hf
  have hfd : HasDerivAt f (Du p₀.1 p₀.2 - δ) p₀.1 := by
    have h1 : HasDerivAt (fun s : ℝ => δ * (s + 1)) δ p₀.1 := by
      simpa using ((hasDerivAt_id p₀.1).add_const 1).const_mul δ
    exact (h_t_diff p₀.1 ht₀T p₀.2).sub h1
  have hfmax : IsLocalMaxOn f (Icc 0 τ) p₀.1 := by
    refine IsMaxOn.isLocalMaxOn fun s hs => ?_
    have := hp₀ (show (s, p₀.2) ∈ K from ⟨hs, mem_univ _⟩)
    simpa [hv, hf] using this
  have hcone : -p₀.1 ∈ posTangentConeAt (Icc 0 τ) p₀.1 := by
    refine mem_posTangentConeAt_of_segment_subset ?_
    rw [add_neg_cancel, segment_symm, segment_eq_Icc h0]
    exact Icc_subset_Icc le_rfl hτ
  have := hfmax.hasFDerivWithinAt_nonpos hfd.hasFDerivAt.hasFDerivWithinAt hcone
  rw [ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul] at this
  nlinarith

/-- **Maximum principle at positive spatial maxima.** On a compact space, a function that is
continuous on `[0, T] × X`, differentiable in time at interior times and nonpositive initially
stays nonpositive, provided its time derivative is nonpositive wherever it attains a positive
spatial maximum. -/
theorem nonpos_of_deriv_nonpos_at_spatialMax {T : ℝ} {u Du : ℝ → X → ℝ}
    (hu_cont : ContinuousOn (fun p : ℝ × X => u p.1 p.2) (Icc 0 T ×ˢ univ))
    (h_t_diff : ∀ t ∈ Ioo 0 T, ∀ x, HasDerivAt (fun s => u s x) (Du t x) t)
    (h_max : ∀ t ∈ Ioo 0 T, ∀ x, (∀ y, u t y ≤ u t x) → 0 < u t x → Du t x ≤ 0)
    (h_initial : ∀ x, u 0 x ≤ 0) : ∀ t ∈ Icc 0 T, ∀ x, u t x ≤ 0 := by
  -- strictly before `T`
  have hlt : ∀ t ∈ Ico 0 T, ∀ x, u t x ≤ 0 := by
    intro t ht x
    refine le_of_forall_pos_le_add fun ε hε => ?_
    have hδ : 0 < ε / (t + 1) := div_pos hε (by linarith [ht.1])
    have := le_mul_of_deriv_nonpos_at_spatialMax hu_cont h_t_diff h_max h_initial hδ ht.2
      ⟨ht.1, le_rfl⟩ x
    rw [div_mul_cancel₀ _ (by linarith [ht.1] : t + 1 ≠ 0)] at this
    linarith
  intro t ht x
  rcases ht.2.lt_or_eq with htT | rfl
  · exact hlt t ⟨ht.1, htT⟩ x
  -- the endpoint, by continuity from the left
  rcases ht.1.eq_or_lt with h0 | h0
  · rw [← h0]
    exact h_initial x
  have hc : ContinuousWithinAt (fun s => u s x) (Icc 0 t) t :=
    (hu_cont.comp (continuousOn_id.prodMk continuousOn_const)
      (fun s hs => ⟨hs, mem_univ x⟩)) t ⟨h0.le, le_rfl⟩
  have hc' : Tendsto (fun s => u s x) (𝓝[<] t) (𝓝 (u t x)) := by
    have hmono : 𝓝[Ioo 0 t] t ≤ 𝓝[Icc 0 t] t := nhdsWithin_mono _ Ioo_subset_Icc_self
    have := hc.tendsto.mono_left hmono
    rwa [nhdsWithin_Ioo_eq_nhdsLT h0] at this
  refine le_of_tendsto hc' ?_
  filter_upwards [Ioo_mem_nhdsLT h0] with s hs
  exact hlt s ⟨hs.1.le, hs.2⟩ x

end Topological

section Manifold

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [CompactSpace M]

/-- **Weak maximum principle with drift and reaction.** On a compact boundaryless manifold with
metrics `g_t`, suppose `u` is continuous on `[0, T] × M`, smooth in space and differentiable in
time at interior times, and satisfies `∂_t u ≤ Δ_{g_t} u + B(t, x, u, du)` there, where
`B(t, x, r, 0) ≤ 0` whenever `r > 0`. If `u(0, ·) ≤ 0`, then `u ≤ 0` on `[0, T] × M`. -/
theorem weak_maximum_principle_drift (g : ℝ → SmoothRiemannianMetric I M) {T : ℝ}
    {u Du : ℝ → M → ℝ}
    (hu_smooth : ∀ t ∈ Ioo 0 T, ContMDiff I 𝓘(ℝ, ℝ) ∞ (u t))
    (hu_cont : ContinuousOn (fun p : ℝ × M => u p.1 p.2) (Icc 0 T ×ˢ univ))
    (h_t_diff : ∀ t ∈ Ioo 0 T, ∀ x, HasDerivAt (fun s => u s x) (Du t x) t)
    (B : (t : ℝ) → (x : M) → ℝ → (TangentSpace I x →L[ℝ] ℝ) → ℝ)
    (hB : ∀ t ∈ Ioo 0 T, ∀ x r, 0 < r → B t x r 0 ≤ 0)
    (h_ineq : ∀ t (ht : t ∈ Ioo 0 T) x,
      Du t x ≤ ΔG (I := I) (g t) ⟨u t, hu_smooth t ht⟩ x + B t x (u t x) (mvfderiv I (u t) x))
    (h_initial : ∀ x, u 0 x ≤ 0) : ∀ t ∈ Icc 0 T, ∀ x, u t x ≤ 0 := by
  refine nonpos_of_deriv_nonpos_at_spatialMax hu_cont h_t_diff (fun t ht x hmax hpos => ?_)
    h_initial
  have hloc : IsLocalMax (u t) x :=
    IsMaxOn.isLocalMax (fun y _ => hmax y) univ_mem
  have hd : mvfderiv I (u t) x = 0 :=
    hloc.mvfderiv_eq_zero BoundarylessManifold.isInteriorPoint
  have hΔ := laplacian_nonpos_at_max (I := I) (g t) (hu_smooth t ht) hmax
  have := h_ineq t ht x
  rw [hd] at this
  linarith [hB t ht x _ hpos]

end Manifold

end RicciFlow.Analysis.Parabolic

end
