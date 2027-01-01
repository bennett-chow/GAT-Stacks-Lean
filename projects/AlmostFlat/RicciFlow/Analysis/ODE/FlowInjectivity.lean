/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.ODE.ParametricUniqueness

/-!
# Uniqueness and injectivity throughout controlled open time intervals

Two actual solutions meeting at any controlled time agree on the whole open
connected interval. Consequently injective initial labels stay injective,
and the actual spacetime trajectory map is injective on its controlled domain.
The label space is arbitrary; no regularity or linear structure on it is needed.
-/

noncomputable section
open Set Filter Topology
open scoped ContDiff

namespace ParametricODE

private theorem exists_interval_in_open_ordConnected {I : Set ℝ}
    (hI : IsOpen I) (hc : OrdConnected I) {s t : ℝ} (hs : s ∈ I) (ht : t ∈ I) :
    ∃ a b, s ∈ Ioo a b ∧ t ∈ Ioo a b ∧ Ioo a b ⊆ I := by
  have hmin : min s t ∈ I := by
    rcases le_total s t with h | h
    · simpa only [min_eq_left h] using hs
    · simpa only [min_eq_right h] using ht
  have hmax : max s t ∈ I := by
    rcases le_total s t with h | h
    · simpa only [max_eq_right h] using ht
    · simpa only [max_eq_left h] using hs
  obtain ⟨a, b, hab, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp (hI.mem_nhds hmin)
  obtain ⟨c, d, hcd, hsub'⟩ := mem_nhds_iff_exists_Ioo_subset.mp (hI.mem_nhds hmax)
  obtain ⟨l, hal, hl⟩ := exists_between hab.1
  obtain ⟨u, hu, hud⟩ := exists_between hcd.2
  have hlI : l ∈ I := hsub ⟨hal, hl.trans hab.2⟩
  have huI : u ∈ I := hsub' ⟨hcd.1.trans hu, hud⟩
  refine ⟨l, u, ⟨hl.trans_le (min_le_left _ _), (le_max_left _ _).trans_lt hu⟩,
    ⟨hl.trans_le (min_le_right _ _), (le_max_right _ _).trans_lt hu⟩, ?_⟩
  exact fun _ hx => hc.out hlI huI ⟨hx.1.le, hx.2.le⟩

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Actual solutions meeting at one time agree on any common open connected
controlled time interval, which may be unbounded. Only the reference curve
is required to stay in the smooth field domain. -/
theorem solution_eqOn_of_isOpen {I J : Set ℝ} {V : Set X}
    (hI : IsOpen I) (hc : OrdConnected I) (hJ : IsOpen J) (hV : IsOpen V)
    {v : ℝ → X → X} (hv : ContDiffOn ℝ 1 (Function.uncurry v) (J ×ˢ V))
    {f g : ℝ → X} {s : ℝ} (hs : s ∈ I)
    (hf : ∀ t ∈ I, HasDerivAt f (v t (f t)) t)
    (hg : ∀ t ∈ I, HasDerivAt g (v t (g t)) t)
    (hdom : ∀ t ∈ I, (t, f t) ∈ J ×ˢ V) (he : f s = g s) : EqOn f g I := by
  intro t ht
  obtain ⟨a, b, hs', ht', hsub⟩ := exists_interval_in_open_ordConnected hI hc hs ht
  exact solution_eqOn hJ hV hv hs' (fun u hu => hf u (hsub hu))
    (fun u hu => hg u (hsub hu)) (fun u hu => hdom u (hsub hu)) he ht'

/-- Injectivity of actual solution labels at one time is preserved at every
controlled time. The label space has no topological or linear assumptions. -/
theorem injOn_solution_of_injOn_initial {W : Type*} {A : Set W}
    {I J : Set ℝ} {V : Set X}
    (hI : IsOpen I) (hc : OrdConnected I) (hJ : IsOpen J) (hV : IsOpen V)
    {v : ℝ → X → X} (hv : ContDiffOn ℝ 1 (Function.uncurry v) (J ×ˢ V))
    {γ : W → ℝ → X}
    (hγ : ∀ w ∈ A, ∀ t ∈ I, HasDerivAt (γ w) (v t (γ w t)) t)
    (hdom : ∀ w ∈ A, ∀ t ∈ I, (t, γ w t) ∈ J ×ˢ V)
    {s t : ℝ} (hs : s ∈ I) (ht : t ∈ I)
    (hinit : InjOn (fun w => γ w s) A) : InjOn (fun w => γ w t) A := by
  intro a ha b hb he
  apply hinit ha hb
  exact solution_eqOn_of_isOpen hI hc hJ hV hv ht (hγ a ha) (hγ b hb)
    (hdom a ha) he hs

/-- The actual spacetime trajectory map is injective on its entire controlled
source when its initial labels are injective. This is not a surjectivity claim. -/
theorem injOn_transportMap {W : Type*} {A : Set W} {I J : Set ℝ} {V : Set X}
    (hI : IsOpen I) (hc : OrdConnected I) (hJ : IsOpen J) (hV : IsOpen V)
    {v : ℝ → X → X} (hv : ContDiffOn ℝ 1 (Function.uncurry v) (J ×ˢ V))
    {γ : W → ℝ → X}
    (hγ : ∀ w ∈ A, ∀ t ∈ I, HasDerivAt (γ w) (v t (γ w t)) t)
    (hdom : ∀ w ∈ A, ∀ t ∈ I, (t, γ w t) ∈ J ×ˢ V)
    {s : ℝ} (hs : s ∈ I) (hinit : InjOn (fun w => γ w s) A) :
    InjOn (fun q : ℝ × W => (q.1, γ q.2 q.1)) (I ×ˢ A) := by
  rintro ⟨t, a⟩ ha ⟨u, b⟩ hb he
  have htime : t = u := congrArg Prod.fst he
  subst u
  exact congrArg (fun w => (t, w))
    (injOn_solution_of_injOn_initial hI hc hJ hV hv hγ hdom hs ha.1 hinit
      ha.2 hb.2 (congrArg Prod.snd he))

end ParametricODE
