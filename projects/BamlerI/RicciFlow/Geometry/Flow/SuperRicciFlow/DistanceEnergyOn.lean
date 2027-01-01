/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.SuperRicciFlow.MetricGerm
import RicciFlow.Geometry.Flow.SuperRicciFlow.DistanceEnergy

/-!
# The squared-distance barrier on the original super-Ricci time interval

Bamler arXiv:2008.07093v3, Thm_HE_dist. The actual smooth upper support is
retained on an open spacetime neighborhood; its distance domination is relative
to the admitted closed slab. Past-time viscosity tests apply at interior and
terminal contacts with a genuine admitted past. Arbitrary future-only tests at
an initial face and evolution on a singleton carrier are not asserted.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Set Filter Bundle Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Parabolic
open RicciFlow.Geometry.Flow.SuperRicciFlow
open scoped Topology ContDiff

namespace DifferentialGeometry.Geometry.Riemannian
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [PreconnectedSpace M]
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

/-- ONE actual jointly smooth upper support for the original squared distance,
including both closed time faces. Only its domination is relative to the slab. -/
theorem exists_distance_sq_energy_upper_support_Icc
    (g : ℝ → SmoothRiemannianMetric I M) {a b t : ℝ} (hab : a < b)
    (hg : RicciFlow.Geometry.Metric.Family.LocallySmoothOn g (Icc a b))
    (hSR : ∀ s ∈ Ioo a b, ∀ x (v : TangentSpace I x),
      -2 * ricciTensor (g s) x v v ≤ deriv (fun q => (g q).inner x v v) s)
    (ht : t ∈ Icc a b) (x y : M) :
    ∃ (W : Set (ℝ × M × M)) (u : ℝ → M → M → ℝ),
      IsOpen W ∧ (t, x, y) ∈ W ∧
      ContMDiffOn (𝓘(ℝ, ℝ).prod (I.prod I)) 𝓘(ℝ, ℝ) ∞
        (fun q : ℝ × M × M => u q.1 q.2.1 q.2.2) W ∧
      (∀ q ∈ W, q.1 ∈ Icc a b →
        (riemannianEDistOf (g q.1) q.2.1 q.2.2).toReal ^ 2 ≤ u q.1 q.2.1 q.2.2) ∧
      u t x y = (riemannianEDistOf (g t) x y).toReal ^ 2 ∧
      -(4 + (Module.finrank ℝ E - 1 : ℕ) * Real.pi ^ 2 / 2) ≤
        twoPointHeatOperator g u t x y := by
  obtain ⟨ε, hε, G, hG, hEq, hGSR⟩ := exists_metric_germ_super_ricci_Icc hab hg hSR
  have hGt : t ∈ Ioo (a - ε) (b + ε) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  obtain ⟨W, u, hW, hp, _, hu, hupper, hcontact, hbound⟩ :=
    exists_distance_sq_energy_upper_support G isOpen_Ioo hG hGt (hGSR t ht) x y
  refine ⟨W, u, hW, hp, hu, ?_, ?_, ?_⟩
  · intro q hq htime
    simpa only [hEq q.1 htime] using hupper q hq
  · simpa only [hEq t ht] using hcontact
  · simpa only [twoPointHeatOperator, hEq t ht] using hbound

/-- The genuine squared-distance barrier from raw locally smooth super-Ricci
geometry on its original interval, with all closed-slab premises produced. -/
theorem exists_distance_sq_energy_upper_support_on
    (g : ℝ → SmoothRiemannianMetric I M) {J : Set ℝ} (hJ : OrdConnected J)
    (hg : RicciFlow.Geometry.Metric.Family.LocallySmoothOn g J)
    (hSR : ∀ s ∈ interior J, ∀ x (v : TangentSpace I x),
      -2 * ricciTensor (g s) x v v ≤ deriv (fun q => (g q).inner x v v) s)
    {a b t : ℝ} (ha : a ∈ J) (hb : b ∈ J) (hab : a < b)
    (ht : t ∈ Icc a b) (x y : M) :
    ∃ (W : Set (ℝ × M × M)) (u : ℝ → M → M → ℝ),
      IsOpen W ∧ (t, x, y) ∈ W ∧
      ContMDiffOn (𝓘(ℝ, ℝ).prod (I.prod I)) 𝓘(ℝ, ℝ) ∞
        (fun q : ℝ × M × M => u q.1 q.2.1 q.2.2) W ∧
      (∀ q ∈ W, q.1 ∈ Icc a b →
        (riemannianEDistOf (g q.1) q.2.1 q.2.2).toReal ^ 2 ≤ u q.1 q.2.1 q.2.2) ∧
      u t x y = (riemannianEDistOf (g t) x y).toReal ^ 2 ∧
      -(4 + (Module.finrank ℝ E - 1 : ℕ) * Real.pi ^ 2 / 2) ≤
        twoPointHeatOperator g u t x y := by
  have hsub := hJ.out ha hb
  exact exists_distance_sq_energy_upper_support_Icc g hab (hg.mono hsub)
    (fun s hs => hSR s (mem_interior.mpr
      ⟨Ioo a b, Ioo_subset_Icc_self.trans hsub, isOpen_Ioo, hs⟩)) ht x y

/-- A lower test relative to the ORIGINAL interval and its past obeys the
squared-distance inequality whenever an earlier original time is admitted. -/
theorem twoPointHeatOperator_distance_sq_lower_test_on
    (g : ℝ → SmoothRiemannianMetric I M) {J : Set ℝ} (hJ : OrdConnected J)
    (hg : RicciFlow.Geometry.Metric.Family.LocallySmoothOn g J)
    (hSR : ∀ s ∈ interior J, ∀ x (v : TangentSpace I x),
      -2 * ricciTensor (g s) x v v ≤ deriv (fun q => (g q).inner x v v) s)
    {a t : ℝ} (ha : a ∈ J) (ht : t ∈ J) (hat : a < t)
    (x y : M) (ψ : ℝ → M → M → ℝ)
    (hψ : ContMDiffAt (𝓘(ℝ, ℝ).prod (I.prod I)) 𝓘(ℝ, ℝ) 2
      (fun q : ℝ × M × M => ψ q.1 q.2.1 q.2.2) (t, x, y))
    (hcontact : ψ t x y = (riemannianEDistOf (g t) x y).toReal ^ 2)
    (hlower : ∀ᶠ q : ℝ × M × M in 𝓝[{q | q.1 ∈ J ∧ q.1 ≤ t}] (t, x, y),
      ψ q.1 q.2.1 q.2.2 ≤ (riemannianEDistOf (g q.1) q.2.1 q.2.2).toReal ^ 2) :
    -(4 + (Module.finrank ℝ E - 1 : ℕ) * Real.pi ^ 2 / 2) ≤
      twoPointHeatOperator g ψ t x y := by
  have hsub := hJ.out ha ht
  obtain ⟨ε, hε, G, hG, hEq, hGSR⟩ := exists_metric_germ_super_ricci_Icc hat
    (hg.mono hsub) (fun s hs => hSR s (mem_interior.mpr
      ⟨Ioo a t, Ioo_subset_Icc_self.trans hsub, isOpen_Ioo, hs⟩))
  have htt : t ∈ Icc a t := ⟨hat.le, le_rfl⟩
  have hGt : t ∈ Ioo (a - ε) (t + ε) := ⟨by linarith, by linarith⟩
  have hnear : ∀ᶠ q : ℝ × M × M in 𝓝 (t, x, y), a < q.1 :=
    continuous_fst.continuousAt.eventually (Ioi_mem_nhds hat)
  have hlG : ∀ᶠ q : ℝ × M × M in 𝓝[{q | q.1 ≤ t}] (t, x, y),
      ψ q.1 q.2.1 q.2.2 ≤ (riemannianEDistOf (G q.1) q.2.1 q.2.2).toReal ^ 2 := by
    rw [eventually_nhdsWithin_iff]
    filter_upwards [eventually_nhdsWithin_iff.mp hlower, hnear] with q hq hqa hqt
    have htime : q.1 ∈ Icc a t := ⟨hqa.le, hqt⟩
    rw [hEq q.1 htime]
    exact hq ⟨hsub htime, hqt⟩
  have hh := twoPointHeatOperator_distance_sq_lower_test G isOpen_Ioo hG hGt
    (hGSR t htt) x y ψ hψ (by simpa only [hEq t htt] using hcontact) hlG
  simpa only [twoPointHeatOperator, hEq t htt] using hh

/-- ONE actual open-neighborhood support dominating squared distance on the
whole ORIGINAL interval near contact, including genuine initial and terminal
faces of a nontrivial interval. Only its neighborhood is shrunk. -/
theorem exists_distance_sq_energy_upper_support_within
    (g : ℝ → SmoothRiemannianMetric I M) {J : Set ℝ} (hJ : OrdConnected J)
    (hJnt : J.Nontrivial)
    (hg : RicciFlow.Geometry.Metric.Family.LocallySmoothOn g J)
    (hSR : ∀ s ∈ interior J, ∀ x (v : TangentSpace I x),
      -2 * ricciTensor (g s) x v v ≤ deriv (fun q => (g q).inner x v v) s)
    {t : ℝ} (ht : t ∈ J) (x y : M) :
    ∃ (W : Set (ℝ × M × M)) (u : ℝ → M → M → ℝ),
      IsOpen W ∧ (t, x, y) ∈ W ∧
      ContMDiffOn (𝓘(ℝ, ℝ).prod (I.prod I)) 𝓘(ℝ, ℝ) ∞
        (fun q : ℝ × M × M => u q.1 q.2.1 q.2.2) W ∧
      (∀ q ∈ W, q.1 ∈ J →
        (riemannianEDistOf (g q.1) q.2.1 q.2.2).toReal ^ 2 ≤ u q.1 q.2.1 q.2.2) ∧
      u t x y = (riemannianEDistOf (g t) x y).toReal ^ 2 ∧
      -(4 + (Module.finrank ℝ E - 1 : ℕ) * Real.pi ^ 2 / 2) ≤
        twoPointHeatOperator g u t x y := by
  classical
  obtain ⟨a, ha, hat, haSide⟩ : ∃ a ∈ J, a ≤ t ∧ (a < t ∨ ∀ s ∈ J, t ≤ s) := by
    by_cases h : ∃ a ∈ J, a < t
    · obtain ⟨a, ha, hat⟩ := h
      exact ⟨a, ha, hat.le, Or.inl hat⟩
    · refine ⟨t, ht, le_rfl, Or.inr ?_⟩
      intro s hs
      exact le_of_not_gt (fun hst => h ⟨s, hs, hst⟩)
  obtain ⟨b, hb, htb, hbSide⟩ : ∃ b ∈ J, t ≤ b ∧ (t < b ∨ ∀ s ∈ J, s ≤ t) := by
    by_cases h : ∃ b ∈ J, t < b
    · obtain ⟨b, hb, htb⟩ := h
      exact ⟨b, hb, htb.le, Or.inl htb⟩
    · refine ⟨t, ht, le_rfl, Or.inr ?_⟩
      intro s hs
      exact le_of_not_gt (fun hts => h ⟨s, hs, hts⟩)
  have hab : a < b := by
    rcases haSide with hstrict | hmin
    · exact hstrict.trans_le htb
    · rcases hbSide with hstrict | hmax
      · exact hat.trans_lt hstrict
      · obtain ⟨r, hr, s, hs, hne⟩ := hJnt
        exact False.elim (hne ((le_antisymm (hmax r hr) (hmin r hr)).trans
          (le_antisymm (hmax s hs) (hmin s hs)).symm))
  obtain ⟨W, u, hW, hp, hu, hupper, hcontact, hbound⟩ :=
    exists_distance_sq_energy_upper_support_on g hJ hg hSR ha hb hab ⟨hat, htb⟩ x y
  let Va : Set ℝ := if a < t then Ioi a else univ
  let Vb : Set ℝ := if t < b then Iio b else univ
  have hVa : IsOpen Va := by
    dsimp only [Va]
    split_ifs <;> first | exact isOpen_Ioi | exact isOpen_univ
  have hVb : IsOpen Vb := by
    dsimp only [Vb]
    split_ifs <;> first | exact isOpen_Iio | exact isOpen_univ
  have htVa : t ∈ Va := by
    dsimp only [Va]
    split_ifs with h
    · exact h
    · exact mem_univ _
  have htVb : t ∈ Vb := by
    dsimp only [Vb]
    split_ifs with h
    · exact h
    · exact mem_univ _
  refine ⟨W ∩ ((Va ∩ Vb) ×ˢ univ), u, hW.inter ((hVa.inter hVb).prod isOpen_univ),
    ⟨hp, ⟨⟨htVa, htVb⟩, mem_univ _⟩⟩, hu.mono inter_subset_left, ?_, hcontact, hbound⟩
  intro q hq hqJ
  apply hupper q hq.1
  constructor
  · rcases haSide with hstrict | hmin
    · have hqa : a < q.1 := by simpa only [Va, ite_eq_left hstrict, mem_Ioi] using hq.2.1.1
      exact hqa.le
    · exact hat.trans (hmin q.1 hqJ)
  · rcases hbSide with hstrict | hmax
    · have hqb : q.1 < b := by simpa only [Vb, ite_eq_left hstrict, mem_Iio] using hq.2.1.2
      exact hqb.le
    · exact (hmax q.1 hqJ).trans htb

end DifferentialGeometry.Geometry.Riemannian
