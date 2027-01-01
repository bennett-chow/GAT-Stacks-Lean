/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the common centers in the Chow–Lu restart proof.
-/
import Mathlib.Data.Fintype.EquivFin
import Mathlib.MeasureTheory.Integral.Indicator
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.MetricSpace.Pseudo.Constructions
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Tactic.Linarith

/-! # Finite regular centers for the graph of each late marking

Choose centers in the marked target first. Use the upper distance estimate
on fixed pairs of labels and a single dominating measure to control the
labels missed by these centers in the moving metric.
-/

open Filter MeasureTheory Metric
open scoped ENNReal Topology

namespace MMPCheck.Projective

variable {G Y B T : Type*} [MetricSpace Y] [CompactSpace Y] [MetricSpace B]
  {Z : T → Type*} [∀ t, MetricSpace (Z t)] {l : Filter T}

private lemma label_net (b : G → Y) (r : ℝ) (hr : 0 < r) :
    ∃ (n : ℕ) (u : Fin n → G), ∀ x, ∃ i, dist (b x) (b (u i)) < r := by
  obtain ⟨s, hs, hfin, hcov⟩ := exists_finite_cover_balls_of_isCompact_closure
    (s := Set.range b) isClosed_closure.isCompact hr
  let := hfin.fintype
  have h (y : s) : ∃ x, b x = y.val := hs y.property
  choose v hv using h
  let e := Fintype.equivFin s
  refine ⟨Fintype.card s, v ∘ e.symm, ?_⟩
  intro x
  obtain ⟨y, hy, hxy⟩ := Set.mem_iUnion₂.mp (hcov (Set.mem_range_self x))
  refine ⟨e ⟨y, hy⟩, ?_⟩
  rw [Function.comp_apply, e.symm_apply_apply, hv]
  exact hxy

private lemma horizontal_modulus (ι : Y → B) (hi : Continuous ι) (hj : Function.Injective ι)
    (π : ∀ t, Z t → Y) (a : ∀ t, G → Z t) (b : G → Y)
    (C : ℝ) (hC : 0 < C)
    (hd : ∀ᶠ t in l, DenseRange (a t))
    (hp : ∀ᶠ t in l, Continuous (π t) ∧ ∀ x, π t (a t x) = b x)
    (horiz : ∀ᶠ t in l, ∀ x y,
      dist (ι (b x)) (ι (b y)) ≤ C * dist (a t x) (a t y))
    (r : ℝ) (hr : 0 < r) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ r ∧ ∀ᶠ t in l, ∀ z x,
      dist z (a t x) < δ → dist (π t z) (b x) < r := by
  let e := (hi.isClosedEmbedding hj).isEmbedding.toHomeomorph
  have : CompactSpace (Set.range ι) := e.compactSpace
  obtain ⟨ε, hε, he⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous e.symm.continuous) r hr
  refine ⟨min r (ε / C), lt_min hr (div_pos hε hC), min_le_left _ _, ?_⟩
  filter_upwards [hd, hp, horiz] with t hdt hpt ht
  intro z x hz
  have h : dist (ι (π t z)) (ι (b x)) ≤ C * dist z (a t x) := by
    refine hdt.induction_on z (isClosed_le ((hi.comp hpt.1).dist continuous_const)
      (continuous_const.mul (continuous_id.dist continuous_const))) ?_
    intro y
    rw [hpt.2 y]
    exact ht y x
  have hlt : dist (e (π t z)) (e (b x)) < ε :=
    h.trans_lt ((lt_div_iff₀' hC).mp (lt_of_lt_of_le hz (min_le_right _ _)))
  simpa only [e.symm_apply_apply] using he hlt

/-- A single finite list of regular labels covers both projections of the
graph. The lower mass bound is only for balls centered at regular labels.
All slice assumptions are eventual. The dominating measure is fixed. -/
theorem outgoing_centers [TopologicalSpace G] [MeasurableSpace G] [OpensMeasurableSpace G]
    [IsCountablyGenerated l] (π : ∀ t, Z t → Y) (a : ∀ t, G → Z t) (b : G → Y)
    (ι : Y → B) (hi : Continuous ι) (hj : Function.Injective ι)
    (ha : ∀ᶠ t in l, Continuous (a t) ∧ DenseRange (a t))
    (hp : ∀ᶠ t in l, Continuous (π t) ∧ ∀ x, π t (a t x) = b x)
    (C : ℝ) (hC : 0 < C)
    (horiz : ∀ᶠ t in l, ∀ x y,
      dist (ι (b x)) (ι (b y)) ≤ C * dist (a t x) (a t y))
    (μ : T → Measure G) (ν : Measure G) [IsFiniteMeasure ν]
    (dom : ∀ᶠ t in l, μ t ≤ ν)
    (balls : ∀ r : ℝ, 0 < r → ∃ c : ℝ≥0∞, 0 < c ∧
      ∀ᶠ t in l, ∀ x, c ≤ μ t {y | dist (a t x) (a t y) < r})
    (upper : ∀ x y, ∀ r : ℝ, 0 < r →
      ∀ᶠ t in l, dist (a t x) (a t y) ≤ dist (b x) (b y) + r) :
    ∀ r : ℝ, 0 < r → ∃ (n : ℕ) (u : Fin n → G),
      ∀ᶠ t in l, ∀ z, ∃ i, dist z (a t (u i)) ≤ r ∧ dist (π t z) (b (u i)) ≤ r := by
  classical
  intro r hr
  obtain ⟨δ, hδ, hsmall, hmod⟩ :=
    horizontal_modulus ι hi hj π a b C hC (ha.mono fun _ h => h.2) hp horiz r hr
  have hq : 0 < δ / 4 := by linarith
  obtain ⟨n, u, hnet⟩ := label_net b _ hq
  refine ⟨n, u, ?_⟩
  let bad (t : T) : Set G :=
    if Continuous (a t) then {x | ∀ i, δ / 2 ≤ dist (a t x) (a t (u i))} else ∅
  have hm (t : T) : MeasurableSet (bad t) := by
    by_cases h : Continuous (a t)
    · simp only [bad, ite_eq_left h]
      apply IsClosed.measurableSet
      simp only [Set.ofPred_forall]
      exact isClosed_iInter fun i => isClosed_le continuous_const (h.dist continuous_const)
    simp only [bad, ite_eq_right h]
    exact MeasurableSet.empty
  have hzero : Tendsto (fun t => ν (bad t)) l (𝓝 0) := by
    rw [← measure_empty (μ := ν)]
    apply tendsto_measure_of_tendsto_indicator_of_isFiniteMeasure l ν hm
    intro x
    obtain ⟨i, hi'⟩ := hnet x
    filter_upwards [ha, upper x (u i) _ hq] with t ht h
    simp only [bad, ite_eq_left ht.1]
    refine ⟨fun hx => ?_, fun hx => False.elim hx⟩
    have hu : δ / 2 ≤ dist (a t x) (a t (u i)) := hx i
    exfalso
    linarith only [hi', h, hu]
  obtain ⟨c, hc, hmass⟩ := balls _ hq
  filter_upwards [ha, hmod, dom, hmass, hzero.eventually (gt_mem_nhds hc)]
    with t ht hπ hd hm' hbad
  intro z
  obtain ⟨x, hx⟩ := ht.2.exists_dist_lt z hq
  have hmiss : ¬ {y | dist (a t x) (a t y) < δ / 4} ⊆ bad t := by
    intro h
    exact (not_lt.mpr ((hm' x).trans ((hd _).trans (measure_mono h)))) hbad
  obtain ⟨y, hy, hnot⟩ := Set.not_subset.mp hmiss
  simp only [bad, ite_eq_left ht.1] at hnot
  change ¬ ∀ i, δ / 2 ≤ dist (a t y) (a t (u i)) at hnot
  obtain ⟨i, hi'⟩ := not_forall.mp hnot
  have hz : dist z (a t (u i)) < δ := by
    change dist (a t x) (a t y) < δ / 4 at hy
    linarith only [dist_triangle z (a t x) (a t (u i)),
      dist_triangle (a t x) (a t y) (a t (u i)), hx, hy, lt_of_not_ge hi']
  exact ⟨i, hz.le.trans hsmall, (hπ z (u i) hz).le⟩

end MMPCheck.Projective
