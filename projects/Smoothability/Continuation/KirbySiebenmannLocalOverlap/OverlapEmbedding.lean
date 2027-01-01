module

public import IndexTheory.Donaldson.Model4
public import Smoothability.Topology.MicrobundleChartTransition
public import Smoothability.Topology.RadialReparametrization

/-! # Open embedding families realizing the original diagonal chart transitions -/

public section
noncomputable section

open Set Topology TopologicalSpace Metric

namespace Smoothability

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Compress the whole model inside a ball while fixing a smaller closed ball pointwise. -/
private theorem exists_ball_compression (a : ℝ) (ha : 0 < a) :
    ∃ f : E → E, IsOpenEmbedding f ∧
      (∀ v, ‖f v‖ < 2 * a) ∧ ∀ v, ‖v‖ ≤ a → f v = v := by
  let ρ : ℝ → ℝ := fun s => min s a + (a - a ^ 2 / max s a)
  have hdiv : a ^ 2 / a = a := by simp [pow_two, ha.ne']
  have hsmall (s : ℝ) (hs : s ≤ a) : ρ s = s := by
    simp [ρ, min_eq_left hs, max_eq_right hs, hdiv]
  have hlarge (s : ℝ) (hs : a ≤ s) : ρ s = 2 * a - a ^ 2 / s := by
    dsimp [ρ]
    rw [min_eq_right hs, max_eq_left hs]
    ring
  have hzero := hsmall 0 ha.le
  have hmono : StrictMonoOn ρ (Ici 0) := by
    intro s _ t _ hst
    by_cases ht : t ≤ a
    · simpa only [hsmall s (hst.le.trans ht), hsmall t ht] using hst
    have hat : a < t := lt_of_not_ge ht
    rw [hlarge t hat.le]
    by_cases hs : s ≤ a
    · rw [hsmall s hs]
      have hd := div_lt_div_of_pos_left (sq_pos_of_pos ha) ha hat
      rw [hdiv] at hd
      linarith
    · have has : a < s := lt_of_not_ge hs
      rw [hlarge s has.le]
      exact sub_lt_sub_left
        (div_lt_div_of_pos_left (sq_pos_of_pos ha) (ha.trans has) hst) _
  have hmax (s : ℝ) : max s a ≠ 0 := (ha.trans_le (le_max_right s a)).ne'
  have hcont : Continuous ρ :=
    (continuous_id.min continuous_const).add (continuous_const.sub
      (continuous_const.div (continuous_id.max continuous_const) hmax))
  refine ⟨RadialReparametrization.map ρ,
    RadialReparametrization.isOpenEmbedding_map ρ hzero hmono hcont.continuousOn, ?_, ?_⟩
  · intro v
    rw [RadialReparametrization.norm_map ρ hzero hmono]
    by_cases hv : ‖v‖ ≤ a
    · rw [hsmall _ hv]
      linarith
    · have hav : a < ‖v‖ := lt_of_not_ge hv
      rw [hlarge _ hav.le]
      linarith [div_pos (sq_pos_of_pos ha) (ha.trans hav)]
  · intro v hv
    by_cases hz : v = 0
    · simp [hz]
    rw [RadialReparametrization.map, hsmall _ hv, div_self (norm_ne_zero_iff.mpr hz), one_smul]

namespace SectionNeighborhoodEquiv

variable {B : Type*} [TopologicalSpace B]
  (e : SectionNeighborhoodEquiv (productZeroSectionMap B E) (productProjectionMap B E)
    (productZeroSectionMap B E) (productProjectionMap B E))

omit [NormedSpace ℝ E] in
private theorem forward_fiber (b : B) (v : E) (hv : (b, v) ∈ e.chart.source) :
    (b, (e.chart (b, v)).2) = e.chart (b, v) :=
  Prod.ext (e.map_projection _ hv).symm rfl

omit [NormedSpace ℝ E] in
private theorem backward_fiber (b : B) (v : E) (hv : (b, v) ∈ e.chart.target) :
    (b, (e.chart.symm (b, v)).2) = e.chart.symm (b, v) :=
  Prod.ext (e.symm_map_projection _ hv).symm rfl

/-- Restrict the original chart and its inverse to one fiber over the same point. -/
private def fiberChart (b : B) : OpenPartialHomeomorph E E where
  toFun v := (e.chart (b, v)).2
  invFun v := (e.chart.symm (b, v)).2
  source := (Prod.mk b) ⁻¹' e.chart.source
  target := (Prod.mk b) ⁻¹' e.chart.target
  map_source' := by
    intro v hv
    change (b, (e.chart (b, v)).2) ∈ e.chart.target
    rw [forward_fiber e b v hv]
    exact e.chart.map_source hv
  map_target' := by
    intro v hv
    change (b, (e.chart.symm (b, v)).2) ∈ e.chart.source
    rw [backward_fiber e b v hv]
    exact e.chart.map_target hv
  left_inv' := by
    intro v hv
    rw [forward_fiber e b v hv, e.chart.left_inv hv]
  right_inv' := by
    intro v hv
    rw [backward_fiber e b v hv, e.chart.right_inv hv]
  open_source := e.chart.open_source.preimage (continuous_const.prodMk continuous_id)
  open_target := e.chart.open_target.preimage (continuous_const.prodMk continuous_id)
  continuousOn_toFun := (e.chart.continuousOn.comp
    (continuous_const.prodMk continuous_id).continuousOn (fun _ hv => hv)).snd
  continuousOn_invFun := (e.chart.continuousOn_symm.comp
    (continuous_const.prodMk continuous_id).continuousOn (fun _ hv => hv)).snd

/-- A product chart around a zero section is locally realized, on a single uniform closed
fiber ball, by a compact-open family of actual origin-preserving embeddings of the whole model. -/
theorem exists_local_openEmbedding_family (b : B) :
    ∃ W : Opens B, b ∈ W ∧ ∃ a > 0, ∃ A : C(W, C(E, E)),
      (∀ y, IsOpenEmbedding (A y) ∧ A y 0 = 0) ∧
      ∀ (y : W) (v : E), ‖v‖ ≤ a →
        (y.val, v) ∈ e.chart.source ∧ e.chart (y.val, v) = (y.val, A y v) := by
  obtain ⟨u, s, hu, hs, hbu, hzero, hprod⟩ :=
    isOpen_prod_iff.mp e.chart.open_source b (0 : E) (e.source_section b)
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (hs.mem_nhds hzero)
  let W : Opens B := ⟨u, hu⟩
  let a := r / 2
  have ha : 0 < a := half_pos hr
  obtain ⟨f, hf, hbound, hfix⟩ := exists_ball_compression (E := E) a ha
  have hsource (y : W) (v : E) : (y.val, f v) ∈ e.chart.source := by
    apply hprod
    refine ⟨y.property, hball ?_⟩
    rw [Metric.mem_ball, dist_zero_right]
    calc
      ‖f v‖ < 2 * a := hbound v
      _ = r := by dsimp [a]; ring
  let eval : C(W × E, E) :=
    ⟨fun z => (e.chart (z.1.val, f z.2)).2,
      (e.chart.continuousOn.comp_continuous
        ((continuous_subtype_val.comp continuous_fst).prodMk (hf.continuous.comp continuous_snd))
        (fun z => hsource z.1 z.2)).snd⟩
  refine ⟨W, hbu, a, ha, eval.curry, ?_, ?_⟩
  · intro y
    constructor
    · let k := fiberChart e y.val
      let j : E → k.source := fun v => ⟨f v, hsource y v⟩
      have hj : IsOpenEmbedding j :=
        IsOpenEmbedding.of_comp j k.open_source.isOpenEmbedding_subtypeVal hf
      exact k.isOpenEmbedding_restrict.comp hj
    · change (e.chart (y.val, f 0)).2 = 0
      rw [hfix 0 (by simpa using ha.le)]
      exact congrArg Prod.snd (e.map_section y.val)
  · intro y v hv
    have hs' : (y.val, v) ∈ e.chart.source := by simpa only [hfix v hv] using hsource y v
    refine ⟨hs', ?_⟩
    change e.chart (y.val, v) = (y.val, (e.chart (y.val, f v)).2)
    rw [hfix v hv]
    exact (forward_fiber e _ _ hs').symm

end SectionNeighborhoodEquiv

open IndexTheory.Donaldson

/-- The transition on an actual overlap of two charts for the original diagonal microbundle
of a topological four-manifold agrees with its embedding family on a uniform closed ball. -/
theorem exists_local_diagonal_overlap_openEmbedding_family
    {M : Type*} [TopologicalSpace M]
    (c d : TopologicalMicrobundleChart Model4 (topologicalDiagonalSection (M := M))
      (topologicalDiagonalProjection (M := M))) (b : ↥(c.baseSet ⊓ d.baseSet)) :
    ∃ W : Opens ↥(c.baseSet ⊓ d.baseSet), b ∈ W ∧ ∃ a > 0,
      ∃ A : C(W, C(Model4, Model4)),
      (∀ y, IsOpenEmbedding (A y) ∧ A y 0 = 0) ∧
      ∀ (y : W) (v : Model4), ‖v‖ ≤ a →
        (y.val, v) ∈ (c.overlapTransition d).chart.source ∧
          d.chart (c.chart.symm (y.val.val, v)) = (y.val.val, A y v) := by
  obtain ⟨W, hb, a, ha, A, hA, hlocal⟩ :=
    (c.overlapTransition d).exists_local_openEmbedding_family b
  refine ⟨W, hb, a, ha, A, hA, ?_⟩
  intro y v hv
  obtain ⟨hs, he⟩ := hlocal y v hv
  refine ⟨hs, ?_⟩
  have h := c.transitionOn_coordinates d (c.baseSet ⊓ d.baseSet)
    inf_le_left inf_le_right (y.val, v) hs
  change (((c.overlapTransition d).chart (y.val, v)).1.val,
    ((c.overlapTransition d).chart (y.val, v)).2) = _ at h
  rw [he] at h
  exact h.symm

end Smoothability
