/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.LimitRowGlueAssembly
import DifferentialGeometry.Analysis.Calculus.MapConvergence.Locality

/-! # Countable tests and the countable chart cover, shared by the field children

Bamler II, arXiv v2 `synthflow31-arxiv-2.tex`, `Thm_smooth_convergence` (Theorem 9.31,
lines 5430–5455) and Definition 9.30.

Public versions of the helpers of `LimitRowAlongWholeTestsDensityJointProof.lean`, for the
countable determination of the time-vector and joint metric fields
(`LimitRowAlongWholeTestsChildren.lean`):

* `lrwtcTest U m p n Φ Φinf`: the iterated derivatives of order `≤ p` of `Φ - Φinf` are
  `≤ 1/(n+1)` on the `m`-th compact `lrwtcExh U m` of an exhaustion of the open set `U`;
  `eventually_lrwtcTest` and `mapCInf_of_lrwtcTest` say that passing all tests eventually is
  `C^∞` convergence on compacta of `U`;
* `lrwtc_transfer`: `C^∞` convergence transfers through a fixed smooth map when the maps are
  only eventually smooth;
* `lrwtc_countable_cover`: countably many charts `(c, c')` whose chart images `lrwtcImg S e`
  cover the chart images of all charts, for an open `S` of the regular part when the regular
  part is second countable.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Manifold DifferentialGeometry DifferentialGeometry.CheegerGromovCompactness
open Bamler Bamler.MetricFlow
open scoped Manifold ContDiff Topology
universe u
namespace RicciFlow.Bamler.Structure

/-! ## Countable tests for `C^∞` convergence on an open set -/

section Tests

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W]
  [NormedSpace ℝ W]

/-- The `m`-th compact of an exhaustion of `U`: the points of `closedBall 0 m` at distance
`≥ 1/(m+1)` from the complement of `U`. -/
def lrwtcExh (U : Set V) (m : ℕ) : Set V :=
  Metric.closedBall 0 m ∩ ⋂ y ∈ Uᶜ, {x | 1 / ((m : ℝ) + 1) ≤ dist x y}

omit [NormedSpace ℝ V] in
/-- The sets of the exhaustion are compact. -/
theorem lrwtcExh_isCompact [ProperSpace V] (U : Set V) (m : ℕ) :
    IsCompact (lrwtcExh U m) :=
  (isCompact_closedBall _ _).inter_right
    (isClosed_biInter fun _ _ => isClosed_le continuous_const (continuous_id.dist continuous_const))

omit [NormedSpace ℝ V] in
/-- The sets of the exhaustion lie in `U`. -/
theorem lrwtcExh_subset (U : Set V) (m : ℕ) : lrwtcExh U m ⊆ U := by
  intro x hx
  by_contra h
  have h1 : 1 / ((m : ℝ) + 1) ≤ dist x x := mem_iInter₂.1 hx.2 x h
  rw [dist_self] at h1
  have h2 : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
  linarith

omit [NormedSpace ℝ V] in
/-- Every compact subset of an open `U` lies in some set of the exhaustion. -/
theorem exists_subset_lrwtcExh {U : Set V} (hU : IsOpen U) {K : Set V} (hK : IsCompact K)
    (hKU : K ⊆ U) : ∃ m, K ⊆ lrwtcExh U m := by
  obtain ⟨δ, hδ, hδK⟩ := hK.exists_cthickening_subset_open hU hKU
  obtain ⟨r, hr⟩ := hK.isBounded.subset_closedBall 0
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hδ
  obtain ⟨m₁, hm₁⟩ := exists_nat_ge r
  refine ⟨max n m₁, fun x hx => ⟨?_, mem_iInter₂.2 fun y hy => ?_⟩⟩
  · exact Metric.closedBall_subset_closedBall (hm₁.trans (by exact_mod_cast le_max_right n m₁))
      (hr hx)
  · have hnm : (n : ℝ) + 1 ≤ ((max n m₁ : ℕ) : ℝ) + 1 := by
      have h := le_max_left n m₁
      exact_mod_cast Nat.add_le_add_right h 1
    have hle : 1 / (((max n m₁ : ℕ) : ℝ) + 1) ≤ 1 / ((n : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) hnm
    change 1 / (((max n m₁ : ℕ) : ℝ) + 1) ≤ dist x y
    refine le_of_not_gt fun h => hy (hδK (Metric.mem_cthickening_of_dist_le y x δ K hx ?_))
    rw [dist_comm]
    linarith

/-- The test `(m, p, n)` on `U`: the iterated derivatives of order `≤ p` of `Φ - Φinf` are
`≤ 1/(n+1)` on `lrwtcExh U m`. -/
def lrwtcTest (U : Set V) (m p n : ℕ) (Φ Φinf : V → W) : Prop :=
  ∀ r ≤ p, ∀ x ∈ lrwtcExh U m, mapDerivNorm r Φ Φinf x ≤ 1 / ((n : ℝ) + 1)

/-- `C^∞` convergence on compacta of `U` passes every test eventually. -/
theorem eventually_lrwtcTest [ProperSpace V] {U : Set V} {Φ : ℕ → V → W} {Φinf : V → W}
    (h : MapCInfConvergenceOnCompacts U Φ Φinf) (m p n : ℕ) :
    ∀ᶠ k in atTop, lrwtcTest U m p n (Φ k) Φinf := by
  obtain ⟨k0, hk0⟩ := h _ (lrwtcExh_isCompact U m) (lrwtcExh_subset U m) p _
    (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 1))
  exact eventually_atTop.2 ⟨k0, fun k hk r hr x hx => hk0 k hk r hr x hx⟩

/-- Passing every test eventually is `C^∞` convergence on compacta of the open set `U`. -/
theorem mapCInf_of_lrwtcTest {U : Set V} (hU : IsOpen U) {Φ : ℕ → V → W} {Φinf : V → W}
    (h : ∀ m p n, ∀ᶠ k in atTop, lrwtcTest U m p n (Φ k) Φinf) :
    MapCInfConvergenceOnCompacts U Φ Φinf := by
  intro K hK hKU p ε hε
  obtain ⟨m, hm⟩ := exists_subset_lrwtcExh hU hK hKU
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
  obtain ⟨k0, hk0⟩ := eventually_atTop.1 (h m p n)
  exact ⟨k0, fun k hk r hr x hx => (hk0 k hk r hr x (hm hx)).trans hn.le⟩

/-- **Transfer of `C^∞` convergence through a smooth map**, when the maps are only eventually
smooth. -/
theorem lrwtc_transfer [ProperSpace W] {D : Set V} {B : Set W} (hD : IsOpen D)
    (hB : IsOpen B) {θ : V → W} (hθ : ContDiffOn ℝ ∞ θ D) (hmap : MapsTo θ D B)
    {A : ℕ → W → ℝ} {Ainf : W → ℝ} (hA : MapCInfConvergenceOnCompacts B A Ainf)
    (hAc : ∀ᶠ k in atTop, ContDiffOn ℝ ∞ (A k) B) (hAinf : ContDiffOn ℝ ∞ Ainf B) :
    MapCInfConvergenceOnCompacts D (fun k x => A k (θ x)) (fun x => Ainf (θ x)) := by
  classical
  let A' : ℕ → W → ℝ := fun k => if ContDiffOn ℝ ∞ (A k) B then A k else Ainf
  have hA' : MapCInfConvergenceOnCompacts B A' Ainf :=
    hA.congr_eventually hB (hAc.mono fun k hk => by
      intro x _
      simp only [A', hk, ↓reduceIte]) (eqOn_refl _ _)
  have hA'c : ∀ k, ContDiffOn ℝ ∞ (A' k) B := by
    intro k
    by_cases hk : ContDiffOn ℝ ∞ (A k) B
    · simp only [A', hk, ↓reduceIte]
    · simp only [A', hk, ↓reduceIte]
      exact hAinf
  refine (hA'.precomp hD hB hθ hmap hA'c hAinf).congr_eventually hD
    (hAc.mono fun k hk => ?_) (eqOn_refl _ _)
  intro x _
  simp only [A', hk, ↓reduceIte]

end Tests

/-! ## Chart regions, chart images and the countable cover -/

/-- A regular chart together with a chart of its carrier. -/
abbrev LrwtcCh {I : Set ℝ} (F : MetricFlow.{u} I) :=
  Σ c : F.RegularChart, OpenPartialHomeomorph c.Carrier (EuclideanSpace ℝ (Fin c.dim))

/-- The chart region `lrstChartRegion₀` over an open set of space-time is open. -/
theorem lrwtc_isOpen_region₀ {I : Set ℝ} {F : MetricFlow.{u} I} (c : F.RegularChart)
    (c' : OpenPartialHomeomorph c.Carrier (EuclideanSpace ℝ (Fin c.dim)))
    {S : Set F.SpaceTime} (hS : IsOpen S) : IsOpen (lrstChartRegion₀ c c' S) := by
  rcases isEmpty_or_nonempty F.SpaceTime with hE | ⟨⟨d⟩⟩
  · convert isOpen_empty
    ext q
    simp only [mem_empty_iff_false, iff_false]
    rintro ⟨h1, -, -⟩
    exact hE.elim (c.toSpaceTime (c'.symm q.2, ⟨q.1, interior_subset h1⟩))
  · have hc : ContinuousOn (lrstRead (fun x : F.SpaceTime => x) d c c')
        (interior c.times ×ˢ c'.target) :=
      (continuousOn_lrstRead_id c c' d).mono fun q hq => ⟨interior_subset hq.1, hq.2⟩
    have h := hc.isOpen_inter_preimage (isOpen_interior.prod c'.open_target) hS
    convert h using 1
    ext q
    rw [mem_lrstChartRegion₀_iff c c' d]
    simp only [mem_inter_iff, mem_prod, mem_preimage]
    tauto

/-- The chart region `lrstChartRegion` (with a free last slot) over an open set is open. -/
theorem lrwtc_isOpen_region {I : Set ℝ} {F : MetricFlow.{u} I} {β : Type*}
    [TopologicalSpace β] (c : F.RegularChart)
    (c' : OpenPartialHomeomorph c.Carrier (EuclideanSpace ℝ (Fin c.dim)))
    {S : Set F.SpaceTime} (hS : IsOpen S) :
    IsOpen (lrstChartRegion c c' S : Set (ℝ × EuclideanSpace ℝ (Fin c.dim) × β)) :=
  (lrwtc_isOpen_region₀ c c' hS).preimage
    (continuous_fst.prodMk (continuous_fst.comp continuous_snd))

/-- The chart image of the region of `e` over `S`. -/
def lrwtcImg {I : Set ℝ} {F : MetricFlow.{u} I} (S : Set F.SpaceTime) (e : LrwtcCh F) :
    Set F.SpaceTime :=
  S ∩ e.1.toSpaceTime '' (e.2.source ×ˢ {t : e.1.times | (t : ℝ) ∈ interior e.1.times})

/-- Chart images over an open set are open. -/
theorem lrwtc_isOpen_img {I : Set ℝ} {F : MetricFlow.{u} I} {S : Set F.SpaceTime}
    (hS : IsOpen S) (e : LrwtcCh F) : IsOpen (lrwtcImg S e) :=
  hS.inter (e.1.isOpenEmbedding_toSpaceTime.isOpenMap _
    (e.2.open_source.prod (isOpen_interior.preimage continuous_subtype_val)))

/-- The chart point of a point of the region of `(c, c')` lies in the chart image. -/
theorem lrwtc_mem_img {I : Set ℝ} {F : MetricFlow.{u} I} {S : Set F.SpaceTime}
    (c : F.RegularChart) (c' : OpenPartialHomeomorph c.Carrier (EuclideanSpace ℝ (Fin c.dim)))
    {q : ℝ × EuclideanSpace ℝ (Fin c.dim)} (hq : q ∈ lrstChartRegion₀ c c' S) :
    c.toSpaceTime (c'.symm q.2, ⟨q.1, interior_subset hq.1⟩) ∈ lrwtcImg S ⟨c, c'⟩ :=
  ⟨hq.2.2 _, (c'.symm q.2, ⟨q.1, interior_subset hq.1⟩), ⟨c'.map_target hq.2.1, hq.1⟩, rfl⟩

/-- **The countable cover.** Countably many charts (atlas members) whose chart images cover the
chart images of all charts (atlas members), over an open `S` of a second countable regular
part. -/
theorem lrwtc_countable_cover {I : Set ℝ} {F : MetricFlow.{u} I}
    [SecondCountableTopology F.regularPart] {S : Set F.SpaceTime} (hS : IsOpen S)
    (hreg : S ⊆ F.regularPart) :
    ∃ g : ℕ → Option (LrwtcCh F),
      (∀ j e, g j = some e → e.2 ∈ atlas (EuclideanSpace ℝ (Fin e.1.dim)) e.1.Carrier) ∧
      ∀ e : LrwtcCh F, e.2 ∈ atlas (EuclideanSpace ℝ (Fin e.1.dim)) e.1.Carrier →
        ∀ x ∈ lrwtcImg S e, ∃ j e', g j = some e' ∧ x ∈ lrwtcImg S e' := by
  let ι := {e : LrwtcCh F // e.2 ∈ atlas (EuclideanSpace ℝ (Fin e.1.dim)) e.1.Carrier}
  obtain ⟨T, hT, hTU⟩ := TopologicalSpace.isOpen_iUnion_countable
    (fun i : ι => (Subtype.val ⁻¹' lrwtcImg S i.1 : Set F.regularPart))
    (fun i => (lrwtc_isOpen_img hS i.1).preimage continuous_subtype_val)
  have : Countable T := hT.to_subtype
  obtain ⟨g₀, hg₀⟩ := exists_surjective_nat (Option T)
  refine ⟨fun j => (g₀ j).map fun i => i.1.1, ?_, ?_⟩
  · intro j e hj
    replace hj : (g₀ j).map (fun i => i.1.1) = some e := hj
    cases h0 : g₀ j with
    | none => simp [h0] at hj
    | some i =>
      rw [h0] at hj
      have hj' : i.1.1 = e := Option.some.inj hj
      subst hj'
      exact i.1.2
  · intro e he x hx
    have hmem : (⟨x, hreg hx.1⟩ : F.regularPart) ∈
        ⋃ i : ι, (Subtype.val ⁻¹' lrwtcImg S i.1 : Set F.regularPart) :=
      mem_iUnion.2 ⟨⟨e, he⟩, hx⟩
    rw [← hTU] at hmem
    obtain ⟨i, hiT, hi⟩ := mem_iUnion₂.1 hmem
    obtain ⟨j, hj⟩ := hg₀ (some ⟨i, hiT⟩)
    refine ⟨j, i.1, ?_, hi⟩
    change (g₀ j).map (fun i => i.1.1) = some i.1
    rw [hj]
    rfl

end RicciFlow.Bamler.Structure
