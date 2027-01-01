/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.WeakBckwdsDevEvolvedAnchorProof

/-! # Child (B3a) of the evolved charts, over a local distance bound

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Lem_weak_bckwds_pseudo`,
line 7292. The frozen child is `WeakBckwdsDevEvolvedDistStatement`
(`WeakBckwdsDevEvolvedAnchorProof.lean`). It is reduced to the local bound

* (B3a-loc) `WeakBckwdsDevEvolvedLocalDistStatement`, open: every `w ∈ V` has an open
  neighbourhood `O` and `c` with `d_{Tᵢ}(chartⱼ w, chartⱼ w') ≤ c` for `w' ∈ O`, large `j`;

by a connectedness and compactness argument (`weakBckwdsDev_eventually_bounded_of_local`,
generic in the distances): the points of `V` with an eventual bound on `d_{Tᵢ}(xᵢ, chartⱼ ·)`
form a set that is open and closed in `V` (triangle inequality on the neighbourhoods), and it
contains `x₀` (`chartⱼ zⱼ = x'ᵢ`, `zⱼ → x₀`, `d_{Tᵢ}(xᵢ, x'ᵢ) ≤ R`, finite on a connected row).
Compact subsets of `V` then have a uniform bound.

`weakBckwdsDevEvolvedCharts_of_localDist` closes the parent (3B) over (B2), (B3a-loc) and (B5).
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry
open scoped Manifold ContDiff Topology ENNReal
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## The generic connectedness argument -/

/-- Triangle inequality into `ofReal` bounds. -/
theorem weakBckwdsDev_tri_ofReal {Q : Type*} (d : Q → Q → ℝ≥0∞)
    (htri : ∀ a b c, d a c ≤ d a b + d b c) {a b c : Q} {r s : ℝ}
    (h1 : d a b ≤ ENNReal.ofReal r) (h2 : d b c ≤ ENNReal.ofReal s) :
    d a c ≤ ENNReal.ofReal (max r 0 + max s 0) := by
  calc d a c ≤ d a b + d b c := htri a b c
    _ ≤ ENNReal.ofReal (max r 0) + ENNReal.ofReal (max s 0) :=
      add_le_add (h1.trans (ENNReal.ofReal_le_ofReal (le_max_left _ _)))
        (h2.trans (ENNReal.ofReal_le_ofReal (le_max_left _ _)))
    _ = ENNReal.ofReal (max r 0 + max s 0) :=
      (ENNReal.ofReal_add (le_max_right _ _) (le_max_right _ _)).symm

/-- **Local bounds propagate along a preconnected set.** Let `d j` be symmetric with the
triangle inequality, `f j : M → Q j` and `x j : Q j`. If every `w ∈ V` has an open
neighbourhood on which `d j (f j w) (f j ·)` is eventually bounded, and `d j (x j) (f j w₀)` is
eventually bounded for one `w₀ ∈ V`, then `d j (x j) (f j ·)` is eventually uniformly bounded on
every compact subset of `V`. -/
theorem weakBckwdsDev_eventually_bounded_of_local {M : Type*} [TopologicalSpace M]
    {Q : ℕ → Type*} (d : ∀ j, Q j → Q j → ℝ≥0∞)
    (htri : ∀ j a b c, d j a c ≤ d j a b + d j b c) (hcomm : ∀ j a b, d j a b = d j b a)
    (f : ∀ j, M → Q j) (x : ∀ j, Q j) {V : Set M} (hV : IsPreconnected V)
    (hloc : ∀ w ∈ V, ∃ O : Set M, IsOpen O ∧ w ∈ O ∧ ∃ c : ℝ, ∀ᶠ j in atTop, ∀ w' ∈ O,
      d j (f j w) (f j w') ≤ ENNReal.ofReal c)
    {w₀ : M} (hw₀ : w₀ ∈ V) {r₀ : ℝ}
    (h₀ : ∀ᶠ j in atTop, d j (x j) (f j w₀) ≤ ENNReal.ofReal r₀) :
    ∀ K ⊆ V, IsCompact K → ∃ r : ℝ, ∀ᶠ j in atTop, ∀ w ∈ K,
      d j (x j) (f j w) ≤ ENNReal.ofReal r := by
  let P : Set M → Prop := fun s =>
    ∃ r : ℝ, ∀ᶠ j in atTop, ∀ w ∈ s, d j (x j) (f j w) ≤ ENNReal.ofReal r
  let u := ⋃₀ {O : Set M | IsOpen O ∧ P O}
  let v := ⋃₀ {O : Set M | IsOpen O ∧ ∀ w ∈ O, ¬ P {w}}
  have hu : IsOpen u := isOpen_sUnion fun O hO => hO.1
  have hv : IsOpen v := isOpen_sUnion fun O hO => hO.1
  have hdisj : Disjoint u v := by
    rw [Set.disjoint_left]
    rintro w ⟨O1, ⟨-, r, hr⟩, hw1⟩ ⟨O2, ⟨-, hn⟩, hw2⟩
    refine hn w hw2 ⟨r, hr.mono fun j hj w' hw' => ?_⟩
    rw [mem_singleton_iff.mp hw']
    exact hj w hw1
  have hcov : V ⊆ u ∪ v := by
    intro w hw
    obtain ⟨O, hO, hwO, c, hc⟩ := hloc w hw
    by_cases hg : P {w}
    · obtain ⟨r, hr⟩ := hg
      refine Or.inl ⟨O, ⟨hO, max r 0 + max c 0, ?_⟩, hwO⟩
      filter_upwards [hr, hc] with j h1 h2 w' hw'
      exact weakBckwdsDev_tri_ofReal (d j) (htri j) (h1 w (mem_singleton w)) (h2 w' hw')
    · refine Or.inr ⟨O, ⟨hO, fun w' hw' hg' => hg ?_⟩, hwO⟩
      obtain ⟨r, hr⟩ := hg'
      refine ⟨max r 0 + max c 0, ?_⟩
      filter_upwards [hr, hc] with j h1 h2 w'' hw''
      rw [mem_singleton_iff.mp hw'']
      exact weakBckwdsDev_tri_ofReal (d j) (htri j) (h1 w' (mem_singleton w'))
        ((hcomm j _ _).trans_le (h2 w' hw'))
  have hne : (V ∩ u).Nonempty := by
    obtain ⟨O, hO, hwO, c, hc⟩ := hloc w₀ hw₀
    refine ⟨w₀, hw₀, O, ⟨hO, max r₀ 0 + max c 0, ?_⟩, hwO⟩
    filter_upwards [h₀, hc] with j h1 h2 w' hw'
    exact weakBckwdsDev_tri_ofReal (d j) (htri j) h1 (h2 w' hw')
  have hVu : V ⊆ u := hV.subset_left_of_subset_union hu hv hdisj hcov hne
  intro K hKV hK
  change P K
  refine hK.induction_on (p := P) ?_ ?_ ?_ ?_
  · exact ⟨0, Eventually.of_forall fun j w hw => hw.elim⟩
  · rintro s t hst ⟨r, hr⟩
    exact ⟨r, hr.mono fun j hj w hw => hj w (hst hw)⟩
  · rintro s t ⟨r1, h1⟩ ⟨r2, h2⟩
    refine ⟨max r1 r2, ?_⟩
    filter_upwards [h1, h2] with j hj1 hj2 w hw
    rcases hw with hw | hw
    · exact (hj1 w hw).trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))
    · exact (hj2 w hw).trans (ENNReal.ofReal_le_ofReal (le_max_right _ _))
  · intro w hw
    obtain ⟨O, ⟨hO, hPO⟩, hwO⟩ := hVu (hKV hw)
    exact ⟨O, mem_nhdsWithin_of_mem_nhds (hO.mem_nhds hwO), hPO⟩

/-! ## (B3a-loc) -/

variable (E) in
/-- **Child (B3a-loc): local final-time distance bound** (line 7292). Under the hypotheses
of (B3a), every `w ∈ V` has an open neighbourhood `O` and `c` with
`d_{Tᵢ}(chartⱼ w, chartⱼ w') ≤ c` for all `w' ∈ O` and large `j`.

*Why true.* Take the atlas chart `c` at `w` and a closed coordinate ball
`B̄ = B̄(c w, 2s) ⊆ c.target` with `c⁻¹(B̄) ⊆ V`, and `O = c⁻¹(B(c w, s)) ∩ c.source`. The
limit coefficients are bounded on `B̄` (continuity), so by `metric_converges` at order `0` and
`σ = 0` the coefficients of `(chartⱼ ∘ c⁻¹)^* g_{tᵢ}` are eventually `≤ Λ`; by the drift (B1)
at `λ = 1`, those of `(chartⱼ ∘ c⁻¹)^* g_{Tᵢ}` are `≤ 2Λ` (the points `c⁻¹(B̄)` lie in
`V ⊆ closure V`). `chartⱼ ∘ c⁻¹` is eventually smooth near `B̄` (`exhausts`), so the segment
bound `riemannianEDistOf_le_of_pullbackMetric_segment` gives `d_{Tᵢ} ≤ √(2Λ) · s`.

*Refute note.* Only the drift on `V` is used, never the flow off `chartⱼ(closure V)`. -/
def WeakBckwdsDevEvolvedLocalDistStatement : Prop :=
  ∀ n : ℕ, Module.finrank ℝ E = n → 2 ≤ n →
  ∀ (Y : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E) (D ε : ℕ → ℝ)
    (y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ)
    (U : ℕ → Set (EuclideanSpace ℝ (Fin n)))
    (ψ : ∀ i, EuclideanSpace ℝ (Fin n) → (X i).data.M),
  WeakBckwdsRowHyps n Y X D ε y U ψ →
  ∀ t : ℕ → ℝ, (∀ i, (X i).time - t i ∈ Icc (1 : ℝ) 2) →
  ∀ L : SplitConeLimitGen n (n - 2) 1 X y t, ∀ ξ : ℕ → ℕ, StrictMono ξ →
  ∀ V : Set L.Limit, IsOpen V → IsCompact (closure V) →
    WeakBckwdsDevSlabDrift L ξ (closure V) →
    ∀ w ∈ V, ∃ O : Set L.Limit, IsOpen O ∧ w ∈ O ∧ ∃ c : ℝ, ∀ᶠ j in atTop, ∀ w' ∈ O,
      riemannianEDistOf ((X (L.subsequence (ξ j))).data.S.base.metric
          (X (L.subsequence (ξ j))).time) (L.chart (ξ j) w) (L.chart (ξ j) w') ≤
        ENNReal.ofReal c

/-! ## (B3a) and the parent -/

/-- **(B3a) over (B3a-loc).** See the module docstring. -/
theorem weakBckwdsDevEvolvedDist_of_local (hloc : WeakBckwdsDevEvolvedLocalDistStatement.{u} E) :
    WeakBckwdsDevEvolvedDistStatement.{u} E := by
  intro n hdim h2n Y X D ε y U ψ hrows t ht L R x' hdist ξ hξ x₀ z hz hch V hVo hVc hx₀ hcl
    hdrift K hK hKc
  have hl := hloc n hdim h2n Y X D ε y U ψ hrows t ht L ξ hξ V hVo hcl hdrift
  have hσ : Tendsto (fun j => L.subsequence (ξ j)) atTop atTop :=
    (L.strictMono.comp hξ).tendsto_atTop
  let d : ∀ j, (X (L.subsequence (ξ j))).data.M → (X (L.subsequence (ξ j))).data.M → ℝ≥0∞ :=
    fun j => riemannianEDistOf ((X (L.subsequence (ξ j))).data.S.base.metric
      (X (L.subsequence (ξ j))).time)
  have htri : ∀ j a b c, d j a c ≤ d j a b + d j b c := fun j a b c =>
    riemannianEDistOf_triangle _ a b c
  have hcomm : ∀ j a b, d j a b = d j b a := fun j a b => riemannianEDistOf_comm _ a b
  obtain ⟨O, hO, hxO, c, hc⟩ := hl x₀ hx₀
  have h₀ : ∀ᶠ j in atTop, d j (X (L.subsequence (ξ j))).data.basepoint
      (L.chart (ξ j) x₀) ≤ ENNReal.ofReal (max (max R 0) 0 + max c 0) := by
    filter_upwards [hσ.eventually hdist, hch, hz.eventually (hO.mem_nhds hxO), hc] with
      j hd hchj hzj hcj
    have hR : d j (X (L.subsequence (ξ j))).data.basepoint (x' (L.subsequence (ξ j))) ≤
        ENNReal.ofReal (max R 0) :=
      (ENNReal.le_ofReal_iff_toReal_le (riemannianEDistOf_ne_top_of_preconnected _ _ _)
        (le_max_right R 0)).mpr (hd.trans (le_max_left R 0))
    have h2 : d j (x' (L.subsequence (ξ j))) (L.chart (ξ j) x₀) ≤ ENNReal.ofReal c := by
      rw [← hchj.2, hcomm]
      exact hcj (z j) hzj
    exact weakBckwdsDev_tri_ofReal (d j) (htri j) hR h2
  obtain ⟨r, hr⟩ := weakBckwdsDev_eventually_bounded_of_local d htri hcomm
    (fun j => L.chart (ξ j)) (fun j => (X (L.subsequence (ξ j))).data.basepoint) hVc hl hx₀ h₀
    K hK hKc
  refine ⟨max r 0 + 1, hr.mono fun j hj w hw => (hj w hw).trans_lt ?_⟩
  exact (ENNReal.ofReal_le_ofReal (le_max_left r 0)).trans_lt
    ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by linarith))

/-- **(3B) `WeakBckwdsDevEvolvedChartsStatement` over (B2), (B3a-loc) and (B5).** -/
theorem weakBckwdsDevEvolvedCharts_of_localDist
    (h2 : WeakBckwdsDevFinalSliceConvergesStatement.{u} E)
    (hloc : WeakBckwdsDevEvolvedLocalDistStatement.{u} E)
    (h5 : WeakBckwdsDevChartTransferStatement.{u} E) :
    WeakBckwdsDevEvolvedChartsStatement.{u} E :=
  weakBckwdsDevEvolvedCharts_of_dist h2 (weakBckwdsDevEvolvedDist_of_local hloc) h5

end RicciFlow.Bamler.Structure
