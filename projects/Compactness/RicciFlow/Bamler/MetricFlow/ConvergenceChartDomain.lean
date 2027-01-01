/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.ConvergenceChartSubseq

/-!
# Toward the full-sequence domain clause of Theorem 9.21 (lane DOU, supporting results)

Bamler, *Compactness theory of the space of super Ricci flows*, Inventiones 2023, Section 9.4:
Definition 9.20 (`Def_smooth_convergence`) and Theorem 9.21 (`Thm_smooth_convergence`) in the
owner's atlas form (`ConvergenceChart`, frozen in `ConvergenceChart`). Scout S-L9
(the project notes) planned the full-sequence domain clause `domain_of_uniform`
(its B7): from the uniform chart clause `UniformChartAt` at `x_∞` (one neighbourhood `W` of `x_∞`
in the image of an atlas member along a further subsequence of every subsequence, below
`sup I^∞`) and Definition 9.20 at `x_∞`, an open `U ∋ x_∞` with `U ⊆ R^∞`, `U ⊆ R*` of the
original sequence and `U` below `sup I^∞` (V-9: the domain excludes `t_max`). This is what
"`R*` is open and `R* ⊆ R^∞`" of Theorem 9.21 needs.

This file proves the subsequence part of S-L9's plan; the main theorem is not proved here (see
the evidence the project notes: its first conjunct is Lemma 9.23's
regularity assertion, which `UniformChartAt` does not give, and `U ⊆ R*` needs the chartwise
geometric step "image of a member ⊆ `R*`" from Theorem 9.21(a)). All results are label P.

## Main results

- `pos_liminf_of_forall_subseq`: a `liminf > 0` along a further subsequence of every
  subsequence gives `liminf > 0` (the `volume` clause of Definition 9.20 at fixed points and a
  fixed scale is subsequence-robust).
- `conjugateFlowConvergesWithin_of_forall_eventually`: journal Definition 6.7 from admissible
  exceptional sets index by index (a diagonal over the scales `k⁻¹`).
- `conjugateFlowConvergesWithin_of_forall_subseq`, `pointConvergesWithin_of_forall_subseq`:
  **the subsequence principle for convergence within a correspondence** (journal Definitions 6.7
  and 6.10; R-L9A advisory A4(ii)): convergence along a further subsequence of every subsequence
  gives convergence of the sequence. Definition 6.7 is convergence in measure of the embedded
  `W₁` distances, so it is topological in this sense despite its exceptional sets.
- `isSmoothAt_of_forall_subseq_eventually`, `isSmoothAt_iff_forall_subseq`: **the subsequence
  principle for Definition 9.20 below `t_max`, at fixed points and a fixed scale** (R-L9A A4):
  Definition 9.20 at `x_∞` holds iff there are points `x_n` and a scale `r` such that along a
  further subsequence of every subsequence the points `x_{σ τ k}` and `r` give a witness of the
  subsequence. The fields `converges`, `regular`, `unscathed`, `curvature` and `volume` are
  subsequence-robust once the points and the scale are fixed; a scale depending on the
  subsequence is not (the `volume` clause is not monotone in `r` without volume comparison).
- `sliceVolume_sliceBall_pos`, `regularBallVolume_pos`: slice balls of positive radius at regular
  points have positive volume; the floor `|B(z, r)|` of the limit is independent of the
  subsequence (the limit half of R-L9A advisory A4(i)).
- `Setting.exists_pointConvergesWithin_extend`: journal Theorem 6.19 in the form of witness points
  (every point of the limit is the limit within the correspondence of points of the full sequence).
- `UniformChartAt.eventually_nhds`: the uniform chart clause holds at every point near `x_∞`.
- `UniformChartAt.exists_isOpen_subset_regularPart`: given `x_∞ ∈ R^∞`, an open `U ∋ x_∞` with
  `U ⊆ R^∞`, below `sup I^∞`, at every point of which the uniform chart clause holds: all
  conjuncts of S-L9's `domain_of_uniform` except `U ⊆ R*`.
- `Setting.not_isLeast`: in the setting of Section 9.4 no `I^o` has a least element, so the
  initial-time degeneracy of Theorem 9.21(c) (R-L9A advisories A1, A2; Remark 6.11) cannot occur.
-/

open Set Filter MeasureTheory Topology
open MeasureTheory.ProbabilityMeasure (wassersteinOnePrimal)
open scoped ENNReal NNReal Manifold

noncomputable section

universe u v

namespace Bamler.MetricFlow.SmoothConvergence

/-! ## Subsequence principles -/

/-- **A positive `liminf` along a further subsequence of every subsequence gives a positive
`liminf`** (in `ℝ≥0∞`): if `liminf u = 0`, a subsequence tends to `0`, and so does every further
subsequence. Used for the `volume` clause of Definition 9.20 (S-L9's B7, Theorem 9.21, whose
domain lies below `sup I^∞`, V-9). -/
theorem pos_liminf_of_forall_subseq {u : ℕ → ℝ≥0∞}
    (h : ∀ σ : ℕ → ℕ, StrictMono σ → ∃ τ : ℕ → ℕ, StrictMono τ ∧
      0 < liminf (fun k => u (σ (τ k))) atTop) :
    0 < liminf u atTop := by
  by_contra hne
  have h0 : liminf u atTop = 0 := le_antisymm (not_lt.mp hne) bot_le
  have hfreq : ∀ k : ℕ, ∃ᶠ n in atTop, u n < (k : ℝ≥0∞)⁻¹ := fun k =>
    frequently_lt_of_liminf_lt (by isBoundedDefault)
      (h0 ▸ ENNReal.inv_pos.2 (ENNReal.natCast_ne_top k))
  obtain ⟨σ, hσ, hσu⟩ := extraction_forall_of_frequently hfreq
  obtain ⟨τ, hτ, hpos⟩ := h σ hσ
  have hlim : Tendsto (fun k => u (σ (τ k))) atTop (𝓝 0) := by
    refine ENNReal.tendsto_nhds_zero.2 fun ε hε => ?_
    obtain ⟨N, hN⟩ := ENNReal.exists_inv_nat_lt hε.ne'
    filter_upwards [eventually_ge_atTop N] with k hk
    have hNk : (N : ℝ≥0∞) ≤ τ k := Nat.cast_le.2 (hk.trans (hτ.id_le k))
    exact ((hσu (τ k)).le.trans (ENNReal.inv_le_inv.2 hNk)).trans hN.le
  rw [hlim.liminf_eq] at hpos
  exact lt_irrefl _ hpos

section Within

variable {I : Option ℕ → Set ℝ} {F : ∀ o, MetricFlow.{u} (I o)} {A : Set ℝ}
  {C : MetricFlow.Correspondence.{u, v} F A} {S : Option ℕ → Set ℝ} {hS : ∀ o, S o ⊆ I o}
  {μ : ∀ o, ((F o).restrict (hS o)).ConjugateHeatFlow} {J : Set ℝ}

/-- **Journal Definition 6.7 from admissible exceptional sets index by index**: if for every
scale `k⁻¹`, for large `n` there is an exceptional set `E` of volume at most `k⁻¹` that is
admissible at the index `n` (the conditions of Definition 6.7 at `n`, with transport at most
`k⁻¹` off `E`), the conjugate heat flows converge within the correspondence. The exceptional
sets of the sequence are chosen at the largest admissible scale `k ≤ n` (a diagonal). A step of
S-L9's B7 toward the witness points of Definition 9.20 in Theorem 9.21 (below `sup I^∞`, V-9). -/
theorem conjugateFlowConvergesWithin_of_forall_eventually (hJ0 : J ⊆ S none)
    (hJn : ∀ᶠ n in atTop, J ⊆ S (some n))
    (h : ∀ k : ℕ, ∀ᶠ n in atTop, ∃ E : Set ℝ, (NullMeasurableSet E volume ∧ E ⊆ A) ∧
      volume E ≤ (k : ℝ≥0∞)⁻¹ ∧
      (J ∩ S none ⊆ (S (some n) ∩ A) \ E ∧ (S (some n) ∩ A) \ E = (S none ∩ A) \ E ∧
        (S none ∩ A) \ E ⊆ C.commonTimes (some n) none) ∧
      ∀ (t : ℝ) (hn : t ∈ S (some n)) (h₀ : t ∈ S none)
        (hc : t ∈ C.commonTimes (some n) none), t ∉ E →
          wassersteinOnePrimal
            (((μ (some n)).probability ⟨t, hn⟩).map (C.embedding (some n) ⟨t, hc.1⟩))
            (((μ none).probability ⟨t, h₀⟩).map (C.embedding none ⟨t, hc.2⟩)) ≤
            (k : ℝ≥0∞)⁻¹) :
    C.ConjugateFlowConvergesWithin S hS μ J := by
  classical
  let Q : ℕ → ℕ → Prop := fun n k => ∃ E : Set ℝ, (NullMeasurableSet E volume ∧ E ⊆ A) ∧
    volume E ≤ (k : ℝ≥0∞)⁻¹ ∧
    (J ∩ S none ⊆ (S (some n) ∩ A) \ E ∧ (S (some n) ∩ A) \ E = (S none ∩ A) \ E ∧
      (S none ∩ A) \ E ⊆ C.commonTimes (some n) none) ∧
    ∀ (t : ℝ) (hn : t ∈ S (some n)) (h₀ : t ∈ S none)
      (hc : t ∈ C.commonTimes (some n) none), t ∉ E →
        wassersteinOnePrimal
          (((μ (some n)).probability ⟨t, hn⟩).map (C.embedding (some n) ⟨t, hc.1⟩))
          (((μ none).probability ⟨t, h₀⟩).map (C.embedding none ⟨t, hc.2⟩)) ≤ (k : ℝ≥0∞)⁻¹
  let K : ℕ → ℕ := fun n => Nat.findGreatest (Q n) n
  have hK : ∀ k : ℕ, ∀ᶠ n in atTop, k ≤ K n := fun k => by
    filter_upwards [h k, eventually_ge_atTop k] with n hn hkn
    exact Nat.le_findGreatest hkn hn
  have hQK : ∀ᶠ n in atTop, Q n (K n) := by
    filter_upwards [h 0] with n hn
    exact Nat.findGreatest_spec (Nat.zero_le n) hn
  let E : ℕ → Set ℝ := fun n => if hq : Q n (K n) then hq.choose else ∅
  have hspec : ∀ᶠ n in atTop, (NullMeasurableSet (E n) volume ∧ E n ⊆ A) ∧
      volume (E n) ≤ ((K n : ℕ) : ℝ≥0∞)⁻¹ ∧
      (J ∩ S none ⊆ (S (some n) ∩ A) \ E n ∧ (S (some n) ∩ A) \ E n = (S none ∩ A) \ E n ∧
        (S none ∩ A) \ E n ⊆ C.commonTimes (some n) none) ∧
      ∀ (t : ℝ) (hn : t ∈ S (some n)) (h₀ : t ∈ S none)
        (hc : t ∈ C.commonTimes (some n) none), t ∉ E n →
          wassersteinOnePrimal
            (((μ (some n)).probability ⟨t, hn⟩).map (C.embedding (some n) ⟨t, hc.1⟩))
            (((μ none).probability ⟨t, h₀⟩).map (C.embedding none ⟨t, hc.2⟩)) ≤
            ((K n : ℕ) : ℝ≥0∞)⁻¹ := by
    filter_upwards [hQK] with n hn
    have hEn : E n = hn.choose := dite_eq_left hn
    rw [hEn]
    exact hn.choose_spec
  have hsmall : ∀ ε : ℝ≥0∞, 0 < ε → ∀ᶠ n in atTop, ((K n : ℕ) : ℝ≥0∞)⁻¹ ≤ ε := fun ε hε => by
    obtain ⟨k, hk⟩ := ENNReal.exists_inv_nat_lt hε.ne'
    filter_upwards [hK k] with n hn
    exact (ENNReal.inv_le_inv.2 (Nat.cast_le.2 hn)).trans hk.le
  refine ⟨hJ0, hJn, E, fun n => ?_, hspec.mono fun n hn => hn.2.2.1,
    ENNReal.tendsto_nhds_zero.2 fun ε hε => ?_, fun ε hε => ?_⟩
  · by_cases hq : Q n (K n)
    · have hEn : E n = hq.choose := dite_eq_left hq
      rw [hEn]
      exact hq.choose_spec.1
    · have hEn : E n = ∅ := dite_eq_right hq
      rw [hEn]
      exact ⟨nullMeasurableSet_empty, empty_subset _⟩
  · filter_upwards [hspec, hsmall ε hε] with n hn hε'
    exact hn.2.1.trans hε'
  · filter_upwards [hspec, hsmall ε hε] with n hn hε' t ht h₀ hc htE
    exact (hn.2.2.2 t ht h₀ hc htE).trans hε'

/-- **The subsequence principle for journal Definition 6.7**: conjugate heat flows that converge
within the correspondence along a further subsequence of every subsequence (in the reindexed
correspondence, with the same retained set) converge within it. For every scale `k⁻¹` the
existence of an admissible exceptional set at the index `n` holds eventually along a further
subsequence of every subsequence, hence eventually (`eventually_of_forall_subseq`), and the
diagonal `conjugateFlowConvergesWithin_of_forall_eventually` concludes. Part of S-L9's B7 toward
the witness points of Definition 9.20 in Theorem 9.21 (below `sup I^∞`, V-9; R-L9A A4(ii)). -/
theorem conjugateFlowConvergesWithin_of_forall_subseq
    (h : ∀ σ : ℕ → ℕ, StrictMono σ → ∃ τ : ℕ → ℕ, StrictMono τ ∧
      (C.reindex (Option.map (σ ∘ τ))).ConjugateFlowConvergesWithin (fun o => S (o.map (σ ∘ τ)))
        (fun o => hS (o.map (σ ∘ τ))) (fun o => μ (o.map (σ ∘ τ))) J) :
    C.ConjugateFlowConvergesWithin S hS μ J := by
  obtain ⟨τ₀, -, hJ0, -⟩ := h id strictMono_id
  refine conjugateFlowConvergesWithin_of_forall_eventually hJ0
    (eventually_of_forall_subseq fun σ hσ => ?_) fun k =>
      eventually_of_forall_subseq fun σ hσ => ?_
  · obtain ⟨τ, hτ, -, hJn, -⟩ := h σ hσ
    exact ⟨τ, hτ, hJn⟩
  · obtain ⟨τ, hτ, -, -, E, hEm, hgood, hvol, hW⟩ := h σ hσ
    have hk : (0 : ℝ≥0∞) < (k : ℝ≥0∞)⁻¹ := ENNReal.inv_pos.2 (ENNReal.natCast_ne_top k)
    refine ⟨τ, hτ, ?_⟩
    filter_upwards [hgood, ENNReal.tendsto_nhds_zero.1 hvol _ hk, hW _ hk] with j hj hjv hjW
    exact ⟨E j, hEm j, hjv, hj, hjW⟩

/-- **The subsequence principle for journal Definition 6.7 on compact time-intervals**: the
literal form of `ConjugateFlowConvergesWithinOnCompacts`, interval by interval. Part of S-L9's
B7 toward the witness points of Definition 9.20 in Theorem 9.21 (below `sup I^∞`, V-9). -/
theorem conjugateFlowConvergesWithinOnCompacts_of_forall_subseq
    (h : ∀ σ : ℕ → ℕ, StrictMono σ → ∃ τ : ℕ → ℕ, StrictMono τ ∧
      (C.reindex (Option.map (σ ∘ τ))).ConjugateFlowConvergesWithinOnCompacts
        (fun o => S (o.map (σ ∘ τ))) (fun o => hS (o.map (σ ∘ τ)))
        (fun o => μ (o.map (σ ∘ τ))) J) :
    C.ConjugateFlowConvergesWithinOnCompacts S hS μ J := fun a b hab =>
  conjugateFlowConvergesWithin_of_forall_subseq fun σ hσ =>
    let ⟨τ, hτ, hστ⟩ := h σ hσ
    ⟨τ, hτ, hστ a b hab⟩

/-- **The subsequence principle for convergence of points within a correspondence** (journal
Definition 6.10; R-L9A advisory A4(ii)): if along a further subsequence of every subsequence the
points converge within the reindexed correspondence, uniformly over `J₀`, they converge within
the correspondence. The terminal times by `eventually_of_forall_subseq` on each neighbourhood,
the kernels by `conjugateFlowConvergesWithinOnCompacts_of_forall_subseq`. Part of S-L9's B7
toward the witness points of Definition 9.20 in Theorem 9.21 (below `sup I^∞`, V-9). -/
theorem pointConvergesWithin_of_forall_subseq {T : ∀ o, I o} {x : ∀ o, (F o).Slice (T o)}
    {J₀ : Set ℝ}
    (h : ∀ σ : ℕ → ℕ, StrictMono σ → ∃ τ : ℕ → ℕ, StrictMono τ ∧
      (C.reindex (Option.map (σ ∘ τ))).PointConvergesWithin (fun o => T (o.map (σ ∘ τ)))
        (fun o => x (o.map (σ ∘ τ))) J₀) :
    C.PointConvergesWithin T x J₀ := by
  refine (MetricFlow.Correspondence.pointConvergesWithin_iff C T x J₀).mpr ⟨fun U hU => ?_,
    conjugateFlowConvergesWithinOnCompacts_of_forall_subseq fun σ hσ => ?_⟩
  · refine eventually_of_forall_subseq (p := fun n => ((T (some n) : ℝ)) ∈ U) fun σ hσ => ?_
    obtain ⟨τ, hτ, hστ⟩ := h σ hσ
    exact ⟨τ, hτ, ((MetricFlow.Correspondence.pointConvergesWithin_iff _ _ _ J₀).mp hστ).1 hU⟩
  · obtain ⟨τ, hτ, hστ⟩ := h σ hσ
    exact ⟨τ, hτ, ((MetricFlow.Correspondence.pointConvergesWithin_iff _ _ _ J₀).mp hστ).2⟩

end Within

/-! ## The volume floor from the limit slice ball -/

/-- **A slice ball of positive radius in a Ricci flow spacetime has positive volume** (journal
Definition 9.2; the `volume` clause of Definition 9.20): it contains the image, at the time of its
centre, of a Riemannian ball of a chart of the atlas, an open set of positive Riemannian volume.
The limit half of R-L9A advisory A4(i) in S-L9's B7 route to Theorem 9.21 (below `sup I^∞`,
V-9): the floor `|B(z, r)|` of the limit does not depend on the subsequence. -/
theorem sliceVolume_sliceBall_pos {I' : Set ℝ} {𝓜 : Type u} [TopologicalSpace 𝓜]
    (𝓢 : RicciFlow.Geometry.RicciFlowSpacetime I' 𝓜) (x : 𝓜) {r : ℝ} (hr : 0 < r) :
    0 < 𝓢.sliceVolume (𝓢.time x) (𝓢.sliceBall x r) := by
  let φ := 𝓢.chartAt x
  have hφ : φ ∈ 𝓢.atlas := 𝓢.chartAt_mem_atlas x
  obtain ⟨p, hp⟩ : x ∈ range φ := 𝓢.mem_range_chartAt x
  have hpt : ((p.2 : ℝ)) = 𝓢.time x := (φ.time_eq_of_apply_eq hp).symm
  have ht : 𝓢.time x ∈ φ.times := hpt ▸ p.2.2
  have hp' : φ (p.1, ⟨𝓢.time x, ht⟩) = x := by
    have hq : (⟨𝓢.time x, ht⟩ : φ.times) = p.2 := Subtype.ext hpt.symm
    rw [hq]
    exact hp
  let U : Set φ.Carrier :=
    {a | DifferentialGeometry.riemannianEDistOf (φ.metric (𝓢.time x)) p.1 a < ENNReal.ofReal r}
  have hU : IsOpen U := isOpen_lt
    (DifferentialGeometry.Geometry.Riemannian.continuous_riemannianEDist _ p.1) continuous_const
  have hUS : 𝓢.chartSliceImage φ (𝓢.time x) U ⊆ 𝓢.sliceBall x r := by
    rintro y ⟨a, ha, hts, rfl⟩
    refine ⟨φ.time_apply _, ?_⟩
    calc 𝓢.sliceEDist (𝓢.time x) x (φ (a, ⟨𝓢.time x, hts⟩))
        = 𝓢.sliceEDist (𝓢.time x) (φ (p.1, ⟨𝓢.time x, hts⟩)) (φ (a, ⟨𝓢.time x, hts⟩)) := by
          rw [hp']
      _ ≤ DifferentialGeometry.riemannianEDistOf (φ.metric (𝓢.time x)) p.1 a :=
          𝓢.sliceEDist_le hφ _ _ _ rfl
      _ < ENNReal.ofReal r := ha
  have := DifferentialGeometry.Integral.Measure.riemannianVolumeMeasure_isOpenPosMeasure
    (I := 𝓡 φ.dim) (M := φ.Carrier) (φ.metric (𝓢.time x))
  refine lt_of_lt_of_le (hU.measure_pos _ ⟨p.1, ?_⟩) (𝓢.le_sliceVolume hφ ht hU hUS)
  change DifferentialGeometry.riemannianEDistOf _ p.1 p.1 < _
  rw [DifferentialGeometry.riemannianEDistOf_self]
  exact ENNReal.ofReal_pos.2 hr

/-! ## Definition 9.20 along subsequences, at fixed points and a fixed scale -/

variable {I : Option ℕ → Set ℝ} {P : ∀ o, MetricFlowPair.{u} (I o)} {A : Set ℝ}
  {C : MetricFlow.Correspondence.{u, v} (fun o => (P o).flow) A} {J : Set ℝ}

section Smooth

variable {hI : ∀ o, (P o).times.OrdConnected} {hIn : ∀ o, (P o).times.Nontrivial}
  {hcompat : RegularPartsCompatible P}

/-- **Definition 9.20 below `t_max` from the subsequences, at fixed points and a fixed scale**
(the elementary form of the subsequence principle; R-L9A advisory A4): let points `x_n` converge
to `x_∞` within the correspondence (journal Definition 6.10) and let `r > 0`; if along a further
subsequence of every subsequence the points `x_{σ τ k}` are eventually regular, with unscathed
`P(x_{σ τ k}; r)` and `sup |Rm| ≤ r⁻²` there, and `liminf_k |B(x_{σ τ k}, r)| > 0`, then the
convergence is smooth at `x_∞`. The eventual clauses by `eventually_of_forall_subseq`, the
`volume` clause by `pos_liminf_of_forall_subseq`; below `t_max` (V-9: the domain of
Theorem 9.21 lies below `sup I^∞`) the terminal clauses are void. Part of S-L9's B7. -/
theorem isSmoothAt_of_forall_subseq_eventually {xInf : (P none).flow.SpaceTime}
    (hbelow : ¬ IsGreatest (I none) (xInf.time : ℝ)) (x : ∀ n : ℕ, (P (some n)).flow.SpaceTime)
    (hx : C.PointConvergesWithin (fun o => (extend xInf x o).time)
      (fun o => (extend xInf x o).point) J)
    {r : ℝ} (hr : 0 < r)
    (h : ∀ σ : ℕ → ℕ, StrictMono σ → ∃ τ : ℕ → ℕ, StrictMono τ ∧
      (∀ᶠ k in atTop, x (σ (τ k)) ∈ (P (some (σ (τ k)))).flow.regularPart ∧
        RegularUnscathed hI hIn hcompat (some (σ (τ k))) (x (σ (τ k))) r ∧
        RegularCurvatureBound hI hIn hcompat (some (σ (τ k))) (x (σ (τ k))) r) ∧
      0 < liminf (fun k => regularBallVolume hI hIn hcompat (some (σ (τ k))) (x (σ (τ k))) r)
        atTop) :
    IsSmoothAt C J hI hIn hcompat xInf :=
  ⟨{ scale := r
     scale_pos := hr
     point := x
     converges := hx
     regular := eventually_of_forall_subseq fun σ hσ =>
       let ⟨τ, hτ, hev, _⟩ := h σ hσ
       ⟨τ, hτ, hev.mono fun _ hk => hk.1⟩
     unscathed := eventually_of_forall_subseq fun σ hσ =>
       let ⟨τ, hτ, hev, _⟩ := h σ hσ
       ⟨τ, hτ, hev.mono fun _ hk => hk.2.1⟩
     curvature := eventually_of_forall_subseq fun σ hσ =>
       let ⟨τ, hτ, hev, _⟩ := h σ hσ
       ⟨τ, hτ, hev.mono fun _ hk => hk.2.2⟩
     volume := pos_liminf_of_forall_subseq fun σ hσ =>
       let ⟨τ, hτ, _, hvol⟩ := h σ hσ
       ⟨τ, hτ, hvol⟩
     terminal := fun ht => absurd ht hbelow }⟩

/-- **The subsequence principle for Definition 9.20 below `t_max`, at fixed points and a fixed
scale** (R-L9A advisory A4; Theorem 9.21, whose domain lies below `sup I^∞` by V-9; S-L9's
B7): the convergence is smooth at `x_∞` iff there are points `x_n` and a scale `r` such that
along a further subsequence `σ ∘ τ` of every subsequence `σ` there is a witness of
Definition 9.20 for the reindexed sequence with the scale `r` and the points `x_{σ τ k}`.
(⇐) the convergence of the points by `pointConvergesWithin_of_forall_subseq`, the rest by
`isSmoothAt_of_forall_subseq_eventually`; (⇒) with `τ = id`, the reindexed witness of
`isSmoothAt_comp_strictMono`. The points and the scale must not depend on `σ`: the `volume`
clause is not monotone in the scale. -/
theorem isSmoothAt_iff_forall_subseq {xInf : (P none).flow.SpaceTime}
    (hbelow : ¬ IsGreatest (I none) (xInf.time : ℝ)) :
    IsSmoothAt C J hI hIn hcompat xInf ↔
      ∃ (x : ∀ n : ℕ, (P (some n)).flow.SpaceTime) (r : ℝ),
        ∀ σ : ℕ → ℕ, StrictMono σ → ∃ τ : ℕ → ℕ, StrictMono τ ∧
          ∃ w : Witness (P := fun o => P (o.map (σ ∘ τ))) (C.reindex (Option.map (σ ∘ τ))) J
              (fun o => hI (o.map (σ ∘ τ))) (fun o => hIn (o.map (σ ∘ τ)))
              (fun o => hcompat (o.map (σ ∘ τ))) xInf,
            w.scale = r ∧ ∀ k, w.point k = x (σ (τ k)) := by
  constructor
  · rintro ⟨w⟩
    refine ⟨w.point, w.scale, fun σ hσ => ⟨id, strictMono_id, ?_⟩⟩
    have hστ : StrictMono (σ ∘ id) := hσ.comp strictMono_id
    have hκt := hστ.tendsto_atTop
    exact ⟨{ scale := w.scale
             scale_pos := w.scale_pos
             point := fun k => w.point (σ k)
             converges := (pointConvergesWithin_congr (extend_comp (σ ∘ id) xInf w.point) J).mp
               (w.converges.comp_strictMono hστ)
             regular := hκt.eventually w.regular
             unscathed := hκt.eventually w.unscathed
             curvature := hκt.eventually w.curvature
             volume := lt_of_lt_of_le w.volume hκt.liminf_le_liminf_comp
             terminal := fun ht => absurd ht hbelow }, rfl, fun _ => rfl⟩
  · rintro ⟨x, r, h⟩
    obtain ⟨τ₀, -, w₀, hw₀, -⟩ := h id strictMono_id
    have hr : 0 < r := hw₀ ▸ w₀.scale_pos
    have hpt : ∀ (σ τ : ℕ → ℕ) (w : Witness (P := fun o => P (o.map (σ ∘ τ)))
        (C.reindex (Option.map (σ ∘ τ))) J (fun o => hI (o.map (σ ∘ τ)))
        (fun o => hIn (o.map (σ ∘ τ))) (fun o => hcompat (o.map (σ ∘ τ))) xInf),
        (∀ k, w.point k = x (σ (τ k))) → w.point = fun k => x (σ (τ k)) := fun _ _ _ hw =>
      funext hw
    refine isSmoothAt_of_forall_subseq_eventually hbelow x
      (pointConvergesWithin_of_forall_subseq fun σ hσ => ?_) hr fun σ hσ => ?_
    · obtain ⟨τ, hτ, w, -, hw⟩ := h σ hσ
      refine ⟨τ, hτ, ?_⟩
      have hext : (fun o : Option ℕ => extend xInf x (o.map (σ ∘ τ))) =
          extend (P := fun o => P (o.map (σ ∘ τ))) xInf w.point := by
        rw [hpt σ τ w hw]
        exact extend_comp (σ ∘ τ) xInf x
      exact (pointConvergesWithin_congr hext J).mpr w.converges
    · obtain ⟨τ, hτ, w, hws, hw⟩ := h σ hσ
      have hwp := hpt σ τ w hw
      refine ⟨τ, hτ, ?_, ?_⟩
      · filter_upwards [w.regular, w.unscathed, w.curvature] with k h1 h2 h3
        rw [hwp] at h1 h2 h3
        rw [hws] at h2 h3
        exact ⟨h1, h2, h3⟩
      · have hv := w.volume
        rw [hwp, hws] at hv
        exact hv

/-- **The limit slice ball at a regular point has positive volume**: `|B(x, r)| > 0` in `R^o` for
`x ∈ R^o` and `r > 0` (`sliceVolume_sliceBall_pos`). At a point `z` of `R^∞` this is the floor,
independent of the subsequence and of the atlas member, from which R-L9A advisory A4(i) bounds the
`volume` clause of Definition 9.20 (S-L9's B7 toward Theorem 9.21, below `sup I^∞`, V-9); the
comparison of the stage balls with it is part of the chartwise geometry not proved here. -/
theorem regularBallVolume_pos {o : Option ℕ} {x : (P o).flow.SpaceTime}
    (hx : x ∈ (P o).flow.regularPart) {r : ℝ} (hr : 0 < r) :
    0 < regularBallVolume hI hIn hcompat o x r := by
  rw [regularBallVolume, dite_eq_left hx]
  exact sliceVolume_sliceBall_pos (regularSpacetime hI hIn hcompat o)
    (⟨x, hx⟩ : (P o).flow.regularPart) hr

end Smooth

/-! ## Approximating points of the full sequence -/

/-- **Journal Theorem 6.19 in the form of Definition 9.20's witness points**: in the setting of
Section 9.4, every point `z` of the limit is the limit within the correspondence (journal
Definition 6.10, retained set `J`) of points `x_n` of the full sequence, given any points `d_n` of
the source flows (used only at the finitely many indices whose time domain misses `t(z)`). The
source times are eventually `t(z)` itself (`ConvergesWithinOnCompacts` on `[t(z), t(z)]`). The
witness points of S-L9's B7 route to Theorem 9.21 (step 3 of the lane plan), whose domain lies
below `sup I^∞` (V-9). -/
theorem Setting.exists_pointConvergesWithin_extend {H : ℝ≥0} (hS : Setting P C J H)
    (z : (P none).flow.SpaceTime) (d : ∀ n : ℕ, (P (some n)).flow.SpaceTime) :
    ∃ x : ∀ n : ℕ, (P (some n)).flow.SpaceTime,
      C.PointConvergesWithin (fun o => (extend z x o).time) (fun o => (extend z x o).point) J := by
  classical
  have hzI : ((z.time : ℝ)) ∈ I none := (P none).subset z.time.2
  have hev : ∀ᶠ n in atTop, ((z.time : ℝ)) ∈ (P (some n)).times := by
    filter_upwards [(hS.converges _ _ (by rw [Icc_self]; exact singleton_subset_iff.2 hzI)).2.1]
      with n hn
    exact hS.fullyDefined (some n) (hn.1 ⟨le_rfl, le_rfl⟩)
  let t : Option ℕ → ℝ := fun o => o.elim (z.time : ℝ) fun n =>
    if (z.time : ℝ) ∈ (P (some n)).times then (z.time : ℝ) else ((d n).time : ℝ)
  have ht : ∀ o, t o ∈ (P o).times := fun o => by
    cases o with
    | none => exact z.time.2
    | some n =>
      by_cases h : ((z.time : ℝ)) ∈ (P (some n)).times
      · simp only [t, Option.elim, ite_eq_left h]
        exact h
      · simp only [t, Option.elim, ite_eq_right h]
        exact (d n).time.2
  have htlim : Tendsto (fun n => t (some n)) atTop (𝓝 (t none)) :=
    tendsto_const_nhds.congr' (hev.mono fun n hn => by simp [t, hn])
  obtain ⟨xs, hxs, hpt⟩ := hS.converges.exists_pointConvergesWithin t ht (hS.ordConnected none)
    hS.hConcentrated htlim z.point
  refine ⟨fun n => ⟨⟨t (some n), ht (some n)⟩, xs (some n)⟩, ?_⟩
  have hfam : (fun o => extend z (fun n => ⟨⟨t (some n), ht (some n)⟩, xs (some n)⟩) o) =
      fun o => (⟨⟨t o, ht o⟩, xs o⟩ : (P o).flow.SpaceTime) := by
    funext o
    cases o with
    | none =>
      change z = ⟨⟨t none, ht none⟩, xs none⟩
      rw [hxs]
      rfl
    | some n => rfl
  exact (pointConvergesWithin_congr hfam J).mpr hpt

/-! ## The uniform chart clause near `x_∞` -/

/-- **The uniform chart clause holds at every point near `x_∞`**: the neighbourhood `W` of
`UniformChartAt` at `x_∞` is a neighbourhood of every point of its interior, with the same
atlas members. S-L9's B7 toward `U ⊆ R*` (Definition 9.20) in Theorem 9.21, below `sup I^∞`
(V-9). -/
theorem UniformChartAt.eventually_nhds {xInf : (P none).flow.SpaceTime}
    (huni : UniformChartAt P C J xInf) : ∀ᶠ z in 𝓝 xInf, UniformChartAt P C J z := by
  obtain ⟨W, hW, hmem⟩ := huni
  filter_upwards [eventually_eventually_nhds.2 hW] with z hz
  exact ⟨W, hz, hmem⟩

/-- **All conjuncts of S-L9's `domain_of_uniform` except `U ⊆ R*`, given `x_∞ ∈ R^∞`**: if the
uniform chart clause holds at a regular point `x_∞`, there is an open `U ∋ x_∞` (natural topology)
with `U ⊆ R^∞`, every point of `U` below a time of `I^∞` (below `sup I^∞`, V-9), and the uniform
chart clause at every point of `U`. `U` is the part of a regular chart at `x_∞` over its relatively
interior times (`RegularChart.openTimes`), cut down to the interior of `W`. Theorem 9.21,
"`R*` is open and `R* ⊆ R^∞`", needs in addition `U ⊆ R*` (Definition 9.20 at every point of
`U`; not proved here). -/
theorem UniformChartAt.exists_isOpen_subset_regularPart {xInf : (P none).flow.SpaceTime}
    (huni : UniformChartAt P C J xInf) (hreg : xInf ∈ (P none).flow.regularPart) :
    ∃ U : Set (P none).flow.SpaceTime, IsOpen U ∧ xInf ∈ U ∧
      U ⊆ (P none).flow.regularPart ∧ (∀ z ∈ U, ∃ s ∈ I none, (z.time : ℝ) < s) ∧
      ∀ z ∈ U, UniformChartAt P C J z := by
  obtain ⟨φ, hφt, ⟨p, hp⟩⟩ := hreg
  obtain ⟨W, hW, hmem⟩ := huni
  let V : Set (φ.Carrier × φ.times) := {q | (q.2 : ℝ) ∈ φ.openTimes}
  have hVo : IsOpen V := by
    refine isOpen_iff_mem_nhds.2 fun q hq => ?_
    have h1 : φ.openTimes ∈ 𝓝[φ.times] (q.2 : ℝ) :=
      nhdsWithin_mono _ φ.times_subset (φ.openTimes_mem_nhdsWithin _ hq)
    have h2 : {s : φ.times | (s : ℝ) ∈ φ.openTimes} ∈ 𝓝 q.2 := by
      exact preimage_coe_mem_nhds_subtype.2 h1
    exact continuous_snd.continuousAt.preimage_mem_nhds h2
  refine ⟨φ.toSpaceTime '' V ∩ interior W,
    (φ.isOpenEmbedding_toSpaceTime.isOpenMap V hVo).inter isOpen_interior,
    ⟨⟨p, ⟨p.2.2, ?_⟩, hp⟩, mem_interior_iff_mem_nhds.2 hW⟩, ?_, ?_, ?_⟩
  · have ht : ((p.2 : ℝ)) = (xInf.time : ℝ) := by rw [← hp]; rfl
    rw [ht]
    exact hφt
  · rintro z ⟨⟨q, hq, rfl⟩, -⟩
    exact ⟨φ, hq.2, q, rfl⟩
  · rintro z ⟨-, hz⟩
    obtain ⟨ns, -, K, hWK, hK⟩ := hmem id strictMono_id
    exact hK z (hWK (interior_subset hz))
  · rintro z ⟨-, hz⟩
    exact ⟨W, mem_interior_iff_mem_nhds.1 hz, hmem⟩

/-! ## The setting excludes an initial time -/

/-- **In the setting of Section 9.4 no time domain `I^o` has a least element** (the intervals are
left-open, `Setting.leftOpen`). In particular the initial-time degeneracy of the chartwise
Theorem 9.21(c) at `min I^∞` (R-L9A advisories A1, A2; journal Remark 6.11) cannot occur, and the
second conjunct of R-L9A's domain `R₀` is automatic: points of `R*` (Definition 9.20) are only
bounded from above, by `sup I^∞` (V-9). Checked for S-L9's B7 (lane DOU). -/
theorem Setting.not_isLeast {H : ℝ≥0} (hS : Setting P C J H) (o : Option ℕ) (m : ℝ) :
    ¬ IsLeast (I o) m := fun hm =>
  let ⟨_, hs, hsm⟩ := hS.leftOpen o m hm.1
  (hm.2 hs).not_gt hsm

end Bamler.MetricFlow.SmoothConvergence
