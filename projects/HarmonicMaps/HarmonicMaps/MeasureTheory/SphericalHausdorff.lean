/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import Mathlib.MeasureTheory.Measure.Hausdorff
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

/-! # Literal spherical ball covers on metric spaces

The canonical metric-cover measure equals the limiting positive-radius
ball contents on every metric space. Approximate ball representations
replace uniqueness of radii; finite and empty covers include exponent zero.
The existing measure and content definitions are unchanged.

Source: Chow--Jiang--Naber, Chapter2, d:content and
rem:hausdorff:normalizations, working revision V198.
-/

open Set Metric Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace MeasureTheory

variable {X : Type*} [MetricSpace X]

/-- A fixed small-radius upper bound on balls gives a raw Hausdorff upper
bound. This is applied to covering contents, not to the limiting spherical
measure (which need not have finite mass on ambient balls). -/
private theorem le_mkMetric_of_ball_bound (k : ℕ) (μ : OuterMeasure X)
    {δ : ℝ} (hδ : 0 < δ)
    (hball : ∀ x : X, ∀ r : ℝ, 0 < r → r ≤ δ →
      μ (Metric.ball x r) ≤ ENNReal.ofReal r ^ k) :
    μ ≤ OuterMeasure.mkMetric (fun r => r ^ k) := by
  apply OuterMeasure.le_mkMetric (fun r => r ^ k) μ
    (ENNReal.ofReal (δ / 2)) (by positivity)
  intro S hS
  rcases S.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
  · simp only [measure_empty]
    exact bot_le
  have hfin : Metric.ediam S ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hS
  have hdiam : Metric.diam S < δ := by
    have hle : Metric.diam S ≤ δ / 2 :=
      ENNReal.toReal_le_of_le_ofReal (by positivity) hS
    linarith
  have hlim : Tendsto (fun r : ℝ => ENNReal.ofReal r ^ k)
      (𝓝[>] Metric.diam S) (𝓝 (Metric.ediam S ^ k)) := by
    have hh := ((ENNReal.continuous_pow k).comp ENNReal.continuous_ofReal).tendsto (Metric.diam S)
    simpa only [Function.comp_def, Metric.diam, ENNReal.ofReal_toReal hfin] using
      hh.mono_left nhdsWithin_le_nhds
  apply ge_of_tendsto hlim
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hdiam)] with r hr hrδ
  have hrpos : 0 < r := lt_of_le_of_lt Metric.diam_nonneg hr
  apply (μ.mono (show S ⊆ Metric.ball x r from ?_)).trans
    (hball x r hrpos hrδ.le)
  intro y hy
  exact (Metric.dist_le_diam_of_mem' hfin hy hx).trans_lt hr

private def openBallCost (k : ℕ) (S : Set X) : ℝ≥0∞ :=
  ⨅ (x : X) (r : ℝ) (_ : 0 < r) (_ : S = Metric.ball x r),
    ENNReal.ofReal r ^ k

private theorem openBallCost_ball_le (k : ℕ) (x : X) {r : ℝ} (hr : 0 < r) :
    openBallCost k (Metric.ball x r) ≤ ENNReal.ofReal r ^ k := by
  exact iInf_le_of_le x (iInf_le_of_le r (iInf_le_of_le hr (iInf_le _ rfl)))

private theorem ediam_ball_le_twice (x : X) {r δ : ℝ} (hrδ : r ≤ δ) :
    Metric.ediam (Metric.ball x r) ≤ ENNReal.ofReal (2 * δ) := by
  apply Metric.ediam_le_of_forall_dist_le
  intro y hy z hz
  have hh : dist y z < 2 * r := by
    calc
      dist y z ≤ dist y x + dist x z := dist_triangle _ _ _
      _ < r + r := add_lt_add (Metric.mem_ball.mp hy)
        (by simpa only [dist_comm] using Metric.mem_ball.mp hz)
      _ = 2 * r := (two_mul r).symm
  linarith

private theorem openBallCost_pre_le_raw (k : ℕ) {ρ : ℝ≥0∞} (hρ : 0 < ρ) :
    OuterMeasure.mkMetric'.pre (openBallCost (X := X) k) ρ ≤
      OuterMeasure.mkMetric (fun r => r ^ k) := by
  obtain ⟨δ, hδ, hδρ⟩ := ENNReal.exists_nnreal_pos_mul_lt
    (show (2 : ℝ≥0∞) ≠ ∞ by norm_num) hρ.ne'
  have hδpos : 0 < (δ : ℝ) := by exact_mod_cast hδ
  have hdiam : ENNReal.ofReal (2 * (δ : ℝ)) ≤ ρ := by
    rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
      ENNReal.ofReal_ofNat, ENNReal.ofReal_coe_nnreal]
    simpa only [mul_comm] using hδρ.le
  apply le_mkMetric_of_ball_bound k _ hδpos
  intro x r hr hrδ
  exact (OuterMeasure.mkMetric'.pre_le
    ((ediam_ball_le_twice x hrδ).trans hdiam)).trans
      (openBallCost_ball_le k x hr)

private theorem openBallCost_outer_le_raw (k : ℕ) :
    OuterMeasure.mkMetric' (openBallCost (X := X) k) ≤
      OuterMeasure.mkMetric (fun r => r ^ k) := by
  exact iSup_le fun ρ => iSup_le fun hρ => openBallCost_pre_le_raw k hρ

/-- The spherical covering measure without a normalization coefficient.
All generators are actual positive-radius open metric balls. -/
def Measure.sphericalHausdorffMeasure [MeasurableSpace X] [BorelSpace X]
    (k : ℕ) : Measure X :=
  Measure.mkMetric' (openBallCost k)

/-- One-sided domination is enough for the book's mass and beta upper bounds.
No exact scalar equality with the raw diameter-based measure is asserted. -/
theorem Measure.sphericalHausdorffMeasure_le_hausdorffMeasure
    [MeasurableSpace X] [BorelSpace X] (k : ℕ) :
    (Measure.sphericalHausdorffMeasure k : Measure X) ≤ Measure.hausdorffMeasure (k : ℝ) := by
  rw [← Measure.toOuterMeasure_le]
  simpa only [Measure.sphericalHausdorffMeasure, Measure.mkMetric'_toOuterMeasure,
    Measure.hausdorffMeasure, Measure.mkMetric_toOuterMeasure,
    OuterMeasure.trim_mkMetric, ENNReal.rpow_natCast] using
      OuterMeasure.trim_mono (openBallCost_outer_le_raw (X := X) k)


/-- Literal countable open-ball covering content, without a normalization
coefficient. A subset of ℕ indexes each family, so finite and empty covers
are allowed without padding by balls of positive cost when k=0. -/
def Measure.sphericalHausdorffContent (k : ℕ) (δ : ℝ) (S : Set X) : ℝ≥0∞ :=
  ⨅ (I : Set ℕ) (x : I → X) (r : I → ℝ) (_ : ∀ i, 0 < r i)
    (_ : ∀ i, r i ≤ δ) (_ : S ⊆ ⋃ i, Metric.ball (x i) (r i)),
      ∑' i, ENNReal.ofReal (r i) ^ k

/-- Every actual countable positive-radius ball cover bounds spherical
content by the sum of its radius powers, including finite and empty covers. -/
theorem Measure.sphericalHausdorffContent_le_tsum_of_ball_cover
    {X ι : Type*} [MetricSpace X] [Countable ι]
    (k : ℕ) (δ : ℝ) (S : Set X) (x : ι → X) (r : ι → ℝ)
    (hr : ∀ i, 0 < r i) (hrδ : ∀ i, r i ≤ δ)
    (hcover : S ⊆ ⋃ i, ball (x i) (r i)) :
    Measure.sphericalHausdorffContent k δ S ≤ ∑' i, ENNReal.ofReal (r i) ^ k := by
  classical
  let : Encodable ι := Encodable.ofCountable ι
  let e := Encodable.equivRangeEncode ι
  have hc : S ⊆ ⋃ j : Set.range (@Encodable.encode ι _),
      ball (x (e.symm j)) (r (e.symm j)) := by
    intro z hz
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hcover hz)
    exact mem_iUnion.mpr ⟨e i, by simpa using hi⟩
  calc
    Measure.sphericalHausdorffContent k δ S ≤
        ∑' j : Set.range (@Encodable.encode ι _), ENNReal.ofReal (r (e.symm j)) ^ k :=
      iInf_le_of_le _ (iInf_le_of_le _ (iInf_le_of_le _
        (iInf_le_of_le (fun j => hr (e.symm j))
          (iInf_le_of_le (fun j => hrδ (e.symm j)) (iInf_le _ hc)))))
    _ = ∑' i, ENNReal.ofReal (r i) ^ k :=
      e.symm.tsum_eq (fun i => ENNReal.ofReal (r i) ^ k)

private def radiusBallCost (k : ℕ) (δ : ℝ) (S : Set X) : ℝ≥0∞ :=
  ⨅ (x : X) (r : ℝ) (_ : 0 < r) (_ : r ≤ δ) (_ : S = Metric.ball x r),
    ENNReal.ofReal r ^ k

private theorem radiusBallCost_ball_le (k : ℕ) (x : X) {r δ : ℝ}
    (hr : 0 < r) (hrδ : r ≤ δ) :
    radiusBallCost k δ (Metric.ball x r) ≤ ENNReal.ofReal r ^ k := by
  exact iInf_le_of_le x (iInf_le_of_le r
    (iInf_le_of_le hr (iInf_le_of_le hrδ (iInf_le _ rfl))))

/-- Approximate each nonempty member of a countable set cover by a ball
representation. Empty members are discarded, also when the exponent is zero. -/
private theorem sphericalContent_eq_boundedBy (k : ℕ) (δ : ℝ) (S : Set X) :
    Measure.sphericalHausdorffContent k δ S =
      OuterMeasure.boundedBy (radiusBallCost k δ) S := by
  classical
  refine le_antisymm ?_ ?_
  · rw [OuterMeasure.boundedBy_apply]
    refine le_iInf fun t => le_iInf fun hcover => ?_
    apply ENNReal.le_of_forall_pos_le_add
    intro ε hε hsum
    let I : Set ℕ := {n | (t n).Nonempty}
    let w : ℕ → ℝ≥0∞ := fun n => ⨆ _ : (t n).Nonempty, radiusBallCost k δ (t n)
    have hcost_le (i : I) : radiusBallCost k δ (t i) ≤ ∑' n, w n := by
      calc
        radiusBallCost k δ (t i) = w i := by
          dsimp only [w]
          rw [iSup_pos (show (t i).Nonempty from i.property)]
        _ ≤ ∑' n, w n := ENNReal.le_tsum (f := w) i.val
    obtain ⟨e, he, hesum⟩ := ENNReal.exists_pos_sum_of_countable'
      (ENNReal.coe_pos.mpr hε).ne' I
    have hrepr : ∀ i : I, ∃ x : X, ∃ r : ℝ,
        0 < r ∧ r ≤ δ ∧ t i = ball x r ∧
          ENNReal.ofReal r ^ k < radiusBallCost k δ (t i) + e i := by
      intro i
      have hfinite : radiusBallCost k δ (t i) ≠ ∞ :=
        ne_of_lt ((hcost_le i).trans_lt hsum)
      have hlt := ENNReal.lt_add_right hfinite (he i).ne'
      unfold radiusBallCost at hlt
      obtain ⟨x, hx⟩ := iInf_lt_iff.mp hlt
      obtain ⟨r, hr⟩ := iInf_lt_iff.mp hx
      obtain ⟨hrpos, hr'⟩ := iInf_lt_iff.mp hr
      obtain ⟨hrδ, hr''⟩ := iInf_lt_iff.mp hr'
      obtain ⟨heq, hcost⟩ := iInf_lt_iff.mp hr''
      exact ⟨x, r, hrpos, hrδ, heq, hcost⟩
    choose x r hr hrδ heq hcost using hrepr
    have hcover' : S ⊆ ⋃ i : I, ball (x i) (r i) := by
      intro z hz
      obtain ⟨n, hn⟩ := mem_iUnion.mp (hcover hz)
      refine mem_iUnion.mpr ⟨⟨n, ⟨z, hn⟩⟩, ?_⟩
      rwa [← heq ⟨n, ⟨z, hn⟩⟩]
    have hsumcost : (∑' i : I, radiusBallCost k δ (t i)) ≤ ∑' n, w n := by
      calc
        (∑' i : I, radiusBallCost k δ (t i)) = ∑' i : I, w i := by
          apply tsum_congr
          intro i
          dsimp only [w]
          rw [iSup_pos (show (t i).Nonempty from i.property)]
        _ ≤ ∑' n, w n := ENNReal.tsum_comp_le_tsum_of_injective
          (show Function.Injective (Subtype.val : I → ℕ) from Subtype.coe_injective) w
    calc
      Measure.sphericalHausdorffContent k δ S ≤ ∑' i : I, ENNReal.ofReal (r i) ^ k :=
        Measure.sphericalHausdorffContent_le_tsum_of_ball_cover k δ S x r hr hrδ hcover'
      _ ≤ ∑' i : I, (radiusBallCost k δ (t i) + e i) :=
        ENNReal.tsum_le_tsum fun i => (hcost i).le
      _ = (∑' i : I, radiusBallCost k δ (t i)) + ∑' i : I, e i := ENNReal.tsum_add
      _ ≤ (∑' n, w n) + (ε : ℝ≥0∞) := add_le_add hsumcost hesum.le
  · unfold Measure.sphericalHausdorffContent
    refine le_iInf fun I => le_iInf fun x => le_iInf fun r =>
      le_iInf fun hr => le_iInf fun hrδ => le_iInf fun hcover => ?_
    calc
      OuterMeasure.boundedBy (radiusBallCost k δ) S ≤
          OuterMeasure.boundedBy (radiusBallCost k δ) (⋃ i, ball (x i) (r i)) :=
        (OuterMeasure.boundedBy (radiusBallCost k δ)).mono hcover
      _ ≤ ∑' i, OuterMeasure.boundedBy (radiusBallCost k δ) (ball (x i) (r i)) :=
        measure_iUnion_le _
      _ ≤ ∑' i, ENNReal.ofReal (r i) ^ k := by
        apply ENNReal.tsum_le_tsum
        intro i
        exact (OuterMeasure.boundedBy_le _).trans
          (radiusBallCost_ball_le k (x i) (hr i) (hrδ i))

/-- Small-diameter ball generators admit a radius cutoff without increasing
their cost. A too-large representing radius is reduced at the same center. -/
private theorem radiusContent_le_pre (k : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    OuterMeasure.boundedBy (radiusBallCost (X := X) k δ) ≤
      OuterMeasure.mkMetric'.pre
        (fun A => ⨅ (x : X) (r : ℝ) (_ : 0 < r) (_ : A = ball x r),
          ENNReal.ofReal r ^ k) (ENNReal.ofReal (δ / 2)) := by
  apply OuterMeasure.mkMetric'.le_pre.mpr
  intro A hdiam
  refine le_iInf fun x => le_iInf fun r => le_iInf fun hr => le_iInf fun hA => ?_
  subst A
  by_cases hrδ : r ≤ δ
  · exact (OuterMeasure.boundedBy_le _).trans (radiusBallCost_ball_le k x hr hrδ)
  have hfin : Metric.ediam (ball x r) ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hdiam
  have hdiamreal : Metric.diam (ball x r) ≤ δ / 2 :=
    ENNReal.toReal_le_of_le_ofReal (by positivity) hdiam
  have hsub : ball x r ⊆ ball x δ := by
    intro y hy
    exact (Metric.dist_le_diam_of_mem' hfin hy (mem_ball_self hr)).trans_lt
      (lt_of_le_of_lt hdiamreal (by linarith))
  calc
    OuterMeasure.boundedBy (radiusBallCost k δ) (ball x r) ≤
        OuterMeasure.boundedBy (radiusBallCost k δ) (ball x δ) :=
      (OuterMeasure.boundedBy (radiusBallCost k δ)).mono hsub
    _ ≤ ENNReal.ofReal δ ^ k :=
      (OuterMeasure.boundedBy_le _).trans (radiusBallCost_ball_le k x hδ le_rfl)
    _ ≤ ENNReal.ofReal r ^ k :=
      pow_le_pow_left₀ (by positivity) (ENNReal.ofReal_le_ofReal (not_le.mp hrδ).le) k

/-- The canonical spherical measure is bounded by its limiting literal contents. -/
private theorem spherical_measure_le_iSup_content
    [MeasurableSpace X] [BorelSpace X] (k : ℕ) (S : Set X) :
    Measure.sphericalHausdorffMeasure k S ≤
      ⨆ (δ : ℝ) (_ : 0 < δ), Measure.sphericalHausdorffContent k δ S := by
  let c : Set X → ℝ≥0∞ := fun A =>
    ⨅ (x : X) (r : ℝ) (_ : 0 < r) (_ : A = ball x r), ENNReal.ofReal r ^ k
  change (OuterMeasure.mkMetric' c).trim S ≤ _
  rw [OuterMeasure.mkMetric'.eq_iSup_nat, OuterMeasure.trim_iSup]
  simp only [OuterMeasure.iSup_apply]
  refine iSup_le fun n => ?_
  have hn : 0 < (n : ℝ≥0∞)⁻¹ := ENNReal.inv_pos.mpr (by simp)
  obtain ⟨δ, hδ, hδn⟩ := ENNReal.exists_nnreal_pos_mul_lt
    (show (2 : ℝ≥0∞) ≠ ∞ by norm_num) hn.ne'
  have hδpos : 0 < (δ : ℝ) := by exact_mod_cast hδ
  have hdiam : ENNReal.ofReal (2 * (δ : ℝ)) ≤ (n : ℝ≥0∞)⁻¹ := by
    rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
      ENNReal.ofReal_ofNat, ENNReal.ofReal_coe_nnreal]
    simpa only [mul_comm] using hδn.le
  let ν := (OuterMeasure.mkMetric'.pre c (n : ℝ≥0∞)⁻¹).trim
  have hpre : ν S ≤ Measure.sphericalHausdorffContent k (δ : ℝ) S := by
    unfold Measure.sphericalHausdorffContent
    refine le_iInf fun I => le_iInf fun x => le_iInf fun r =>
      le_iInf fun hr => le_iInf fun hrδ => le_iInf fun hcover => ?_
    calc
      ν S ≤ ν (⋃ i, ball (x i) (r i)) := ν.mono hcover
      _ ≤ ∑' i, ν (ball (x i) (r i)) := measure_iUnion_le _
      _ ≤ ∑' i, ENNReal.ofReal (r i) ^ k := by
        apply ENNReal.tsum_le_tsum
        intro i
        have hd : Metric.ediam (ball (x i) (r i)) ≤
            ENNReal.ofReal (2 * (δ : ℝ)) := by
          apply Metric.ediam_le_of_forall_dist_le
          intro y hy z hz
          have hy' : dist y (x i) < r i := hy
          have hz' : dist (x i) z < r i := by
            simpa only [Metric.mem_ball, dist_comm] using hz
          have htri := dist_triangle y (x i) z
          have hrad := hrδ i
          linarith
        change (OuterMeasure.mkMetric'.pre c (n : ℝ≥0∞)⁻¹).trim
          (ball (x i) (r i)) ≤ _
        rw [OuterMeasure.trim_eq _ measurableSet_ball]
        apply (OuterMeasure.mkMetric'.pre_le (hd.trans hdiam)).trans
        dsimp only [c]
        exact iInf_le_of_le (x i) (iInf_le_of_le (r i)
          (iInf_le_of_le (hr i) (iInf_le _ rfl)))
  exact hpre.trans (le_iSup_of_le (δ : ℝ) (le_iSup_of_le hδpos le_rfl))

/-- Exact literal positive-radius ball-cover semantics of the canonical
spherical measure on every metric Borel space and every subset. -/
theorem Measure.sphericalHausdorffMeasure_apply
    [MeasurableSpace X] [BorelSpace X] (k : ℕ) (S : Set X) :
    Measure.sphericalHausdorffMeasure k S =
      ⨆ (δ : ℝ) (_ : 0 < δ), Measure.sphericalHausdorffContent k δ S := by
  refine le_antisymm (spherical_measure_le_iSup_content k S) ?_
  refine iSup_le fun δ => iSup_le fun hδ => ?_
  rw [sphericalContent_eq_boundedBy]
  let c : Set X → ℝ≥0∞ := fun A =>
    ⨅ (x : X) (r : ℝ) (_ : 0 < r) (_ : A = ball x r), ENNReal.ofReal r ^ k
  change OuterMeasure.boundedBy (radiusBallCost k δ) S ≤
    (OuterMeasure.mkMetric' c).trim S
  apply (radiusContent_le_pre k hδ S).trans
  apply le_trans ?_ (OuterMeasure.le_trim _ S)
  simp only [OuterMeasure.mkMetric', OuterMeasure.iSup_apply]
  exact le_iSup_of_le (ENNReal.ofReal (δ / 2))
    (le_iSup_of_le (by positivity : 0 < ENNReal.ofReal (δ / 2)) le_rfl)

/-- Multiplying by any finite positive normalization coefficient gives the
literal weighted ball-cover definition used by the book. No exact equality
with a constant multiple of raw Hausdorff measure is asserted. -/
theorem Measure.smul_sphericalHausdorffMeasure_apply
    [MeasurableSpace X] [BorelSpace X] (k : ℕ) {c : ℝ≥0∞}
    (hc₀ : c ≠ 0) (hc_top : c ≠ ∞) (S : Set X) :
    (c • Measure.sphericalHausdorffMeasure k) S =
      ⨆ (δ : ℝ) (_ : 0 < δ),
        ⨅ (I : Set ℕ) (x : I → X) (r : I → ℝ) (_ : ∀ i, 0 < r i)
          (_ : ∀ i, r i ≤ δ) (_ : S ⊆ ⋃ i, Metric.ball (x i) (r i)),
            ∑' i, c * ENNReal.ofReal (r i) ^ k := by
  rw [Measure.smul_apply, smul_eq_mul, Measure.sphericalHausdorffMeasure_apply]
  simp only [Measure.sphericalHausdorffContent, ENNReal.mul_iSup,
    ENNReal.mul_iInf_of_ne hc₀ hc_top, ENNReal.tsum_mul_left]

end MeasureTheory


namespace MeasureTheory
variable {X : Type*} [MetricSpace X]

private theorem mkMetric'_le_smul_of_cost_le
    {m₁ m₂ : Set X → ℝ≥0∞} {C : ℝ≥0∞} (hCt : C ≠ ∞) (hC0 : C ≠ 0)
    (hcost : ∀ S, m₁ S ≤ C * m₂ S) :
    OuterMeasure.mkMetric' m₁ ≤ C • OuterMeasure.mkMetric' m₂ := by
  simp only [OuterMeasure.mkMetric', OuterMeasure.smul_iSup]
  refine iSup_le fun ρ => iSup_le fun hρ => ?_
  apply le_trans ?_ (le_iSup_of_le ρ (le_iSup_of_le hρ le_rfl))
  change OuterMeasure.mkMetric'.pre m₁ ρ ≤ C • OuterMeasure.mkMetric'.pre m₂ ρ
  unfold OuterMeasure.mkMetric'.pre
  rw [OuterMeasure.smul_boundedBy hCt]
  apply OuterMeasure.le_boundedBy.mpr
  intro S
  apply (OuterMeasure.boundedBy_le S).trans
  simp only [Pi.smul_apply, smul_eq_mul, extend, iInf_eq_if]
  split_ifs with hdiam
  · exact hcost S
  · simp [hC0]

/-- Every metric ball has diameter at most twice its radius; consequently
raw diameter Hausdorff measure is at most `2^k` times the actual spherical
radius-cover measure. No dimension or nontriviality premise is needed. -/
theorem Measure.hausdorffMeasure_le_two_pow_sphericalHausdorffMeasure
    [MeasurableSpace X] [BorelSpace X] (k : ℕ) :
    (Measure.hausdorffMeasure (k : ℝ) : Measure X) ≤
      (2 : ℝ≥0∞) ^ k • Measure.sphericalHausdorffMeasure k := by
  have hcost (S : Set X) : Metric.ediam S ^ k ≤
      (2 : ℝ≥0∞) ^ k * openBallCost k S := by
    simp only [openBallCost, ENNReal.mul_iInf_of_ne (by positivity : (2 : ℝ≥0∞) ^ k ≠ 0)
      (by finiteness : (2 : ℝ≥0∞) ^ k ≠ ∞)]
    refine le_iInf fun x => le_iInf fun r => le_iInf fun hr => le_iInf fun hS => ?_
    subst S
    have hd := ediam_ball_le_twice x (le_refl r)
    have hp := pow_le_pow_left₀ (by positivity : (0 : ℝ≥0∞) ≤ Metric.ediam (ball x r)) hd k
    simpa only [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
      ENNReal.ofReal_ofNat, mul_pow] using hp
  have ho : (OuterMeasure.mkMetric (fun r => r ^ k) : OuterMeasure X) ≤
      (2 : ℝ≥0∞) ^ k • OuterMeasure.mkMetric' (openBallCost k) :=
    mkMetric'_le_smul_of_cost_le
    (by finiteness : (2 : ℝ≥0∞) ^ k ≠ ∞)
    (by positivity : (2 : ℝ≥0∞) ^ k ≠ 0) hcost
  rw [← Measure.toOuterMeasure_le]
  simpa only [Measure.hausdorffMeasure, Measure.sphericalHausdorffMeasure,
    Measure.mkMetric_toOuterMeasure, Measure.mkMetric'_toOuterMeasure,
    Measure.smul_toOuterMeasure, OuterMeasure.trim_smul, OuterMeasure.trim_mkMetric,
    ENNReal.rpow_natCast] using OuterMeasure.trim_mono ho

/-- The two actual covering measures have precisely the same null sets. -/
theorem Measure.sphericalHausdorffMeasure_null_iff
    [MeasurableSpace X] [BorelSpace X] (k : ℕ) (S : Set X) :
    (Measure.sphericalHausdorffMeasure k : Measure X) S = 0 ↔
      Measure.hausdorffMeasure (k : ℝ) S = 0 := by
  constructor
  · intro h
    apply le_antisymm _ zero_le
    have hh := Measure.hausdorffMeasure_le_two_pow_sphericalHausdorffMeasure
      (X := X) k S
    simpa only [Measure.smul_apply, smul_eq_mul, h, mul_zero] using hh
  · intro h
    apply le_antisymm _ zero_le
    simpa only [h] using Measure.sphericalHausdorffMeasure_le_hausdorffMeasure
      (X := X) k S



end MeasureTheory
end
