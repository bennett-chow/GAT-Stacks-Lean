/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.ChartRealizationProof
import RicciFlow.Bamler.MetricFlow.Lemma923ChartCarrier
import RicciFlow.Bamler.Spacetime.OpenParabolic
import RicciFlow.Geometry.Flow.RicciFlow.LocalFlowLimitMovingStage
import RicciFlow.Geometry.RicciFlowTimeShift
import DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Norm.ReferenceChange
import DifferentialGeometry.Geometry.Metric.Convergence.Time.Lipschitz

/-!
# The parabolic stage of Theorem 9.24

Bamler, *Compactness theory of the space of super Ricci flows*, proof of Theorem 9.24
(`Thm_conv_parab_nbhd`), TeX l.6240–6242: Hamilton's limit `P′` of the flow boxes over the slice
balls `B(x_i, D)`, the maps `ψ′_i`, and (in `ParabolicStageDensity`) the density limit `v′`. Lane
B1R, planned by scout S-924B (the project notes, §2 "B1R", parts B1.1–B1.4).

## Main definitions

- `ParabolicStage`: one stage of `P′` along a subsequence (the structure of S-924B's probe, Part 3,
  kept verbatim; field docstrings added).
- `RegularChart.openFlowBox`: the flow-box regular chart over `B(x, D)` with the times
  `(t - T⁻, t + T⁺) ∩ I` of an unscathed `P°(x; D, -T⁻, T⁺)`.
- `ParabolicStage.ofLocalFlowLimit` (B1.3): the stage built from a `LocalFlowLimit` of the
  time-shifted flow-box flows.

## Main results

- `LocalFlowLimit.eventually_metricDerivNormSupOn_pullback_limit_lt`: convergence of the
  pulled-back metrics measured in the moving limit metric (risk R2 of S-924B).
- The `RegularChart.openFlowBox` API: distances from the centre, relatively compact balls, chart
  points in `P°`, the capture of `B(x, ρ)`, and the volume comparison.

## Labels

`ParabolicStage`, `RegularChart.openFlowBox` and `ParabolicStage.ofLocalFlowLimit` are **D**;
everything else is **P** from the stated hypotheses. No C, no K.
-/

open Set Filter MeasureTheory Topology
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open RicciFlow.Analysis.Heat.SmoothKernel
open scoped Manifold ContDiff ENNReal NNReal

noncomputable section

universe u v w

/-! ### The metric estimate in the moving limit metric (risk R2) -/

namespace RicciFlow.Geometry.LocalFlowLimitAdapter

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : ℕ → Type u} [∀ i, TopologicalSpace (M i)]
  [∀ i, ChartedSpace E (M i)] [∀ i, IsManifold 𝓘(ℝ, E) ∞ (M i)]
  [∀ i, T2Space (M i)]
  {g : ∀ i, ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) (M i)} {y : ∀ i, M i} {s t : ℝ}
  {hst : s < t} {r R : ℝ}

/-- **The pulled-back metrics converge to the limit flow in the moving limit metric**, uniformly on
a compact window `[a, b]` inside the open convergence window `((s + t)/2, t)` (Theorem 9.24,
TeX l.6240; risk R2 of S-924B: the background metric of the `C^m` norms is the limit metric at the
same time, as in F0's metric convergence, instead of `L.metric`). Proved at each `σ₀` jointly in
`(σ, k) → (σ₀, ∞)` from the moving-stage lemma, the continuity of the limit flow in time and
DifferentialGeometry's reference change with base `L.limit σ₀`, then made uniform by compactness
of `[a, b]` (the time-offset-free form of A0d's estimate in `ConvergenceChartAdapter`). -/
theorem LocalFlowLimit.eventually_metricDerivNormSupOn_pullback_limit_lt
    (L : LocalFlowLimit g y hst r R) {a b : ℝ} (hab : Icc a b ⊆ Ioo ((s + t) / 2) t)
    {K : Set L.domain} (hK : IsCompact K) (m : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k in atTop, ∀ σ ∈ Icc a b,
      metricDerivNormSupOn K m (L.pullback k σ) (L.limit σ) (L.limit σ) < ε := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  have : LocallyCompactSpace L.domain := Manifold.locallyCompact_of_finiteDimensional 𝓘(ℝ, E)
  obtain ⟨K', hK', hKK'⟩ := exists_compact_superset hK
  obtain ⟨δ, hδ, hδ1, hδdim, hδε⟩ :=
    exists_metric_reference_change_delta (E := E) m (half_pos hε)
  set gRef := L.metric.restrictOpen L.domain
  have key : ∀ σ₀ ∈ Icc a b, {z : ℝ × ℕ | ∀ x ∈ K, ∀ q ≤ m,
      metricDerivNorm q (L.pullback z.2 z.1) (L.limit z.1) (L.limit z.1) x ≤ ε / 2} ∈
        𝓝 σ₀ ×ˢ atTop := by
    intro σ₀ hσ₀'
    have hσ₀ := hab hσ₀'
    set g₀ := L.limit σ₀
    obtain ⟨D₀, hD₀, hbound⟩ := exists_metric_deriv_norm_reference_bound hK' gRef g₀ m
    set δ' : ℝ := δ / ((D₀ + 1) * (m + 1)) with hδ'def
    have hD₀1 : 0 < D₀ + 1 := by linarith
    have hδ' : 0 < δ' := div_pos hδ (mul_pos hD₀1 (by positivity))
    -- reference change at the fixed base `g₀`
    have hconv : ∀ G : SmoothRiemannianMetric 𝓘(ℝ, E) L.domain,
        metricDerivNormSupOn K' m G g₀ gRef < δ' →
          ∀ z ∈ interior K', ∀ q ≤ m, metricDerivNorm q G g₀ g₀ z ≤ δ := by
      intro G hG z hz q hq
      have hz' : z ∈ K' := interior_subset hz
      have hsum : ∑ j ∈ Finset.range (m + 1), metricDerivNorm j G g₀ gRef z ≤ (m + 1) * δ' :=
        calc ∑ j ∈ Finset.range (m + 1), metricDerivNorm j G g₀ gRef z
            ≤ ∑ _j ∈ Finset.range (m + 1), δ' := Finset.sum_le_sum fun j hj =>
              (derivNorm_le_sup hK' (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)) G g₀ gRef
                hz').trans hG.le
          _ = (m + 1) * δ' := by simp
      have e : (D₀ + 1) * ((m + 1) * δ') = δ := by
        rw [← mul_assoc, hδ'def]
        exact mul_div_cancel₀ δ (mul_ne_zero hD₀1.ne' (by positivity))
      calc metricDerivNorm q G g₀ g₀ z
          ≤ D₀ * ∑ j ∈ Finset.range (m + 1), metricDerivNorm j G g₀ gRef z :=
            hbound G g₀ q hq z hz'
        _ ≤ D₀ * ((m + 1) * δ') := mul_le_mul_of_nonneg_left hsum hD₀
        _ ≤ (D₀ + 1) * ((m + 1) * δ') :=
            mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg (by positivity) hδ'.le)
        _ = δ := e
    -- the stage metrics and the limit metrics, both close to `g₀`
    have hA := L.eventually_metricDerivNormSupOn_pullback_lt hσ₀ hK' m hδ'
    set c : ℝ := ((s + t) / 2 + σ₀) / 2 with hc
    have hac : (s + t) / 2 < c := by linarith [hσ₀.1]
    have hcσ : c < σ₀ := by linarith [hσ₀.1]
    obtain ⟨δ₁, hδ₁, hδ₁'⟩ := L.exists_limit_dist_lt hac (hcσ.trans hσ₀.2) hK' m hδ'
    set ρ : ℝ := min δ₁ (min (σ₀ - c) (t - σ₀))
    have hρ0 : 0 < ρ := lt_min hδ₁ (lt_min (by linarith) (by linarith [hσ₀.2]))
    have hInf : ∀ᶠ w in 𝓝 σ₀, metricDerivNormSupOn K' m (L.limit w) g₀ gRef < δ' := by
      filter_upwards [Metric.ball_mem_nhds σ₀ hρ0] with w hw
      rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hw
      obtain ⟨hw1, hw2⟩ := hw
      have hρ₁ : ρ ≤ δ₁ := min_le_left _ _
      have hρ₂ : ρ ≤ σ₀ - c := (min_le_right _ _).trans (min_le_left _ _)
      have hρ₃ : ρ ≤ t - σ₀ := (min_le_right _ _).trans (min_le_right _ _)
      refine hδ₁' _ ⟨by linarith, by linarith⟩ _ ⟨hcσ.le, hσ₀.2.le⟩ ?_
      rw [abs_lt]
      constructor <;> linarith
    filter_upwards [hA, tendsto_fst.eventually hInf] with z hzA hzI x hx q hq
    exact metric_deriv_norm_reference_change_le isOpen_interior _ (L.limit z.1) g₀ m
      hδ.le hδ1.le hδdim hδε (fun y hy q hq => hconv _ hzA y hy q hq)
      (fun y hy q hq => hconv _ hzI y hy q hq) x (hKK' hx) q hq
  obtain ⟨U, hU, V, hV, hUV⟩ := mem_prod_iff.1 (isCompact_Icc.mem_nhdsSet_prod_of_forall key)
  filter_upwards [hV] with k hk σ hσ
  exact (metricDerivNormSupOn_le_of_forall K m _ _ _ (ε / 2) (half_pos hε).le
    fun q hq x hx => hUV (Set.mk_mem_prod (subset_of_mem_nhdsSet hU hσ) hk) x hx q hq).trans_lt
    (half_lt_self hε)

end RicciFlow.Geometry.LocalFlowLimitAdapter

/-! ### The open flow box -/

namespace Bamler.MetricFlow

open RicciFlow.Geometry

attribute [local instance] borelOf

namespace SliceManifold

variable {I : Set ℝ} {F : MetricFlow.{u} I} {n : ℕ}
  (hI : I.OrdConnected) (hIn : I.Nontrivial)
  (hcompat : ∀ φ ψ : F.RegularChart, φ.toRegularPartChart.Compatible ψ.toRegularPartChart)

/-- **Relatively compact restricted balls in the open form** (Theorem 9.24, TeX l.6240; S-924B's
missing piece for IC-95's `hcpt`): if `P°(x; A, -T⁻, T⁺)` is unscathed and `a < A`, the ball of
radius `a` about the centre for the restricted slice metric on `U = sliceBallOpens n x A` has
compact closure. The proof of `isCompact_closure_riemannianBallOf_restrictOpen_sliceBallOpens`,
which only uses the relative compactness clause, here `IsOpenUnscathed.isCompact_closure_of_lt`. -/
theorem isCompact_closure_riemannianBallOf_restrictOpen_sliceBallOpens_of_isOpenUnscathed
    {x : F.regularPart} {x₀ : SliceManifold F ((x : F.SpaceTime).time : ℝ) n}
    (hx₀ : (x₀ : F.regularPart) = x) {A Tm Tp : ℝ}
    (h : (F.regularPartSpacetime hI hIn hcompat).IsOpenUnscathed x A Tm Tp)
    (p : sliceBallOpens hI hIn hcompat n x A)
    (hp : (p : SliceManifold F ((x : F.SpaceTime).time : ℝ) n) = x₀) {a : ℝ} (ha : a < A) :
    IsCompact (closure (riemannianBallOf ((metric F ((x : F.SpaceTime).time : ℝ) n).restrictOpen
      (sliceBallOpens hI hIn hcompat n x A)) p a)) := by
  obtain ⟨hK, hKA⟩ := h.isCompact_closure_of_lt ha
  have hι := isOpenEmbedding_toSpacetimeSlice (F := F) (t := ((x : F.SpaceTime).time : ℝ))
    (n := n) hI hIn hcompat
  have hKr : closure (((↑) : (F.regularPartSpacetime hI hIn hcompat).slice
      ((F.regularPartSpacetime hI hIn hcompat).time x) → F.regularPart) ⁻¹'
        (F.regularPartSpacetime hI hIn hcompat).sliceBall x a) ⊆
      range (toSpacetimeSlice (F := F) (t := ((x : F.SpaceTime).time : ℝ)) (n := n) hI hIn
        hcompat) := by
    intro y hy
    have hfin : (F.regularPartSpacetime hI hIn hcompat).sliceEDist ((x : F.SpaceTime).time : ℝ)
        (x₀ : F.regularPart) y < ⊤ := by
      rw [hx₀]
      exact (hKA hy).2.trans ENNReal.ofReal_lt_top
    obtain ⟨w, hw⟩ := exists_val_eq_of_sliceEDist_lt_top hI hIn hcompat x₀ hfin
    exact ⟨w, Subtype.ext hw⟩
  have hK' := hι.isInducing.isCompact_preimage' hK hKr
  have hKU : ∀ w ∈ toSpacetimeSlice hI hIn hcompat ⁻¹' closure (((↑) :
      (F.regularPartSpacetime hI hIn hcompat).slice
        ((F.regularPartSpacetime hI hIn hcompat).time x) → F.regularPart) ⁻¹'
          (F.regularPartSpacetime hI hIn hcompat).sliceBall x a),
      w ∈ sliceBallOpens hI hIn hcompat n x A := fun w hw => hKA hw
  have hK'' := (IsInducing.subtypeVal (t := (sliceBallOpens hI hIn hcompat n x A :
    Set (SliceManifold F ((x : F.SpaceTime).time : ℝ) n)))).isCompact_preimage' hK'
      fun w hw => ⟨⟨w, hKU w hw⟩, rfl⟩
  refine hK''.of_isClosed_subset isClosed_closure
    (closure_minimal ?_ (IsClosed.preimage continuous_subtype_val
      (IsClosed.preimage hι.continuous isClosed_closure)))
  intro q hq
  have h1 : riemannianEDistOf (metric F ((x : F.SpaceTime).time : ℝ) n) x₀ q <
      ENNReal.ofReal a := by
    rw [← hp]
    exact (riemannianEDistOf_le_restrictOpen _ _ p q).trans_lt hq
  have h2 : (q : SliceManifold F ((x : F.SpaceTime).time : ℝ) n) ∈
      (val ⁻¹' (F.regularPartSpacetime hI hIn hcompat).sliceBall x a :
        Set (SliceManifold F ((x : F.SpaceTime).time : ℝ) n)) := by
    rw [preimage_sliceBall_eq_riemannianBallOf hI hIn hcompat x₀ hx₀ a]
    exact h1
  exact subset_closure h2

end SliceManifold

namespace RegularChart

variable {I : Set ℝ} {F : MetricFlow.{u} I}
  (hI : I.OrdConnected) (hIn : I.Nontrivial)
  (hcompat : ∀ φ ψ : F.RegularChart, φ.toRegularPartChart.Compatible ψ.toRegularPartChart)
  (n : ℕ) (x : F.regularPart) {D Tm Tp : ℝ}
  (h : (F.regularPartSpacetime hI hIn hcompat).IsOpenUnscathed x D Tm Tp) (hm : 0 < Tm)
  (hp : 0 < Tp)

/-- **The open flow box** over `B(x, D)` (Theorem 9.24, TeX l.6240; step B1.1 of S-924B): the
flow-box regular chart `RegularChart.flowBox` with carrier `sliceBallOpens n x D` (the slice ball
read in the `n`-dimensional slice manifold of the time `t` of `x`) and times
`(t - T⁻, t + T⁺) ∩ I`, for an unscathed `P°(x; D, -T⁻, T⁺)` with `T⁻, T⁺ > 0`
(`IsOpenUnscathed.flowBoxTimes`). -/
def openFlowBox : F.RegularChart :=
  RegularChart.flowBox hI hIn hcompat (SliceManifold.sliceBallOpens hI hIn hcompat n x D)
    (h.flowBoxTimes hm hp).1 (h.flowBoxTimes hm hp).2.1 (h.flowBoxTimes hm hp).2.2.1
    fun _ hy => (h.flowBoxTimes hm hp).2.2.2.2 _ hy

/-- The base time `t` of `x` is a time of the open flow box (Theorem 9.24, TeX l.6240).
Step B1.1 of S-924B. -/
theorem time_mem_openFlowBox :
    ((x : F.SpaceTime).time : ℝ) ∈ (openFlowBox hI hIn hcompat n x h hm hp).times :=
  (h.flowBoxTimes hm hp).2.2.2.1

/-- The times of the open flow box are `(t - T⁻, t + T⁺) ∩ I` (Theorem 9.24, TeX l.6240).
Step B1.1 of S-924B. -/
theorem mem_times_openFlowBox {s : ℝ}
    (hs : s ∈ Ioo (((x : F.SpaceTime).time : ℝ) - Tm) ((x : F.SpaceTime).time + Tp))
    (hsI : s ∈ I) : s ∈ (openFlowBox hI hIn hcompat n x h hm hp).times :=
  ⟨hs, hsI⟩

/-- Every time of the open flow box is relatively interior (Theorem 9.24, TeX l.6240): its times
are relatively open in `I`. Step B1.1 of S-924B. -/
theorem mem_openTimes_openFlowBox {s : ℝ}
    (hs : s ∈ (openFlowBox hI hIn hcompat n x h hm hp).times) :
    s ∈ (openFlowBox hI hIn hcompat n x h hm hp).openTimes :=
  ⟨hs, (h.flowBoxTimes hm hp).2.2.1 s hs⟩

/-- At the base time the open flow box is the inclusion of the slice ball (Theorem 9.24,
TeX l.6241; `toSpaceTime_flowBox_self`). Step B1.3 of S-924B. -/
theorem toSpaceTime_openFlowBox_self
    (ht : ((x : F.SpaceTime).time : ℝ) ∈ (openFlowBox hI hIn hcompat n x h hm hp).times)
    (w : SliceManifold.sliceBallOpens hI hIn hcompat n x D) :
    (openFlowBox hI hIn hcompat n x h hm hp).toSpaceTime (w, ⟨_, ht⟩) =
      (((w : SliceManifold F ((x : F.SpaceTime).time : ℝ) n) : F.regularPart) : F.SpaceTime) :=
  RegularChart.toSpaceTime_flowBox_self hI hIn hcompat _ _ _ _ _ ht w

variable (c : SliceManifold.sliceBallOpens hI hIn hcompat n x D)
  (hc : ((c : SliceManifold F ((x : F.SpaceTime).time : ℝ) n) : F.regularPart) = x)

include hc

/-- **Every chart point is within `D` of the centre at the base time** (Theorem 9.24,
TeX l.6240; IC-95's `hball`): `g'_t` is the restricted slice metric (`flowBoxMetric_self`).
Step B1.1 of S-924B. -/
theorem riemannianEDistOf_openFlowBox_lt (q : SliceManifold.sliceBallOpens hI hIn hcompat n x D) :
    riemannianEDistOf ((openFlowBox hI hIn hcompat n x h hm hp).metric (x : F.SpaceTime).time)
      c q < ENNReal.ofReal D := by
  change riemannianEDistOf (SliceManifold.flowBoxMetric hI hIn hcompat _ _) c q < _
  rw [SliceManifold.flowBoxMetric_self]
  exact SliceManifold.riemannianEDistOf_restrictOpen_sliceBallOpens_lt hI hIn hcompat hc c q rfl

/-- **The balls of radius `< D` about the centre are relatively compact** at the base time
(Theorem 9.24, TeX l.6240; IC-95's `hcpt`). Step B1.1 of S-924B. -/
theorem isCompact_closure_riemannianBallOf_openFlowBox {a : ℝ} (ha : a < D) :
    IsCompact (closure (riemannianBallOf
      ((openFlowBox hI hIn hcompat n x h hm hp).metric (x : F.SpaceTime).time) c a)) := by
  change IsCompact (closure (riemannianBallOf (SliceManifold.flowBoxMetric hI hIn hcompat _ _) c a))
  rw [SliceManifold.flowBoxMetric_self]
  exact
    SliceManifold.isCompact_closure_riemannianBallOf_restrictOpen_sliceBallOpens_of_isOpenUnscathed
      hI hIn hcompat hc h c rfl ha

/-- **Capture of `B(x, ρ)`** for `ρ ≤ D` (Theorem 9.24, TeX l.6241; the capture clause of the
stage): every point of the slice ball `B(x, ρ)` is the base-time image of a point of the open flow
box at restricted distance `< ρ` from the centre. A near-minimizing curve stays in
`B(x, ρ) ⊆ B(x, D)` (`riemannianEDistOf_restrictOpen_lt_of_riemannianBallOf_subset`).
Step B1.3 of S-924B. -/
theorem exists_toSpaceTime_openFlowBox_eq
    (ht : ((x : F.SpaceTime).time : ℝ) ∈ (openFlowBox hI hIn hcompat n x h hm hp).times)
    {ρ : ℝ} (hρ : ρ ≤ D) {z : F.regularPart}
    (hz : z ∈ (F.regularPartSpacetime hI hIn hcompat).sliceBall x ρ) :
    ∃ w : SliceManifold.sliceBallOpens hI hIn hcompat n x D,
      riemannianEDistOf ((openFlowBox hI hIn hcompat n x h hm hp).metric (x : F.SpaceTime).time)
        c w < ENNReal.ofReal ρ ∧
      (openFlowBox hI hIn hcompat n x h hm hp).toSpaceTime (w, ⟨_, ht⟩) = z := by
  have hfin : (F.regularPartSpacetime hI hIn hcompat).sliceEDist ((x : F.SpaceTime).time : ℝ)
      ((c : SliceManifold F ((x : F.SpaceTime).time : ℝ) n) : F.regularPart) z < ⊤ := by
    rw [hc]
    exact hz.2.trans ENNReal.ofReal_lt_top
  obtain ⟨w, hw⟩ := SliceManifold.exists_val_eq_of_sliceEDist_lt_top hI hIn hcompat
    (c : SliceManifold F ((x : F.SpaceTime).time : ℝ) n) hfin
  have hball := SliceManifold.preimage_sliceBall_eq_riemannianBallOf hI hIn hcompat
    (c : SliceManifold F ((x : F.SpaceTime).time : ℝ) n) hc
  have hwU : w ∈ SliceManifold.sliceBallOpens hI hIn hcompat n x D := by
    rw [← SetLike.mem_coe, SliceManifold.coe_sliceBallOpens, mem_preimage, hw]
    exact (F.regularPartSpacetime hI hIn hcompat).sliceBall_mono x hρ hz
  refine ⟨⟨w, hwU⟩, ?_, (toSpaceTime_openFlowBox_self hI hIn hcompat n x h hm hp ht _).trans
    (congrArg Subtype.val hw)⟩
  change riemannianEDistOf (SliceManifold.flowBoxMetric hI hIn hcompat _ _) c _ < _
  rw [SliceManifold.flowBoxMetric_self]
  refine Geometry.Metric.riemannianEDistOf_restrictOpen_lt_of_riemannianBallOf_subset _ _ c _ ?_ ?_
  · rw [← hball ρ]
    exact fun y hy => (F.regularPartSpacetime hI hIn hcompat).sliceBall_mono x hρ hy
  · have hw' : w ∈ (SliceManifold.val ⁻¹' (F.regularPartSpacetime hI hIn hcompat).sliceBall x ρ :
        Set (SliceManifold F ((x : F.SpaceTime).time : ℝ) n)) := by
      rw [mem_preimage, hw]
      exact hz
    rw [hball ρ] at hw'
    exact hw'

/-- **Capture of `B(x, ρ)` through a map onto the closed ball** (Theorem 9.24, TeX l.6241; the
capture clause of the stage): if `G s = g′_{t + s}` and the closed `G 0`-ball of radius `ρ ≤ D`
about the centre lies in the range of `f`, every point of `B(x, ρ)` is the base-time image of a
point `f q`. Step B1.3 of S-924B. -/
theorem exists_toSpaceTime_openFlowBox_eq_of_subset {α : Type*}
    (f : α → SliceManifold.sliceBallOpens hI hIn hcompat n x D) {ρ : ℝ} (hρ : ρ ≤ D)
    (G : ℝ → SmoothRiemannianMetric (𝓡 n) (SliceManifold.sliceBallOpens hI hIn hcompat n x D))
    (hG : ∀ s, G s = SliceManifold.flowBoxMetric hI hIn hcompat _ ((x : F.SpaceTime).time + s))
    (hf : riemannianClosedBallOf (G 0) c ρ ⊆ range f) {z : F.SpaceTime}
    (hz : z ∈ Subtype.val '' (F.regularPartSpacetime hI hIn hcompat).sliceBall x ρ) :
    ∃ q, ∃ ht : ((x : F.SpaceTime).time : ℝ) ∈ (openFlowBox hI hIn hcompat n x h hm hp).times,
      (openFlowBox hI hIn hcompat n x h hm hp).toSpaceTime (f q, ⟨_, ht⟩) = z := by
  obtain ⟨z', hz', rfl⟩ := hz
  have ht := time_mem_openFlowBox hI hIn hcompat n x h hm hp
  obtain ⟨w, hw, hwz⟩ := exists_toSpaceTime_openFlowBox_eq hI hIn hcompat n x h hm hp c hc ht hρ hz'
  rewrite [hG, add_zero] at hf
  obtain ⟨q, rfl⟩ := hf (le_of_lt hw)
  exact ⟨q, ht, hwz⟩

/-- **Chart points of the open flow box lie in `P°(x; D, -T⁻₀, T⁺₀)`** at every chart time in
`(t - T⁻₀, t + T⁺₀)` (Theorem 9.24, TeX l.6241; the image clause of the stage and the curvature
input of IC-95): `chart_mem_parabolicNbhd` from the centre, which the chart sends to `x`.
Steps B1.1, B1.3 of S-924B. -/
theorem toRegularPartChart_openFlowBox_mem
    (q : SliceManifold.sliceBallOpens hI hIn hcompat n x D) {s : ℝ}
    (hs : s ∈ (openFlowBox hI hIn hcompat n x h hm hp).openTimes) {Tm₀ Tp₀ : ℝ}
    (hsw : s ∈ Ioo (((x : F.SpaceTime).time : ℝ) - Tm₀) ((x : F.SpaceTime).time + Tp₀)) :
    (openFlowBox hI hIn hcompat n x h hm hp).toRegularPartChart (q, ⟨s, hs⟩) ∈
      (F.regularPartSpacetime hI hIn hcompat).openParabolicNbhd x D Tm₀ Tp₀ := by
  set ψ := openFlowBox hI hIn hcompat n x h hm hp
  have ht : ((x : F.SpaceTime).time : ℝ) ∈ ψ.openTimes :=
    mem_openTimes_openFlowBox hI hIn hcompat n x h hm hp
      (time_mem_openFlowBox hI hIn hcompat n x h hm hp)
  have hx : ψ.toRegularPartChart (c, ⟨_, ht⟩) = x :=
    Subtype.ext ((toSpaceTime_openFlowBox_self hI hIn hcompat n x h hm hp ht.1 c).trans
      (congrArg Subtype.val hc))
  have hmem := RicciFlowSpacetime.chart_mem_parabolicNbhd
    (𝓢 := F.regularPartSpacetime hI hIn hcompat) (φ := ψ.toRegularPartChart) ⟨ψ, rfl⟩ c q ht hs
    (ψ.ordConnected_openTimes.uIcc_subset ht hs)
    (riemannianEDistOf_openFlowBox_lt hI hIn hcompat n x h hm hp c hc q) ⟨hsw.1.le, hsw.2.le⟩
  rw [hx] at hmem
  exact Set.mem_inter hmem hsw

/-- **`|B(x, D)|_{g_t} ≤ |M′|_{g′_t}`** for the open flow box (Theorem 9.24, TeX l.6240; IC-95's
`hvol`, the pattern of `IsChartOver.sliceVolume_le`): the chart covers `B(x, D)` at the base
time (`exists_toSpaceTime_openFlowBox_eq`). Step B1.1 of S-924B. -/
theorem sliceVolume_sliceBall_le_openFlowBox :
    (F.regularPartSpacetime hI hIn hcompat).sliceVolume ((x : F.SpaceTime).time : ℝ)
        ((F.regularPartSpacetime hI hIn hcompat).sliceBall x D) ≤
      riemannianVolumeMeasure (𝓡 (openFlowBox hI hIn hcompat n x h hm hp).dim)
        (openFlowBox hI hIn hcompat n x h hm hp).Carrier
        ((openFlowBox hI hIn hcompat n x h hm hp).metric (x : F.SpaceTime).time) univ := by
  have ht := time_mem_openFlowBox hI hIn hcompat n x h hm hp
  refine RicciFlowSpacetime.sliceVolume_le_of_subset_chartSliceImage
    (𝓢 := F.regularPartSpacetime hI hIn hcompat)
    (φ := (openFlowBox hI hIn hcompat n x h hm hp).toRegularPartChart) ⟨_, rfl⟩
    (mem_openTimes_openFlowBox hI hIn hcompat n x h hm hp ht) fun z hz => ?_
  obtain ⟨w, -, hw⟩ :=
    exists_toSpaceTime_openFlowBox_eq hI hIn hcompat n x h hm hp c hc ht le_rfl hz
  exact ⟨w, mem_univ _, mem_openTimes_openFlowBox hI hIn hcompat n x h hm hp ht, Subtype.ext hw⟩

end RegularChart

/-! ### The stage -/

namespace SmoothConvergence

variable {I : Option ℕ → Set ℝ} {P : ∀ o, MetricFlowPair.{u} (I o)}

/-- **One parabolic stage of the proof of Theorem 9.24** (TeX l.6240–6241; S-924B's probe, Part 3,
verbatim). Along a subsequence `sub`: a Ricci flow `limit` on `[a, b] ∋ 0` over an open
`domain ⊆ Q` of a `dim`-manifold; regular charts `chart k` of the flows `X^{sub k}` and injective
local diffeomorphisms `toCarrier k`, so that `ψ′_k(q, σ) = (chart k)(toCarrier k q, t_k + σ)` with
`t_k = t(x_{sub k})`; the pulled-back metrics converge to the limit in `C^∞_loc`, measured in the
limit metric; the images lie in `P°(x_{sub k}; D, -T⁻, T⁺)`; the base-time images capture
`B(x_{sub k}, r)`; the limit balls of radius `< r` at `σ = 0` are relatively compact and
preconnected. -/
structure ParabolicStage (hI : ∀ o, (P o).times.OrdConnected) (hIn : ∀ o, (P o).times.Nontrivial)
    (hcompat : RegularPartsCompatible P) (xs : ∀ n, (P (some n)).flow.SpaceTime)
    (D Tm Tp a b r : ℝ) where
  /-- The subsequence. -/
  sub : ℕ → ℕ
  /-- The subsequence is strictly increasing. -/
  strictMono_sub : StrictMono sub
  /-- The dimension of the limit. -/
  dim : ℕ
  /-- The limit manifold. -/
  Q : Type
  /-- The topology of the limit manifold. -/
  [topologicalSpace : TopologicalSpace Q]
  /-- The charts of the limit manifold, modelled on `ℝ^dim`. -/
  [chartedSpace : ChartedSpace (EuclideanSpace ℝ (Fin dim)) Q]
  /-- The limit manifold is smooth. -/
  [isManifold : IsManifold (𝓡 dim) ∞ Q]
  /-- The limit manifold is Hausdorff. -/
  [t2Space : T2Space Q]
  /-- The limit manifold is σ-compact. -/
  [sigmaCompactSpace : SigmaCompactSpace Q]
  /-- The open domain of the limit flow. -/
  domain : TopologicalSpace.Opens Q
  /-- The limit base point. -/
  center : Q
  /-- The base point lies in the domain. -/
  center_mem : center ∈ domain
  /-- The domain is relatively compact. -/
  isCompact_closure_domain : IsCompact (closure (domain : Set Q))
  /-- The limit flow `g′_σ` on the domain. -/
  limit : ℝ → SmoothRiemannianMetric (𝓡 dim) domain
  /-- The limit flow is a smooth Ricci flow on `[a, b]`. -/
  isRicciFlowOn_limit : RicciFlow.Geometry.IsRicciFlowOn limit (Icc a b)
  /-- The points `x_{sub k}` are regular. -/
  mem_regularPart : ∀ k, xs (sub k) ∈ (P (some (sub k))).flow.regularPart
  /-- The regular charts of the flows `X^{sub k}`. -/
  chart : ∀ k, (P (some (sub k))).flow.RegularChart
  /-- The maps from the domain into the chart manifolds. -/
  toCarrier : ∀ k, domain → (chart k).Carrier
  /-- The shifted window `t_k + [a, b]` lies in the chart times. -/
  times_mem : ∀ k, ∀ σ ∈ Icc a b, ((xs (sub k)).time : ℝ) + σ ∈ (chart k).times
  /-- The maps into the chart manifolds are injective. -/
  injective : ∀ k, Function.Injective (toCarrier k)
  /-- The maps into the chart manifolds are local diffeomorphisms. -/
  isLocalDiffeomorph : ∀ k, IsLocalDiffeomorph (𝓡 dim) (𝓡 (chart k).dim) ∞ (toCarrier k)
  /-- The base point is sent to `x_{sub k}` at the base time. -/
  center_eq : ∀ k (h : ((xs (sub k)).time : ℝ) ∈ (chart k).times),
    (chart k).toSpaceTime (toCarrier k ⟨center, center_mem⟩, ⟨_, h⟩) = xs (sub k)
  /-- `C^∞_loc` convergence of the pulled-back metrics, uniformly on `[a, b]`. -/
  metric_tendsto : ∀ K : Set domain, IsCompact K → ∀ m : ℕ, ∀ ε : ℝ, 0 < ε →
    ∀ᶠ k in atTop, ∀ σ ∈ Icc a b, metricDerivNormSupOn K m
      (localPullMetric ((chart k).metric (((xs (sub k)).time : ℝ) + σ)) (toCarrier k)
        (isLocalDiffeomorph k)) (limit σ) (limit σ) < ε
  /-- The chart points over `[a, b]` lie in `P°(x_{sub k}; D, -T⁻, T⁺)`. -/
  image_subset : ∀ k (q : domain) (σ : ℝ) (h : ((xs (sub k)).time : ℝ) + σ ∈ (chart k).times),
    σ ∈ Icc a b → (chart k).toSpaceTime (toCarrier k q, ⟨_, h⟩) ∈ Subtype.val ''
      (regularSpacetime hI hIn hcompat (some (sub k))).openParabolicNbhd
        ⟨xs (sub k), mem_regularPart k⟩ D Tm Tp
  /-- The base-time images capture `B(x_{sub k}, r)`. -/
  capture : ∀ k, ∀ z ∈ regularSliceBall hI hIn hcompat (some (sub k)) (xs (sub k)) r,
    ∃ q : domain, ∃ h : ((xs (sub k)).time : ℝ) ∈ (chart k).times,
      (chart k).toSpaceTime (toCarrier k q, ⟨_, h⟩) = z
  /-- The limit balls of radius `< r` at `σ = 0` are relatively compact and preconnected. -/
  ball : ∀ r' < r,
    IsCompact (closure (riemannianBallOf (limit 0) ⟨center, center_mem⟩ r')) ∧
      IsPreconnected (riemannianBallOf (limit 0) ⟨center, center_mem⟩ r')

attribute [instance] ParabolicStage.topologicalSpace ParabolicStage.chartedSpace
  ParabolicStage.isManifold ParabolicStage.t2Space ParabolicStage.sigmaCompactSpace

open LocalFlowLimitAdapter

/-- **B1.3: the stage built from a local flow limit** (Theorem 9.24, TeX l.6240–6241; step B1.3
of S-924B). Let `σ` be a strictly increasing sequence along which `x_{σ i}` is regular with
`P°(x_{σ i}; D, -T⁻′, T⁺′)` unscathed, the open window `t_{σ i} + (-T⁻′, T⁺′)` inside `I^{σ i}`,
and `g i s = g′_{t_{σ i} + s}` the time-shifted metrics of the open flow boxes of dimension `m`,
with centres `y i` over `x_{σ i}`. A `LocalFlowLimit` of `(g, y)` on the window
`[a₂, b₂] ⊋ [a, b]`, whose charts capture the closed `r`-balls at time `0` and whose limit balls of
radius `< r` are relatively compact and preconnected (the output of IC-95), gives a stage: the
charts are the open flow boxes, `toCarrier k = L.domainMap k` (risk R4), the limit flow is a smooth
Ricci flow on `(a₂, b₂) ⊇ [a, b]` (`isRicciFlowOn_of_isSolutionOn`), and the metric clause is
`eventually_metricDerivNormSupOn_pullback_limit_lt` (risk R2). -/
def ParabolicStage.ofLocalFlowLimit {hI : ∀ o, (P o).times.OrdConnected}
    {hIn : ∀ o, (P o).times.Nontrivial} {hcompat : RegularPartsCompatible P}
    {xs : ∀ n, (P (some n)).flow.SpaceTime} {D Tm Tp a b r Tm' Tp' a₂ b₂ R : ℝ} {m : ℕ}
    {σ : ℕ → ℕ} (hσ : StrictMono σ) (hreg : ∀ i, xs (σ i) ∈ (P (some (σ i))).flow.regularPart)
    (hU : ∀ i, (regularSpacetime hI hIn hcompat (some (σ i))).IsOpenUnscathed
      ⟨xs (σ i), hreg i⟩ D Tm' Tp') (hm : 0 < Tm') (hp : 0 < Tp')
    (hwin : ∀ i, Ioo (((xs (σ i)).time : ℝ) - Tm') ((xs (σ i)).time + Tp') ⊆
      (P (some (σ i))).times)
    (hTm : -Tm < a) (hTp : b < Tp) (hTm' : -Tm' < a₂) (hTp' : b₂ < Tp') (hrD : r ≤ D)
    (ha₂ : a₂ < a) (hb₂ : b < b₂) (hab₂ : 2 * a₂ - b₂ < b₂)
    {g : ∀ i, ℝ → SmoothRiemannianMetric (𝓡 m) (SliceManifold.sliceBallOpens (hI (some (σ i)))
      (hIn (some (σ i))) (hcompat (some (σ i))) m ⟨xs (σ i), hreg i⟩ D)}
    (hg : ∀ i s, g i s = SliceManifold.flowBoxMetric (hI (some (σ i))) (hIn (some (σ i)))
      (hcompat (some (σ i))) _ (((xs (σ i)).time : ℝ) + s))
    {y : ∀ i, SliceManifold.sliceBallOpens (hI (some (σ i))) (hIn (some (σ i)))
      (hcompat (some (σ i))) m ⟨xs (σ i), hreg i⟩ D}
    (hy : ∀ i, ((y i).1 : (P (some (σ i))).flow.regularPart) = ⟨xs (σ i), hreg i⟩)
    (L : LocalFlowLimit g y hab₂ 0 R)
    (hcap : ∀ k, riemannianClosedBallOf (g (L.sub k) 0) (y (L.sub k)) r ⊆
      Subtype.val '' (L.chart k '' (L.domain : Set L.Q)))
    (hball : ∀ r' < r,
      IsCompact (closure (riemannianBallOf (L.limit 0) ⟨L.center, L.center_mem⟩ r')) ∧
        IsPreconnected (riemannianBallOf (L.limit 0) ⟨L.center, L.center_mem⟩ r')) :
    ParabolicStage hI hIn hcompat xs D Tm Tp a b r where
  sub k := σ (L.sub k)
  strictMono_sub := hσ.comp L.strictMono_sub
  dim := m
  Q := L.Q
  sigmaCompactSpace := by
    have : LocallyCompactSpace L.Q := Manifold.locallyCompact_of_finiteDimensional (𝓡 m)
    infer_instance
  domain := L.domain
  center := L.center
  center_mem := L.center_mem
  isCompact_closure_domain := L.isCompact_closure_domain
  limit := L.limit
  isRicciFlowOn_limit :=
    (isRicciFlowOn_of_isSolutionOn L.isSolutionOn_limit isOpen_Ioo ordConnected_Ioo
      fun _ hσ' => hσ').mono (Icc_subset_Ioo (by linarith only [ha₂]) hb₂)
  mem_regularPart k := hreg (L.sub k)
  chart k := RegularChart.openFlowBox (hI (some (σ (L.sub k)))) (hIn (some (σ (L.sub k))))
    (hcompat (some (σ (L.sub k)))) m ⟨xs (σ (L.sub k)), hreg (L.sub k)⟩ (hU (L.sub k)) hm hp
  toCarrier := L.domainMap
  times_mem k σ' hσ' := by
    have h1 : ((xs (σ (L.sub k))).time : ℝ) + σ' ∈
        Ioo (((xs (σ (L.sub k))).time : ℝ) - Tm') ((xs (σ (L.sub k))).time + Tp') :=
      ⟨by linarith only [hσ'.1, hTm', ha₂], by linarith only [hσ'.2, hTp', hb₂]⟩
    exact RegularChart.mem_times_openFlowBox _ _ _ m _ (hU (L.sub k)) hm hp h1 (hwin _ h1)
  injective := L.injective_domainMap
  isLocalDiffeomorph := L.isLocalDiffeomorph_domainMap
  center_eq k h := by
    have hc : L.domainMap k ⟨L.center, L.center_mem⟩ = y (L.sub k) :=
      (L.domainMap_apply k _).trans (L.chart_center k)
    refine (RegularChart.toSpaceTime_openFlowBox_self _ _ _ m _ (hU (L.sub k)) hm hp h _).trans ?_
    exact (congrArg (fun w => w.1.1.1) hc).trans (congrArg Subtype.val (hy (L.sub k)))
  metric_tendsto K hK m' ε hε := by
    filter_upwards [L.eventually_metricDerivNormSupOn_pullback_limit_lt (a := a) (b := b)
      (fun σ' hσ' => ⟨by linarith only [hσ'.1, ha₂], by linarith only [hσ'.2, hb₂]⟩) hK m' hε]
      with k hk σ' hσ'
    have h1 := (L.pullback_eq_localPullMetric k σ').trans (congrArg (fun G =>
      localPullMetric G (L.domainMap k) (L.isLocalDiffeomorph_domainMap k)) (hg (L.sub k) σ'))
    exact (congrArg (fun G => metricDerivNormSupOn K m' G (L.limit σ') (L.limit σ'))
      h1).symm.trans_lt (hk σ' hσ')
  image_subset k q σ' h hσ' := by
    have h1 : ((xs (σ (L.sub k))).time : ℝ) + σ' ∈
        Ioo (((xs (σ (L.sub k))).time : ℝ) - Tm) ((xs (σ (L.sub k))).time + Tp) :=
      ⟨by linarith only [hσ'.1, hTm], by linarith only [hσ'.2, hTp]⟩
    exact ⟨_, RegularChart.toRegularPartChart_openFlowBox_mem _ _ _ m _ (hU (L.sub k)) hm hp
      (y (L.sub k)) (hy _) (L.domainMap k q)
      (RegularChart.mem_openTimes_openFlowBox _ _ _ m _ (hU (L.sub k)) hm hp h) h1, rfl⟩
  capture k z hz := by
    rewrite [regularSliceBall, dite_eq_left (hreg (L.sub k))] at hz
    exact RegularChart.exists_toSpaceTime_openFlowBox_eq_of_subset (hI (some (σ (L.sub k))))
      (hIn (some (σ (L.sub k)))) (hcompat (some (σ (L.sub k)))) m _ (hU (L.sub k)) hm hp
      (y (L.sub k)) (hy _) (L.domainMap k) hrD (g (L.sub k)) (hg (L.sub k))
      ((hcap k).trans ((L.image_domainMap_univ k).symm.trans image_univ).subset) hz
  ball := hball

end SmoothConvergence

end Bamler.MetricFlow
