/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import DifferentialGeometry.Geometry.Flow.RicciFlow.Extinction.Families.SlabScalarLowerBarrier
import DifferentialGeometry.Geometry.Flow.RicciFlow.Extinction.Families.ObservedWidthDini

/-!
# One scalar comparison constant on every stage of an observation

The terminal bound belongs to the incoming regular open set. The bound at
the event time belongs to the whole outgoing stage.
-/

open Set Filter Bundle Manifold DifferentialGeometry
open scoped Manifold ContDiff
open DifferentialGeometry.CheegerGromovCompactness
  (metricDerivNorm metricCovDerivNorm covNorm_le_add covNorm_self_succ
    metricQuadFormDiff_le_metricDerivNorm)
open scoped Topology ENNReal
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.PDE.RicciFlow.Surgery.Topology
open DifferentialGeometry.PDE.RicciFlow.Extinction.Families
open DifferentialGeometry.PDE.RicciFlow.Extinction.Width

noncomputable section

namespace RicciFlow.Poincare.ScalarClock

universe u

def q (c t : ℝ) : ℝ := -3 / (2 * (t + c))

-- BEGIN READER admissible
theorem admissible {c m : ℝ} (hc : 0 < c) (hm : m < 0) :
    q c 0 ≤ m ↔ c ≤ 3 / (2 * |m|) := by
  rw [q, zero_add, div_le_iff₀ (by positivity), abs_of_neg hm,
    le_div_iff₀ (mul_pos (by norm_num) (neg_pos.mpr hm))]
  constructor <;> intro h <;> nlinarith
-- END READER admissible

-- BEGIN READER safe_shift
theorem safe_shift (m : ℝ) :
    0 < 1 / (1 + |m|) ∧ q (1 / (1 + |m|)) 0 ≤ m := by
  refine ⟨by positivity, ?_⟩
  rw [q, zero_add, mul_one_div, div_div_eq_mul_div]
  linarith [neg_le_abs m, abs_nonneg m]
-- END READER safe_shift

-- BEGIN READER change_units
theorem change_units (c t r : ℝ) :
    q (r * c) (r * t) = q c t / r := by
  rw [q, q, div_div, ← mul_add]
  congr 1
  ring
-- END READER change_units

-- BEGIN READER resume
theorem resume {c τ v : ℝ} (hc : 0 < c) (hτ : 0 ≤ τ) (hv : 0 ≤ v) :
    q c τ / (1 - (2 / 3) * q c τ * v) = q c (τ + v) := by
  have htc : 0 < τ + c := by linarith
  have hv' : 0 < τ + v + c := by linarith
  have hp : 0 < 1 - (2 / 3) * q c τ * v := by
    have hn : q c τ ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by norm_num) (by positivity)
    nlinarith [mul_nonpos_of_nonpos_of_nonneg hn hv]
  apply (div_eq_iff hp.ne').mpr
  unfold q
  field_simp
  ring
-- END READER resume

-- BEGIN READER reset_gap
theorem reset_gap {c τ v : ℝ} (hc : 0 < c) (hτ : 0 < τ) (hv : 0 ≤ v) :
    q c (τ + v) - q c v = 3 * τ / (2 * (v + c) * (τ + v + c)) ∧
      q c v < q c (τ + v) := by
  have h : q c (τ + v) - q c v = 3 * τ / (2 * (v + c) * (τ + v + c)) := by
    unfold q
    field_simp
    ring
  refine ⟨h, sub_pos.mp ?_⟩
  rw [h]
  positivity
-- END READER reset_gap

-- BEGIN READER cost
theorem cost {c τ v W : ℝ} (hc : 0 < c) (hτ : 0 < τ) (hv : 0 ≤ v) (hw : 0 < W) :
    0 < (-2 * Real.pi - q c v * W / 2) -
      (-2 * Real.pi - q c (τ + v) * W / 2) := by
  linarith [mul_lt_mul_of_pos_right (reset_gap hc hτ hv).2 hw]
-- END READER cost

section Jets

variable {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
  [IsManifold ThreeModel ∞ M] [T2Space M]

-- BEGIN READER positive
theorem positive {g h : SmoothRiemannianMetric ThreeModel M} {x : M}
    (hd : metricDerivNorm 0 g h h x ≤ 1 / 8) (v : TangentSpace ThreeModel x) :
    1 / 2 * h.inner x v v ≤ g.inner x v v := by
  have hrank : (Module.finrank ℝ (TangentSpace ThreeModel x) : ℝ) = 3 := by
    change (Module.finrank ℝ ThreeSpace : ℝ) = 3
    simp [ThreeSpace]
  have ha := metricQuadFormDiff_le_metricDerivNorm (I := ThreeModel) g h h x v
  rw [hrank] at ha
  have hb := DifferentialGeometry.metric_inner_self_nonneg h x v
  nlinarith only [(abs_le.mp ha).1, hd, hb]
-- END READER positive

variable [SigmaCompactSpace M]

-- BEGIN READER estimate
theorem estimate (h : SmoothRiemannianMetric ThreeModel M) (x : M) :
    ∃ C : ℝ, 0 < C ∧ ∀ (g : SmoothRiemannianMetric ThreeModel M) (d : ℝ),
      d ≤ 1 / 8 → (∀ j ≤ 2, metricDerivNorm j g h h x ≤ d) →
        |metricScalarAt g x - metricScalarAt h x| ≤ C * d := by
  let B := metricCovDerivNorm 0 h h x + 1
  have hb : ∀ k ≤ 2, metricCovDerivNorm k h h x + 1 ≤ B := by
    intro k hk
    have hz : 0 ≤ metricCovDerivNorm 0 h h x := Real.sqrt_nonneg _
    rcases k with _ | k
    · exact le_rfl
    · have hs := covNorm_self_succ (I := ThreeModel) h k x
      dsimp only [B]
      rw [hs]
      linarith
  obtain ⟨C, hC, hu⟩ := exists_abs_metricScalarAt_sub_le
    (I := ThreeModel) h (K := {x}) isCompact_singleton (1 / 2) B (by norm_num)
  refine ⟨C * 3, by positivity, ?_⟩
  intro g d hd hjet
  have hlow : ∀ y ∈ ({x} : Set M), ∀ v : TangentSpace ThreeModel y,
      1 / 2 * h.inner y v v ≤ g.inner y v v := by
    intro y hy
    rw [mem_singleton_iff] at hy
    subst y
    exact positive ((hjet 0 (by decide)).trans hd)
  have hlow' : ∀ y ∈ ({x} : Set M), ∀ v : TangentSpace ThreeModel y,
      1 / 2 * h.inner y v v ≤ h.inner y v v := by
    intro y _ v
    linarith [DifferentialGeometry.metric_inner_self_nonneg h y v]
  have hcov : ∀ y ∈ ({x} : Set M), ∀ k ≤ 2, metricCovDerivNorm k g h y ≤ B := by
    intro y hy k hk
    rw [mem_singleton_iff] at hy
    subst y
    linarith only [covNorm_le_add (I := ThreeModel) k g h h x, hb k hk, hjet k hk, hd]
  have hcov' : ∀ y ∈ ({x} : Set M), ∀ k ≤ 2, metricCovDerivNorm k h h y ≤ B := by
    intro y hy k hk
    rw [mem_singleton_iff] at hy
    subst y
    linarith only [hb k hk]
  refine (hu g h hlow hlow' hcov hcov' x (mem_singleton _)).trans ?_
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hC.le
  calc
    _ ≤ ∑ _i ∈ Finset.range 3, d := by
      apply Finset.sum_le_sum
      intro i hi
      exact hjet i (Nat.le_of_lt_succ (Finset.mem_range.mp hi))
    _ = 3 * d := by simp
-- END READER estimate

-- BEGIN READER jet_limit
theorem jet_limit {ι : Type*} {l : Filter ι}
    (g : ι → SmoothRiemannianMetric ThreeModel M) (h : SmoothRiemannianMetric ThreeModel M)
    (x : M)
    (hj : ∀ j ≤ 2, ∀ d : ℝ, 0 < d → ∀ᶠ t in l, metricDerivNorm j (g t) h h x < d) :
    Tendsto (fun t => metricScalarAt (g t) x) l (𝓝 (metricScalarAt h x)) := by
  obtain ⟨C, hc, bound⟩ := estimate h x
  refine Metric.tendsto_nhds.mpr ?_
  intro ε he
  let d := min (1 / 8 : ℝ) (ε / (2 * C))
  have hd : 0 < d := by unfold d; positivity
  have hd' : C * d < ε := by
    have h : d ≤ ε / (2 * C) := min_le_right _ _
    have := (le_div_iff₀ (by positivity : 0 < 2 * C)).mp h
    linarith
  filter_upwards [hj 0 (by decide) d hd, hj 1 (by decide) d hd, hj 2 le_rfl d hd]
    with t h0 h1 h2
  rw [Real.dist_eq]
  refine lt_of_le_of_lt (bound (g t) d (min_le_left _ _) ?_) hd'
  intro k hk
  interval_cases k
  · exact h0.le
  · exact h1.le
  · exact h2.le
-- END READER jet_limit

end Jets

variable {P : OrientedThreeStage.{u}} {a τ : ℝ}
    (G : P.IncomingSlab a τ) (L : G.TerminalLimitMetric)

-- BEGIN READER terminal_value
theorem terminal_value (x : G.terminalRegularOpen) :
    Tendsto (fun t => metricScalarAt (G.flow.base.metric t) (x : P.Carrier))
      (𝓝[<] τ) (𝓝 (metricScalarAt L.metric x)) := by
  let : SigmaCompactSpace G.terminalRegularOpen :=
    isSigmaCompact_iff_sigmaCompactSpace.mp
      (DifferentialGeometry.Geometry.isSigmaCompact_of_isOpen (I := ThreeModel)
        (M := P.Carrier) (U := (G.terminalRegularOpen : Set P.Carrier))
        G.terminalRegularOpen.2)
  let g := fun t => (G.flow.base.metric t).restrictOpen G.terminalRegularOpen
  have hj (j : ℕ) (_ : j ≤ 2) (d : ℝ) (hd : 0 < d) :
      ∀ᶠ t in 𝓝[<] τ, metricDerivNorm j (g t) L.metric L.metric x < d := by
    obtain ⟨b, hb, hconv⟩ := L.converges {x} isCompact_singleton j d hd
    filter_upwards [Ioo_mem_nhdsLT hb.2] with t ht
    exact hconv t ht x (mem_singleton _)
  refine (jet_limit g L.metric x hj).congr' ?_
  filter_upwards with t
  exact DifferentialGeometry.CheegerGromovCompactness.metricScalarAt_restrictOpen
    (I := ThreeModel) (M := P.Carrier) (G.flow.base.metric t) G.terminalRegularOpen x
-- END READER terminal_value

-- BEGIN READER terminal_bound
theorem terminal_bound {c : ℝ} (ha : 0 ≤ a) (hc : 0 < c)
    (hi : ∀ y : P.Carrier, q c a ≤ metricScalarAt (G.flow.base.metric a) y)
    (x : G.terminalRegularOpen) : q c τ ≤ metricScalarAt L.metric x := by
  have hp : 0 < 2 * (τ + c) := by linarith [G.lt]
  have hq : Tendsto (q c) (𝓝[<] τ) (𝓝 (q c τ)) :=
    (tendsto_const_nhds.div
      (tendsto_const_nhds.mul ((continuousAt_id.add continuousAt_const).tendsto.mono_left
        nhdsWithin_le_nhds)) hp.ne')
  refine le_of_tendsto_of_tendsto hq (terminal_value G L x) ?_
  filter_upwards [Ioo_mem_nhdsLT G.lt] with t ht
  exact incomingSlab_scalarLowerBarrier_le ha hc G hi ⟨ht.1.le, ht.2⟩ x.1
-- END READER terminal_bound


variable {H : ObservedHistory.{u}} {parameters : CutoffParameters}
    (cutoff : ∀ i : Fin H.eventCount, GeometricCutoffRecord H i parameters)
    {c : ℝ} (hc : 0 < c)
    (h0 : ∀ y : (H.stage 0).Carrier, -3 / (2 * c) ≤ metricScalarAt (H.initialMetric 0) y)

include cutoff hc h0

-- BEGIN READER stages
theorem stages (j : Fin (H.eventCount + 1)) :
    ∀ y : (H.stage j).Carrier,
      q c (H.time j) ≤ metricScalarAt (H.initialMetric j) y := by
  induction j using Fin.induction with
  | zero =>
    simpa only [q, H.time_zero, zero_add] using h0
  | succ i ih =>
    have hin (z : (H.stage i.castSucc).Carrier) :
        q c (H.time i.castSucc) ≤
          metricScalarAt ((H.event i).incoming.flow.base.metric (H.time i.castSucc)) z := by
      rw [H.event_initial i]
      exact ih z
    have ha := (historyStageTime H i.castSucc).2.1
    have ht := terminal_bound (H.event i).incoming (H.event i).terminal ha hc hin
    exact stageInitial_scalarLowerBound_of_terminal (cutoff i) hc ht
-- END READER stages


-- BEGIN READER both_sides
theorem both_sides (i : Fin H.eventCount) :
    (∀ x : (H.event i).incoming.terminalRegularOpen,
      -3 / (2 * (H.time i.succ + c)) ≤ metricScalarAt (H.event i).terminal.metric x) ∧
    (∀ x : (H.stage i.succ).Carrier,
      -3 / (2 * (H.time i.succ + c)) ≤ metricScalarAt (H.initialMetric i.succ) x) := by
  have hstage := stages cutoff hc h0
  have hterm := terminalScalarLowerBound_of_history hc hstage i
  exact ⟨hterm, stageInitial_scalarLowerBound_of_terminal (cutoff i) hc hterm⟩
-- END READER both_sides

-- BEGIN READER whole_interval
theorem whole_interval (t : Icc (0 : ℝ) H.horizon) :
    ∀ x : (H.stage (historyStageAt H t)).Carrier,
      -3 / (2 * (t.1 + c)) ≤
        metricScalarAt (historyStageMetric H (historyStageAt H t) t.1) x := by
  by_cases ht : t.1 ∈ H.eventTimes
  · obtain ⟨i, hi⟩ := ht
    have he : t = historyStageTime H i.succ := Subtype.ext hi.symm
    let valid := fun j : Fin (H.eventCount + 1) => ∀ x : (H.stage j).Carrier,
      -3 / (2 * (H.time i.succ + c)) ≤ metricScalarAt (historyStageMetric H j (H.time i.succ)) x
    subst t
    change valid (historyStageAt H (historyStageTime H i.succ))
    rw [historyStageAt_stageTime]
    dsimp only [valid]
    rw [historyStageMetric_initial]
    exact stages cutoff hc h0 i.succ
  · exact historyScalarLowerBound_of_stageInitial hc (stages cutoff hc h0) t ht
-- END READER whole_interval

-- BEGIN READER chosen_component
theorem chosen_component (t : Icc (0 : ℝ) H.horizon)
    (p : ConnectedComponents (H.stage (historyStageAt H t)).Carrier) :
    -3 / (4 * (t.1 + c)) ≤
      componentHalfScalar (H.stage (historyStageAt H t))
        ⟨historyStageMetric H (historyStageAt H t)⟩ p t.1 := by
  apply two_mul_le_componentHalfScalar
  intro x
  have hpos : 0 < t.1 + c := add_pos_of_nonneg_of_pos t.2.1 hc
  have half : (2 : ℝ) * (-3 / (4 * (t.1 + c))) = -3 / (2 * (t.1 + c)) := by
    field_simp
    ring
  rw [half]
  exact whole_interval cutoff hc h0 t x.1
-- END READER chosen_component

-- BEGIN READER one_branch
theorem one_branch
    (simple : ∀ z : ConnectedComponents (H.stage 0).Carrier,
      SimplyConnectedSpace ((H.stage 0).component z).Carrier)
    (terminal : ConnectedComponents (H.stage (Fin.last H.eventCount)).Carrier)
    (i : Fin H.eventCount) :
    (∀ t : Icc (0 : ℝ) H.horizon,
      -3 / (4 * (t.1 + c)) ≤
        componentHalfScalar (H.stage (historyStageAt H t))
          ⟨historyStageMetric H (historyStageAt H t)⟩
          ((finiteAncestorChain H terminal).component (historyStageAt H t)) t.1) ∧
    ENNReal.ofReal (historyWidth H simple terminal (historyStageTime H i.succ)) ≤
      liminf (fun s => ENNReal.ofReal (historyWidth H simple terminal s))
        (𝓝[<] (historyStageTime H i.succ)) := by
  constructor
  · exact fun t => chosen_component cutoff hc h0 t _
  · exact historyWidth_event_jump H parameters cutoff simple terminal i
-- END READER one_branch

end RicciFlow.Poincare.ScalarClock
