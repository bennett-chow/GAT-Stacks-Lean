/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import RicciFlow.Analysis.Distribution.ChartSlope
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Normed.Module.WeakDual

/-! # One weak subsequence for the block tests and the trace -/

open Filter Set
open scoped Topology ContDiff RealInnerProductSpace

namespace MeasureTheory

/-- In a separable real Hilbert space, use weak-star compactness and the
Riesz isometry to select one subsequence for all scalar pairings. -/
theorem exists_inner_subseq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [TopologicalSpace.SeparableSpace H] {w : ℕ → H} {C : ℝ}
    (hw : ∀ᶠ i in atTop, ‖w i‖ ≤ C) :
    ∃ (σ : ℕ → ℕ) (f : H), StrictMono σ ∧
      ∀ v, Tendsto (fun i => ⟪v, w (σ i)⟫) atTop (𝓝 ⟪v, f⟫) := by
  let P (i : ℕ) : WeakDual ℝ H := StrongDual.toWeakDual (InnerProductSpace.toDual ℝ H (w i))
  have bound : ∀ᶠ i in atTop,
      P i ∈ WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℝ H) C := by
    filter_upwards [hw] with i hi
    change dist (InnerProductSpace.toDual ℝ H (w i)) 0 ≤ C
    simpa using hi
  obtain ⟨p, _, σ, mono, lim⟩ :=
    (WeakDual.isSeqCompact_closedBall ℝ H 0 C).subseq_of_frequently_in bound.frequently
  refine ⟨σ, (InnerProductSpace.toDual ℝ H).symm p.toStrongDual, mono, fun v => ?_⟩
  simp_rw [real_inner_comm _ v, InnerProductSpace.toDual_symm_apply]
  exact ((WeakDual.eval_continuous v).tendsto p).comp lim

variable {X : Type*} [MeasurableSpace X] {ν : Measure X} [IsFiniteMeasure ν]

/-- Lift an eventually measurable, uniformly bounded sequence to L².
The arbitrary initial terms have no effect on the limit. -/
theorem exists_bounded_L2_lift {w : ℕ → X → ℝ} {C : ℝ}
    (hw : ∀ᶠ i in atTop, AEStronglyMeasurable (w i) ν ∧ ∀ᵐ x ∂ν, ‖w i x‖ ≤ C) :
    ∃ (W : ℕ → Lp ℝ 2 ν) (R : ℝ), ∀ᶠ i in atTop, W i =ᵐ[ν] w i ∧ ‖W i‖ ≤ R := by
  classical
  have const : MemLp (fun _ : X => C) 2 ν := memLp_const C
  let W (i : ℕ) : Lp ℝ 2 ν := if h : MemLp (w i) 2 ν then h.toLp _ else 0
  refine ⟨W, ‖const.toLp _‖, ?_⟩
  filter_upwards [hw] with i hi
  have h : MemLp (w i) 2 ν := MemLp.of_bound hi.1 C hi.2
  have eq : W i =ᵐ[ν] w i := by
    rw [show W i = h.toLp _ from dite_eq_left h]
    exact h.coeFn_toLp
  refine ⟨eq, Lp.norm_le_norm_of_ae_le ?_⟩
  filter_upwards [eq, hi.2, const.coeFn_toLp] with x e b a
  rw [e, a]
  exact b.trans (Real.le_norm_self _)


variable {E Z : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
    [TopologicalSpace X] [MetricSpace Z]

/-- Positive tests before extraction. The coordinate derivative test must
be representable by a fixed L² vector on the labels. This asks for a change
of density on the chart, without convergence or any proposed limit. -/
def HasL2BlockTests (ν : Measure X) (μ : Measure E) (a : X → Z)
    (w : ℕ → X → ℝ) (B : ℝ) : Prop :=
  ∀ x : X, ∀ C : ℝ, 1 < C →
    ∃ (W : Set X) (c : X → E) (ι : E → X) (U : Set E) (g : E → E →L[ℝ] E →L[ℝ] ℝ),
      IsOpen W ∧ x ∈ W ∧ c x = 0 ∧ ContinuousOn c W ∧ LeftInvOn ι c W ∧
      Measure.QuasiMeasurePreserving c (ν.restrict W) μ ∧
      (∀ y ∈ W, ∀ z ∈ W, dist (c y) (c z) ≤ C * dist (a y) (a z)) ∧
      U ∈ 𝓝 (0 : E) ∧ Continuous g ∧ (∀ v, g 0 v v ≤ ‖v‖ ^ 2) ∧
      (∀ f : Lp ℝ 2 ν, LocallyIntegrable (fun y => f (ι y)) μ) ∧
      ∀ φ : E → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ U →
        (∀ y, 0 ≤ φ y) → (∫ y, φ y ∂μ) = 1 → ∀ v : E,
        ∃ (θ : Lp ℝ 2 ν) (A D δ : ℕ → ℝ),
          (∀ (f : Lp ℝ 2 ν) (h : X → ℝ), f =ᵐ[ν] h →
            (∫ y, fderiv ℝ φ y v * h (ι y) ∂μ) = ⟪θ, f⟫) ∧
          Tendsto A atTop (𝓝 (∫ y, φ y * g y v v ∂μ)) ∧
          Tendsto δ atTop (𝓝 0) ∧ (∀ᶠ i in atTop, D i ≤ B / 8 + δ i) ∧
          ∀ s : ℝ, ∀ᶠ i in atTop,
            0 ≤ A i / 2 + s * (∫ y, fderiv ℝ φ y v * w i (ι y) ∂μ) + 4 * s ^ 2 * D i

/-- Select once, before specifying even the chart. The trace on every
measurable set and all coordinate derivative tests use this subsequence. -/
theorem HasL2BlockTests.extract [TopologicalSpace.SeparableSpace (Lp ℝ 2 ν)]
    {μ : Measure E} {a : X → Z} {w : ℕ → X → ℝ} {B K : ℝ}
    (data : HasL2BlockTests ν μ a w B)
    (hw : ∀ᶠ i in atTop, AEStronglyMeasurable (w i) ν ∧ ∀ᵐ x ∂ν, ‖w i x‖ ≤ K) :
    ∃ (σ : ℕ → ℕ) (u : X → ℝ), StrictMono σ ∧
      HasChartBlockBounds ν μ a (w ∘ σ) u B ∧ Integrable u ν ∧
      (∀ᶠ i in atTop, Integrable (w (σ i)) ν) ∧
      ∀ s, MeasurableSet s →
        Tendsto (fun i => ∫ z in s, w (σ i) z ∂ν) atTop (𝓝 (∫ z in s, u z ∂ν)) := by
  obtain ⟨W, R, lift⟩ := exists_bounded_L2_lift hw
  obtain ⟨σ, f, mono, lim⟩ := exists_inner_subseq
    (w := W) (C := R) (lift.mono fun _ h => h.2)
  have eq : ∀ᶠ i in atTop, W (σ i) =ᵐ[ν] w (σ i) :=
    mono.tendsto_atTop.eventually (lift.mono fun _ h => h.1)
  refine ⟨σ, f, mono, ?_, (Lp.memLp f).integrable (by norm_num), ?_, ?_⟩
  · intro x C hC
    obtain ⟨V, c, ι, U, g, op, mem, zero, cont, inv, quasi, near, hU, hg, h₀, localInt,
      tests⟩ := data x C hC
    refine ⟨V, c, ι, U, g, op, mem, zero, cont, inv, quasi, near, hU, hg, h₀, localInt f, ?_⟩
    intro φ hφ hc hs hp hi v
    obtain ⟨θ, A, D, δ, pair, hA, hδ, last, pos⟩ := tests φ hφ hc hs hp hi v
    refine ⟨A ∘ σ, D ∘ σ, δ ∘ σ, hA.comp mono.tendsto_atTop, ?_, hδ.comp mono.tendsto_atTop,
      mono.tendsto_atTop.eventually last, fun s => mono.tendsto_atTop.eventually (pos s)⟩
    have same := pair f f (Filter.EventuallyEq.rfl)
    simp only [Function.comp_apply]
    rw [same]
    apply (lim θ).congr'
    filter_upwards [eq] with i h
    exact (pair _ _ h).symm
  · filter_upwards [eq] with i h
    exact ((Lp.memLp (W (σ i))).integrable (by norm_num)).congr h
  · intro s hs
    have h := lim (indicatorConstLp 2 hs (measure_ne_top ν s) (1 : ℝ))
    simp_rw [L2.inner_indicatorConstLp_one] at h
    apply h.congr'
    filter_upwards [eq] with i hi
    exact integral_congr_ae (ae_restrict_of_ae hi)

end MeasureTheory
