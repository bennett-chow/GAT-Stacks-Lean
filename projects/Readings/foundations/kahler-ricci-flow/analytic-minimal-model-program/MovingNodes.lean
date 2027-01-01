/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import RicciFlow.Analysis.Elliptic.CentralGrid

/-! # Moving observation times and a single uniform error for a chart -/

open Set Filter
open scoped Topology

/-- Choose one scalar error for the whole testing region, including
the case when that region is empty. Only eventual bounds are needed. -/
theorem TendstoUniformlyOn.exists_abs_error {X I : Type*} {p : Filter I}
    {u : I → X → ℝ} {f : X → ℝ} {K : Set X}
    (lim : TendstoUniformlyOn u f p K) :
    ∃ e : I → ℝ, Tendsto e p (𝓝 0) ∧ ∀ᶠ i in p, ∀ x ∈ K, |u i x - f x| ≤ e i := by
  let A := fun i => insert (0 : ℝ) {r | ∃ x ∈ K, r = |u i x - f x|}
  have zero (i) : (0 : ℝ) ∈ A i := mem_insert _ _
  have bound (ε : ℝ) (he : 0 < ε) : ∀ᶠ i in p, ε ∈ upperBounds (A i) := by
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp lim ε he] with i hi
    rintro a (rfl | ⟨x, hx, rfl⟩)
    · exact he.le
    rw [← Real.dist_eq, dist_comm]
    exact (hi x hx).le
  have bd : ∀ᶠ i in p, BddAbove (A i) := (bound 1 one_pos).mono fun _ h => ⟨1, h⟩
  refine ⟨fun i => sSup (A i), tendsto_order.mpr ⟨?_, ?_⟩, ?_⟩
  · intro a ha
    exact bd.mono fun i hi => ha.trans_le (le_csSup hi (zero i))
  · intro a ha
    filter_upwards [bound _ (half_pos ha)] with i hi
    exact (csSup_le ⟨0, zero i⟩ hi).trans_lt (half_lt_self ha)
  exact bd.mono fun _ hi x hx => le_csSup hi (Or.inr ⟨x, hx, rfl⟩)

namespace MeasureTheory

variable {X Y : Type*} [TopologicalSpace X] [MeasurableSpace X] [TopologicalSpace Y]
  {μ : Measure X} {n : ℕ} {q : X → Y} {g : X → ℝ} {F D : ℝ × X → ℝ}
  {N : ℕ → ℕ} {τ : ℕ → ℕ → ℝ} {u : ℕ → ℕ → X → ℝ} {T b t : ℝ}
  [OpensMeasurableSpace X] [CompactSpace Y] [IsFiniteMeasure μ] [μ.IsOpenPosMeasure]

/-- The chosen nodes can approach the observation time from either
side. The limit is the specified solution, with no subsequence. -/
theorem HasCentralGrids.moving (data : HasCentralGrids μ n q g T b F D N τ u)
    (trace : TendstoUniformly (fun t x => F (t, x)) g (𝓝[>] 0))
    {j : ℕ → ℕ} (inside : ∀ᶠ i in atTop, j i ≤ N i)
    (lim : Tendsto (fun i => τ i (j i)) atTop (𝓝 t)) (pos : 0 < t)
    {K : Set X} (hk : IsCompact K) :
    TendstoUniformlyOn (fun i => u i (j i)) (fun x => F (t, x)) atTop K := by
  have upper : t ≤ T := by
    apply le_of_tendsto lim
    filter_upwards [inside, data.mesh 1 one_pos] with i hi h
    have mono : MonotoneOn (τ i) (Iic (N i)) :=
      (strictMonoOn_Iic_of_lt_succ (fun j hj => (h.2.2 j hj).1)).monotoneOn
    exact (mono hi (mem_Iic.mpr le_rfl) hi).trans h.2.1
  refine Metric.tendstoUniformlyOn_iff.mpr fun ε he => ?_
  obtain ⟨δ, hd, time⟩ :=
    data.regular.values.uniform_time_translation hk pos (upper.trans_lt data.proper) (half_pos he)
  filter_upwards [inside, data.uniform trace hk (half_pos pos) (half_pos he),
    lim.eventually (lt_mem_nhds (half_lt_self pos)), (Metric.tendsto_nhds.mp lim) δ hd]
    with i hi h late close
  intro x hx
  rw [Real.dist_eq] at close
  have flow := time t ⟨le_rfl, le_rfl⟩ x hx _ close
  rw [dist_comm, Real.dist_eq]
  exact (abs_sub_le _ (F (τ i (j i), x)) _).trans_lt
    (by linarith [h _ hi (le_of_lt late) x hx])

end MeasureTheory
