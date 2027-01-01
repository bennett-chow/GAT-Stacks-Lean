/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import RicciFlow.Analysis.Convex.TentSlope
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.MeasureTheory.Measure.OpenPos

/-! # Traces of weak limits of tent averages

Testing on indicators suffices. In particular no choice of a pointwise convergent
subsequence is required. The filter for the mesh may change with time.
-/

open MeasureTheory Filter Set
open scoped Topology

variable {X ι : Type*} [TopologicalSpace X] [MeasurableSpace X]
    {μ : Measure X} [IsFiniteMeasure μ] [μ.IsOpenPosMeasure]
    {l : Filter ι} [l.NeBot]

namespace MeasureTheory

/-- Pass uniform bounds to a continuous representative. The measure needs to
see every nonempty open set, including those near the deleted locus. -/
theorem abs_sub_le_of_tendsto_setIntegral {w H : X → ℝ} {v : ι → X → ℝ} {C : ℝ}
    (hw : Continuous w) (hH : Continuous H)
    (iw : Integrable w μ) (iH : Integrable H μ) (iv : ∀ᶠ i in l, Integrable (v i) μ)
    (hlim : ∀ s, MeasurableSet s →
      Tendsto (fun i => ∫ x in s, v i x ∂μ) l (𝓝 (∫ x in s, w x ∂μ)))
    (bound : ∀ᶠ i in l, ∀ x, |v i x - H x| ≤ C) :
    ∀ x, |w x - H x| ≤ C := by
  have lo : (fun x => H x - C) ≤ᵐ[μ] w := by
    refine ae_le_of_forall_setIntegral_le (iH.sub (integrable_const C)) iw ?_
    intro s hs _
    apply ge_of_tendsto (hlim s hs)
    filter_upwards [iv, bound] with i hi h
    refine setIntegral_mono (iH.sub (integrable_const C)).integrableOn hi.integrableOn ?_
    intro x
    change H x - C ≤ v i x
    linarith [(abs_le.mp (h x)).1]
  have hi : w ≤ᵐ[μ] (fun x => H x + C) := by
    refine ae_le_of_forall_setIntegral_le iw (iH.add (integrable_const C)) ?_
    intro s hs _
    apply le_of_tendsto (hlim s hs)
    filter_upwards [iv, bound] with i hi h
    refine setIntegral_mono hi.integrableOn (iH.add (integrable_const C)).integrableOn ?_
    intro x
    change v i x ≤ H x + C
    linarith [(abs_le.mp (h x)).2]
  have almost : ∀ᵐ x ∂μ, |w x - H x| ≤ C := by
    filter_upwards [lo, hi] with x a b
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have closed := isClosed_le (hw.sub hH).abs (continuous_const (y := C))
  intro x
  exact closed.closure_subset (μ.dense_of_ae almost x)

end MeasureTheory

namespace Real

/-- Uniform error at fixed time for a weak limit of convex tent averages.
Only values of the family, not its parameter derivatives, are compared. -/
theorem abs_sub_le_of_weak_tentSlope {w H F : X → ℝ} {u : ι → X → ℝ → ℝ}
    {d : ι → ℝ} {B D e : ℝ} (hD : 0 < D) (hB : 0 ≤ B)
    (hd : Tendsto d l (𝓝 0)) (hp : ∀ᶠ i in l, 0 < d i)
    (data : ∀ᶠ i in l, ∀ x, ConvexOn ℝ (Icc (-D) D) (u i x) ∧
      ContinuousOn (u i x) (Icc (-D) D) ∧
      ∀ r ∈ Icc (-D) D, |u i x r - F x - r * H x| ≤ B * r ^ 2 / 4 + e)
    (hw : Continuous w) (hH : Continuous H) (iw : Integrable w μ) (iH : Integrable H μ)
    (iv : ∀ᶠ i in l, Integrable (fun x => tentSlope (u i x) (d i)) μ)
    (hlim : ∀ s, MeasurableSet s →
      Tendsto (fun i => ∫ x in s, tentSlope (u i x) (d i) ∂μ) l (𝓝 (∫ x in s, w x ∂μ))) :
    ∀ x, |w x - H x| ≤ B * D + 4 * e / D := by
  refine abs_sub_le_of_tendsto_setIntegral hw hH iw iH iv hlim ?_
  filter_upwards [hp, hd.eventually (gt_mem_nhds (half_pos hD)), data] with i hi hsmall hu
  intro x
  obtain ⟨conv, cont, err⟩ := hu x
  exact conv.abs_tentSlope_sub_le cont hi hsmall hB err

omit [TopologicalSpace X] [MeasurableSpace X] in
/-- Uniform trace in the time variable. First hold the chord radius fixed
and pass in time, then shrink the radius. -/
theorem eventually_tent_trace {T : Type*} {p : Filter T} {w : T → X → ℝ} {H : X → ℝ}
    {e : T → ℝ} {B R : ℝ} (hR : 0 < R) (he : Tendsto e p (𝓝 0))
    (h : ∀ D : ℝ, 0 < D → D ≤ R →
      ∀ᶠ t in p, ∀ x, |w t x - H x| ≤ B * D + 4 * e t / D)
    {ε : ℝ} (hε : 0 < ε) : ∀ᶠ t in p, ∀ x, |w t x - H x| < ε := by
  have hsmall : Tendsto (fun D : ℝ => B * D) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((show Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) from
      nhdsWithin_le_nhds).const_mul B)
  have pos : ∀ᶠ D : ℝ in 𝓝[>] 0, 0 < D := self_mem_nhdsWithin
  have small : ∀ᶠ D : ℝ in 𝓝[>] 0, D < R := mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hR)
  obtain ⟨D, hD, hDR, hεD⟩ := (pos.and (small.and
    (hsmall.eventually (gt_mem_nhds hε)))).exists
  have lim : Tendsto (fun t => B * D + 4 * e t / D) p (𝓝 (B * D)) := by
    simpa using (((he.const_mul 4).div_const D).const_add (B * D))
  filter_upwards [h D hD (le_of_lt hDR), lim.eventually (gt_mem_nhds hεD)] with t a b
  exact fun x => (a x).trans_lt b

end Real

namespace Real

/-- A terminal upper support and uniform convergence of the values at the
initial face determine the trace of *any* continuous weak limit of the tents.
The mesh subsequence and all widths can be chosen separately for each time. -/
theorem tendstoUniformly_of_weak_tentSlope {T : Type*} {p : Filter T}
    {w : T → X → ℝ} {H : X → ℝ} {ψ : X → ℝ → ℝ} {u : T → ι → X → ℝ → ℝ}
    {e : T → ℝ} {d : T → ι → ℝ} {B R : ℝ} (hB : 0 ≤ B) (hR : 0 < R)
    (hH : Continuous H) (iH : Integrable H μ)
    (terminal : ∀ x, ConvexOn ℝ (Icc (-R) R) (ψ x) ∧
      ∀ r ∈ Icc (-R) R, ψ x r ≤ ψ x 0 + r * H x + B * r ^ 2 / 4)
    (he : Tendsto e p (𝓝 0))
    (data : ∀ᶠ t in p, Continuous (w t) ∧ Integrable (w t) μ ∧
      Tendsto (d t) l (𝓝 0) ∧ (∀ᶠ i in l, 0 < d t i) ∧
      (∀ᶠ i in l, ∀ x, ConvexOn ℝ (Icc (-R) R) (u t i x) ∧
        ContinuousOn (u t i x) (Icc (-R) R) ∧
        ∀ r ∈ Icc (-R) R, |u t i x r - ψ x r| ≤ e t) ∧
      (∀ᶠ i in l, Integrable (fun x => tentSlope (u t i x) (d t i)) μ) ∧
      ∀ s, MeasurableSet s →
        Tendsto (fun i => ∫ x in s, tentSlope (u t i x) (d t i) ∂μ) l
          (𝓝 (∫ x in s, w t x ∂μ))) :
    TendstoUniformly w H p := by
  apply Metric.tendstoUniformly_iff.mpr
  intro ε hε
  simp only [Real.dist_eq, abs_sub_comm (H _)]
  apply eventually_tent_trace (B := B) hR he _ hε
  intro D hD hDR
  filter_upwards [data] with t ht
  obtain ⟨hw, iw, hd, hp, nodes, iv, hlim⟩ := ht
  refine abs_sub_le_of_weak_tentSlope (F := fun x => ψ x 0)
    hD hB hd hp ?_ hw hH iw iH iv hlim
  filter_upwards [nodes] with i hi
  intro x
  obtain ⟨conv, cont, err⟩ := hi x
  have sub := Icc_subset_Icc (neg_le_neg hDR) hDR
  refine ⟨conv.subset sub (convex_Icc _ _), cont.mono sub, ?_⟩
  intro r hr
  obtain ⟨a, b⟩ := abs_le.mp (err r (sub hr))
  obtain ⟨c, h⟩ := terminal x
  have lower := c.affine_le_of_quadratic_upper h r (sub hr)
  have upper := h r (sub hr)
  exact abs_le.mpr ⟨by linarith, by linarith⟩

end Real
