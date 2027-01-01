/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted lower estimate for the prescribed trace on a resolution.
-/
import CentralSecant
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Measure.OpenPos

/-! # The lower trace estimate on the compact resolution

First extend each fixed concavity inequality by spatial continuity.
An almost everywhere convergent sequence then gives the chord on a
dense set, and a second use of continuity gives it at every point.
Only one positive slice is needed for the uniform bound.
-/

open Set Filter MeasureTheory
open scoped Topology

namespace MMPCheck

variable {M : Type*} [TopologicalSpace M] {Ω : Set M}
    {T d : ℝ} {F : ℝ → M → ℝ} {U : M → ℝ}

private theorem resolution_concavity (hΩ : Dense Ω)
    (hF : ∀ t ∈ Ioo 0 T, Continuous (F t))
    (hc : ∀ x ∈ Ω, ConcaveOn ℝ (Ioo 0 T) (fun t => F t x - d * t * Real.log t))
    (x : M) : ConcaveOn ℝ (Ioo 0 T) (fun t => F t x - d * t * Real.log t) := by
  let Q := fun t x => F t x - d * t * Real.log t
  have hQ : ∀ t ∈ Ioo 0 T, Continuous (Q t) := fun t ht =>
    (hF t ht).sub continuous_const
  have hI : Convex ℝ (Ioo 0 T) := convex_Ioo 0 T
  refine ⟨hI, ?_⟩
  intro s hs t ht a b ha hb hab
  have hst := hI hs ht ha hb hab
  exact le_on_closure (s := Ω)
    (f := fun y => a • Q s y + b • Q t y) (g := Q (a • s + b • t))
    (fun y hy => (hc y hy).2 hs ht ha hb hab)
    (((hQ s hs).const_smul a).add ((hQ t ht).const_smul b)).continuousOn
    (hQ _ hst).continuousOn (hΩ x)

variable [MeasurableSpace M] {μ : Measure M} [μ.IsOpenPosMeasure]

/-- The time chord from the prescribed potential U to the slice at b,
multiplied by b. In real Ricci time d is twice the complex dimension.
Subtracting the affine term d t does not affect concavity. -/
theorem resolution_chord (hΩ : Dense Ω) (hU : Continuous U)
    (hF : ∀ t ∈ Ioo 0 T, Continuous (F t))
    (hc : ∀ x ∈ Ω, ConcaveOn ℝ (Ioo 0 T) (fun t => F t x - d * t * Real.log t))
    (trace : TendstoInMeasure μ F (𝓝[>] 0) U)
    {b t : ℝ} (ht : 0 < t) (htb : t < b) (hbT : b < T) (x : M) :
    (b - t) * U x + t * F b x + d * b * t * Real.log (t / b) ≤ b * F t x := by
  obtain ⟨a, ha, hu⟩ := trace.exists_seq_tendsto_ae'
  have hd := Measure.dense_of_ae hu
  have hb := hF b ⟨ht.trans htb, hbT⟩
  have htime := hF t ⟨ht, htb.trans hbT⟩
  exact le_on_closure (s := {y | Tendsto (fun i => F (a i) y) atTop (𝓝 (U y))})
    (f := fun y => (b - t) * U y + t * F b y + d * b * t * Real.log (t / b))
    (g := fun y => b * F t y)
    (fun y hy => central_chord (F := fun s => F s y) (u := U y) ht htb hbT
      (resolution_concavity hΩ hF hc y) ha hy)
    (((continuous_const.mul hU).add (continuous_const.mul hb)).add continuous_const).continuousOn
    (continuous_const.mul htime).continuousOn (hd x)

/-- For each tolerance, the lower estimate holds at every point for
all sufficiently small positive times. No value of F at zero is used. -/
theorem resolution_uniform_lower [CompactSpace M] (hT : 0 < T) (hΩ : Dense Ω)
    (hU : Continuous U) (hF : ∀ t ∈ Ioo 0 T, Continuous (F t))
    (hc : ∀ x ∈ Ω, ConcaveOn ℝ (Ioo 0 T) (fun t => F t x - d * t * Real.log t))
    (trace : TendstoInMeasure μ F (𝓝[>] 0) U) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ x, U x - F t x ≤ ε := by
  obtain ⟨b, hb, hbT⟩ := exists_between hT
  obtain ⟨K, hK⟩ := isCompact_univ.bddAbove_image
    (hU.sub (hF b ⟨hb, hbT⟩)).continuousOn
  intro ε hε
  have hlim := scalarShift_tendsto (-(d * b)) (K + d * b * Real.log b)
  filter_upwards [Ioo_mem_nhdsGT hb, hlim.eventually (gt_mem_nhds (mul_pos hb hε))]
    with t ht herr
  intro x
  have hch := resolution_chord hΩ hU hF hc trace ht.1 ht.2 hbT x
  rw [Real.log_div ht.1.ne' hb.ne'] at hch
  have hx : U x - F b x ≤ K := hK ⟨x, mem_univ _, rfl⟩
  have he : b * (U x - F t x) ≤ scalarShift (-(d * b)) (K + d * b * Real.log b) t := by
    unfold scalarShift
    linarith only [hch, mul_le_mul_of_nonneg_left hx ht.1.le]
  exact le_of_mul_le_mul_left (he.trans (le_of_lt herr)) hb

/-- Apply the lower estimate directly to the prescribed L¹ trace. -/
theorem resolution_uniform_lower_of_L1 [CompactSpace M] (hT : 0 < T) (hΩ : Dense Ω)
    (hU : Continuous U) (hF : ∀ t ∈ Ioo 0 T, Continuous (F t))
    (hc : ∀ x ∈ Ω, ConcaveOn ℝ (Ioo 0 T) (fun t => F t x - d * t * Real.log t))
    (trace : Tendsto (fun t => eLpNorm (F t - U) 1 μ) (𝓝[>] 0) (𝓝 0)) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ x, U x - F t x ≤ ε :=
  resolution_uniform_lower hT hΩ hU hF hc (tendstoInMeasure_of_tendsto_eLpNorm one_ne_zero trace)

end MMPCheck
