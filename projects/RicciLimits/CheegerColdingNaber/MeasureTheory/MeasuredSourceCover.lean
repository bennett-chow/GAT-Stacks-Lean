/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.MeasureTheory.SourceConditionalStrip
import CheegerColdingNaber.MeasureTheory.AnisotropicCover
import CheegerColdingNaber.Topology.MetricSpace.SourceProductCover
import CheegerColdingNaber.Topology.MetricSpace.L2Product

/-! Fixed finite source covers from the original weighted product approximation maps.
Weak convergence supplies positive source masses and uniform conditional strips,
while bounded distortion supplies full source-ball coverage and geometric buffers. -/

noncomputable section
open Set Metric Filter MeasureTheory WithLp
open scoped ENNReal NNReal ProbabilityTheory Topology
namespace MeasureTheory
variable {Y : Type*} [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y] [Nonempty Y]
  [MeasurableSpace (WithLp 2 (ℝ × Y))] [BorelSpace (WithLp 2 (ℝ × Y))]

/-- Original weighted L2-product maps give positive finite source boxes
and compact-uniform strips. -/
theorem eventually_source_l2Product_conditional_strip_lt_uniform_on_compact
    (ν : Measure (WithLp 2 (ℝ × Y))) (η : Measure Y) [SFinite η]
    (hprod : ν.map (ofLp : WithLp 2 (ℝ × Y) → ℝ × Y) = volume.prod η)
    {μs : ℕ → FiniteMeasure (WithLp 2 (ℝ × Y))} {μ : FiniteMeasure (WithLp 2 (ℝ × Y))}
    (hconv : Tendsto μs atTop (𝓝 μ))
    {W : Set (WithLp 2 (ℝ × Y))} (hrestrict : (μ : Measure _) = ν.restrict W)
    (S : Set Y) (hS : MeasurableSet S) (hS0 : η S ≠ 0) (hSfin : η S ≠ ⊤)
    (a L : ℝ) (hL : 0 < L)
    (hfront : (volume.prod η) (frontier (Ioo (a - L) (a + L) ×ˢ S)) = 0)
    (hsub : (ofLp : WithLp 2 (ℝ × Y) → ℝ × Y) ⁻¹'
      (Ioo (a - L) (a + L) ×ˢ S) ⊆ W)
    (X : ℕ → Type*) [∀ i, MeasurableSpace (X i)] (ρ : ∀ i, Measure (X i))
    (D : ∀ i, Set (X i)) (F : ∀ i, X i → WithLp 2 (ℝ × Y))
    (hF : ∀ i, Measurable (F i))
    (w : ℕ → ℝ≥0∞) (hw0 : ∀ i, w i ≠ 0) (hwfin : ∀ i, w i ≠ ⊤)
    (hmap : ∀ i, (μs i : Measure _) = w i • ((ρ i).restrict (D i)).map (F i))
    {K : Set ℝ} (hK : IsCompact K) (r : ℝ) (hr : 0 ≤ r) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in atTop,
      let A := D i ∩ (fun x => ofLp (F i x)) ⁻¹' (Ioo (a - L) (a + L) ×ˢ S)
      ρ i A ≠ 0 ∧ ρ i A ≠ ⊤ ∧ ∀ t ∈ K,
        (ρ i)[|A] {x | |(F i x).fst - t| ≤ r} < ENNReal.ofReal (r / L + ε) := by
  let h := homeomorphProd (2 : ℝ≥0∞) ℝ Y
  have hf : Measurable (ofLp : WithLp 2 (ℝ × Y) → ℝ × Y) := h.continuous.measurable
  have hemb : MeasurableEmbedding (ofLp : WithLp 2 (ℝ × Y) → ℝ × Y) :=
    h.measurableEmbedding
  have hweak : Tendsto (fun i => (μs i).map (ofLp : WithLp 2 (ℝ × Y) → ℝ × Y))
      atTop (𝓝 (μ.map (ofLp : WithLp 2 (ℝ × Y) → ℝ × Y))) :=
    (FiniteMeasure.continuous_map h.continuous).continuousAt.tendsto.comp hconv
  have hlocal : ((μ.map (ofLp : WithLp 2 (ℝ × Y) → ℝ × Y)) : Measure (ℝ × Y)).restrict
      (Ioo (a - L) (a + L) ×ˢ S) =
      (volume.prod η).restrict (Ioo (a - L) (a + L) ×ˢ S) := by
    rw [FiniteMeasure.toMeasure_map, hrestrict, Measure.restrict_map hf
      (measurableSet_Ioo.prod hS), Measure.restrict_restrict_of_subset hsub,
      ← Measure.restrict_map hf (measurableSet_Ioo.prod hS), hprod]
  have hnull : ((μ.map (ofLp : WithLp 2 (ℝ × Y) → ℝ × Y)) : Measure (ℝ × Y))
      (frontier (Ioo (a - L) (a + L) ×ˢ S)) = 0 := by
    rw [FiniteMeasure.toMeasure_map, hrestrict, hemb.map_apply,
      Measure.restrict_apply (hf isClosed_frontier.measurableSet)]
    apply measure_mono_null inter_subset_left
    have hh := congrArg (fun m : Measure (ℝ × Y) =>
      m (frontier (Ioo (a - L) (a + L) ×ˢ S))) hprod
    rw [hemb.map_apply, hfront] at hh
    exact hh
  have hmap' (i : ℕ) :
      (((μs i).map (ofLp : WithLp 2 (ℝ × Y) → ℝ × Y)) : Measure (ℝ × Y)) =
        w i • ((ρ i).restrict (D i)).map (fun x => ofLp (F i x)) := by
    rw [FiniteMeasure.toMeasure_map, hmap i, Measure.map_smul _ hf.aemeasurable,
      Measure.map_map hf (hF i)]
    rfl
  exact eventually_source_conditional_product_strip_lt_uniform_on_compact
    η S hS hS0 hSfin hweak a L hL hnull (c := 1) (by norm_num) (by norm_num)
    (by simpa only [one_smul] using hlocal) X ρ D (fun i x => ofLp (F i x))
    (fun i => hf.comp (hF i)) w hw0 hwfin hmap' hK r hr hε
end MeasureTheory

namespace MeasureTheory
variable {Y : Type*} [MetricSpace Y] [ProperSpace Y] [MeasurableSpace Y] [BorelSpace Y]
  [MeasurableSpace (WithLp 2 (ℝ × Y))] [BorelSpace (WithLp 2 (ℝ × Y))]

open Classical in
/-- A fixed continuity cover of a measured Euclidean product pulls back to one
finite family of positive source sets, with uniform endpoint strip estimates
and geometric buffers eventually valid simultaneously for every member. -/
theorem exists_finite_source_product_cover_of_weak_convergence
    (ν : Measure (WithLp 2 (ℝ × Y))) (η : Measure Y) [SFinite η]
    [Measure.IsOpenPosMeasure η] [IsFiniteMeasureOnCompacts η]
    (hprod : ν.map (ofLp : WithLp 2 (ℝ × Y) → ℝ × Y) = volume.prod η)
    (O : WithLp 2 (ℝ × Y)) {ρ L r R : ℝ}
    (hr : 0 < r) (hrL : r ≤ L) (hLρ : L < ρ / 12) (hR : 3 * ρ ≤ R)
    {D : ℝ≥0}
    (hgrowth : ∀ y, η (closedBall y (7 * r / 2)) ≤
      (D : ℝ≥0∞) * η (closedBall y (r / 6)))
    {μs : ℕ → FiniteMeasure (WithLp 2 (ℝ × Y))} {μ : FiniteMeasure (WithLp 2 (ℝ × Y))}
    (hconv : Tendsto μs atTop (𝓝 μ))
    (hrestrict : (μ : Measure _) = ν.restrict (ball O R))
    (X : ℕ → Type*) [∀ i, PseudoMetricSpace (X i)] [∀ i, MeasurableSpace (X i)]
    (σ : ∀ i, Measure (X i)) (o : ∀ i, X i)
    (W : ∀ i, Set (X i)) (hWm : ∀ i, MeasurableSet (W i))
    (hW : ∀ i, ball (o i) (3 * ρ) ⊆ W i)
    (F : ∀ i, X i → WithLp 2 (ℝ × Y)) (hF : ∀ i, Measurable (F i))
    (hFo : ∀ i, F i (o i) = O)
    (e : ℕ → ℝ) (he : Tendsto e atTop (𝓝 0))
    (hdist : ∀ i, ∀ x ∈ W i, ∀ y ∈ W i, |dist x y - dist (F i x) (F i y)| ≤ e i)
    (w : ℕ → ℝ≥0∞) (hw0 : ∀ i, w i ≠ 0) (hwfin : ∀ i, w i ≠ ⊤)
    (hmap : ∀ i, (μs i : Measure _) = w i • ((σ i).restrict (W i)).map (F i))
    {δ ζ : ℝ} (hδ : 0 ≤ δ) (hζ : 0 < ζ) :
    ∃ (s : Finset (ℝ × Y)) (τ : ℝ × Y → ℝ),
      (∀ z ∈ s, τ z ∈ Ioo (r / 2) r ∧ η (ball z.2 (τ z)) ≠ 0 ∧
        η (ball z.2 (τ z)) ≠ ⊤ ∧
        (volume.prod η) (frontier (Ioo (z.1 - L) (z.1 + L) ×ˢ ball z.2 (τ z))) = 0) ∧
      ∀ᶠ i in atTop,
        let A := fun z : ℝ × Y => W i ∩ (fun x => ofLp (F i x)) ⁻¹'
          (Ioo (z.1 - L) (z.1 + L) ×ˢ ball z.2 (τ z))
        let V := fun z : ℝ × Y => W i ∩ (fun x => ofLp (F i x)) ⁻¹'
          (Icc (z.1 - 3 * L) (z.1 + 3 * L) ×ˢ closedBall z.2 (3 * r))
        ball (o i) ρ ⊆ ⋃ z ∈ s, A z ∧
          (∀ z ∈ s, MeasurableSet (A z) ∧ MeasurableSet (V z) ∧
            σ i (A z) ≠ 0 ∧ σ i (A z) ≠ ⊤ ∧ A z ⊆ V z ∧ V z ⊆ ball (o i) (3 * ρ) ∧
            (∀ x ∈ A z, ∀ y ∈ A z, dist x y < 5 * L ∧
              dist (F i x).snd (F i y).snd < 2 * r) ∧
            (∀ x ∈ A z, ball x (6 * L) ⊆ ball (o i) (5 * ρ)) ∧
            ∀ x ∈ A z, (σ i)[|A z] {y | |(F i y).fst - (F i x).fst| ≤ δ} <
              ENNReal.ofReal (δ / L + ζ)) ∧
          ∀ x, ((s.filter (fun z => x ∈ V z)).card : ℝ≥0∞) ≤ 441 * (D : ℝ≥0∞) ^ 2 := by
  classical
  let : Nonempty Y := ⟨O.snd⟩
  have hL : 0 < L := hr.trans_le hrL
  have hK : IsCompact (ofLp '' closedBall O (9 * ρ / 8)) :=
    (isCompact_closedBall _ _).image (homeomorphProd (2 : ℝ≥0∞) ℝ Y).continuous
  obtain ⟨s, τ, hs, hτ, hcover, hover⟩ :=
    exists_finite_anisotropic_continuity_cover η hK hL hr hgrowth
  have hτr : ∀ z ∈ s, τ z ≤ r := fun z hz => (hτ z hz).1.2.le
  have htarget := preimage_product_cover_geometry_of_distortion O hr hrL hLρ
    (ε := 0) hL s τ hτr hs hcover hover id O univ (subset_univ _) rfl
    (by intro x _ y _; simp)
  have hsub (z : ℝ × Y) (hz : z ∈ s) :
      (ofLp : WithLp 2 (ℝ × Y) → ℝ × Y) ⁻¹'
        (Ioo (z.1 - L) (z.1 + L) ×ˢ ball z.2 (τ z)) ⊆ ball O R := by
    intro x hx
    exact ball_subset_ball hR ((htarget.2.1 z hz).2.1 ((htarget.2.1 z hz).1 ⟨mem_univ x, hx⟩))
  have hboxes : ∀ᶠ i in atTop, ∀ z ∈ s,
      let A := W i ∩ (fun x => ofLp (F i x)) ⁻¹'
        (Ioo (z.1 - L) (z.1 + L) ×ˢ ball z.2 (τ z))
      σ i A ≠ 0 ∧ σ i A ≠ ⊤ ∧ ∀ t ∈ Icc (z.1 - L) (z.1 + L),
        (σ i)[|A] {y | |(F i y).fst - t| ≤ δ} < ENNReal.ofReal (δ / L + ζ) := by
    apply (eventually_all_finset s).mpr
    intro z hz
    exact eventually_source_l2Product_conditional_strip_lt_uniform_on_compact ν η hprod
      hconv hrestrict (ball z.2 (τ z)) measurableSet_ball (hτ z hz).2.1
      (hτ z hz).2.2.1 z.1 L hL (hτ z hz).2.2.2 (hsub z hz)
      X σ W F hF w hw0 hwfin hmap isCompact_Icc δ hδ hζ
  refine ⟨s, τ, hτ, ?_⟩
  filter_upwards [hboxes, he.eventually (gt_mem_nhds hL)] with i hi hei
  have hgeom := preimage_product_cover_geometry_of_distortion O hr hrL hLρ hei
    s τ hτr hs hcover hover (F i) (o i) (W i) (hW i) (hFo i) (hdist i)
  have hFi : Measurable (fun x => ofLp (F i x)) :=
    (homeomorphProd (2 : ℝ≥0∞) ℝ Y).continuous.measurable.comp (hF i)
  refine ⟨hgeom.1, ?_, hgeom.2.2⟩
  intro z hz
  have hzgeom := hgeom.2.1 z hz
  refine ⟨(hWm i).inter (hFi (measurableSet_Ioo.prod measurableSet_ball)),
    (hWm i).inter (hFi (measurableSet_Icc.prod measurableSet_closedBall)),
    (hi z hz).1, (hi z hz).2.1, hzgeom.1, hzgeom.2.1, hzgeom.2.2.1,
    hzgeom.2.2.2, ?_⟩
  intro x hx
  exact (hi z hz).2.2 (F i x).fst ⟨hx.2.1.1.le, hx.2.1.2.le⟩
end MeasureTheory
