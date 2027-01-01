/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.Topology.MetricSpace.RefinementResidual
import HarmonicMaps.MeasureTheory.SphericalHausdorff
import Mathlib.Analysis.SpecificLimits.Basic


/-!
# Hausdorff nullity of the actual uncovered residual

Available children may be infinite. Finite positive-radius content supplies countability, and
the same
actual point survives in a child ball at every depth. Only terminal pieces at
labels actually reachable from the roots are removed.
No auxiliary terminal centers are included in the residual. The zero-dimensional content case
is handled by emptiness of every child set.

Source: Chow--Jiang--Naber, Chapter9, working v64,
`l:annular_decomp:uncovered_residual`. Only reachable terminal pieces are removed.
-/

open Set Filter Metric MeasureTheory
open scoped Topology ENNReal
noncomputable section

namespace Metric
variable {V : Type*}

private theorem countable_of_finite_positive_radius_content
    (S : Set V) (r : V → ℝ) (k : ℕ)
    (hr : ∀ v ∈ S, 0 < r v)
    (hfinite : ∑' v : S, ENNReal.ofReal (r v) ^ k ≠ ∞) : S.Countable := by
  have hc := Summable.countable_support_ennreal hfinite
  have hs : Function.support (fun v : S => ENNReal.ofReal (r v) ^ k) = Set.univ := by
    ext v
    simp only [Function.mem_support, Set.mem_univ, iff_true]
    exact pow_ne_zero _ (ENNReal.ofReal_pos.mpr (hr v v.property)).ne'
  rw [hs] at hc
  exact Set.countable_univ_iff.mp hc

/-- Nonnegative generation content decays by the actual child-content factor.
Children may be infinite, and repeated labels in distinct branches are counted
only once in each generation; no finite branching hypothesis is required. -/
theorem tsum_refinement_generation_weight_le
    (children : V → Set V) (f : V → ℝ≥0∞) (a : ℝ≥0∞)
    (hcontent : ∀ v, ∑' w : children v, f w ≤ a * f v)
    (n : ℕ) (v : V) :
    (∑' w : refinementMarkers children (id : V → V) (fun _ => ∅) n v, f w) ≤
      a ^ n * f v := by
  induction n generalizing v with
  | zero =>
      change (∑' w : ({v} : Set V), f w) ≤ a ^ 0 * f v
      rw [tsum_singleton v f, pow_zero, one_mul]
  | succ n ih =>
      have hh : (∑' w : ⋃ z ∈ children v,
          refinementMarkers children (id : V → V) (fun _ => ∅) n z, f w) ≤
          a ^ (n + 1) * f v := by
        calc
          (∑' w : ⋃ z ∈ children v,
              refinementMarkers children (id : V → V) (fun _ => ∅) n z, f w) ≤
              ∑' z : children v,
                ∑' w : refinementMarkers children (id : V → V) (fun _ => ∅) n z, f w :=
            ENNReal.tsum_biUnion_le_tsum f (children v) _
          _ ≤ ∑' z : children v, a ^ n * f z := ENNReal.tsum_le_tsum fun z => ih z
          _ = a ^ n * ∑' z : children v, f z := ENNReal.tsum_mul_left
          _ ≤ a ^ n * (a * f v) := mul_le_mul_of_nonneg_left (hcontent v) zero_le
          _ = a ^ (n + 1) * f v := by rw [pow_succ]; ring
      rw [refinementMarkers, Set.empty_union]
      exact hh

private theorem radius_le_of_mem_refinement_generation
    (children : V → Set V) (r : V → ℝ) {q : ℝ} (hq : 0 ≤ q)
    (hshrink : ∀ v w, w ∈ children v → r w ≤ q * r v)
    {n : ℕ} {v w : V}
    (hw : w ∈ refinementMarkers children (id : V → V) (fun _ => ∅) n v) :
    r w ≤ q ^ n * r v := by
  induction n generalizing v with
  | zero =>
      have heq : w = v := hw
      simp only [heq, pow_zero, one_mul, le_refl]
  | succ n ih =>
      rcases hw with hw | hw
      · exact False.elim hw
      · obtain ⟨z, hz, hwz⟩ := mem_iUnion₂.mp hw
        calc
          r w ≤ q ^ n * r z := ih hwz
          _ ≤ q ^ n * (q * r v) :=
            mul_le_mul_of_nonneg_left (hshrink v z hz) (pow_nonneg hq n)
          _ = q ^ (n + 1) * r v := by rw [pow_succ]; ring

variable {X : Type*} [MetricSpace X]

private theorem ediam_ball_le_of_radius_le (p : X) {r R : ℝ} (hrR : r ≤ R) :
    ediam (ball p r) ≤ ENNReal.ofReal (2 * R) := by
  apply Metric.ediam_le_of_forall_dist_le
  intro x hx y hy
  have hxy : dist x y < 2 * r := by
    have hh := dist_triangle x p y
    have hx' : dist x p < r := hx
    have hy' : dist p y < r := by simpa only [mem_ball, dist_comm] using hy
    linarith only [hh, hx', hy']
  linarith only [hxy, hrR]

end Metric

namespace MeasureTheory.Measure
variable {X V : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]

/-- Strictly contracting local covers with decaying child content leave a
Hausdorff-null actual residual in each root ball, removing only reachable terminal
pieces. Positive radii imply the
countability needed for the covers; finite branching is not assumed. -/
theorem hausdorffMeasure_refinement_residual_eq_zero
    (children : V → Set V) (p : V → X) (r : V → ℝ)
    (A : V → Set X) (W : Set X) (k : ℕ)
    (hr : ∀ v, 0 < r v) {q η : ℝ}
    (hq : 0 ≤ q) (hq1 : q < 1) (hη : 0 ≤ η) (hη1 : η < 1)
    (hshrink : ∀ v w, w ∈ children v → r w ≤ q * r v)
    (hcontent : ∀ v, ∑' w : children v, ENNReal.ofReal (r w) ^ k ≤
      ENNReal.ofReal (η * r v ^ k))
    (hcover : ∀ v, W ∩ ball (p v) (r v) ⊆
      A v ∪ ⋃ w ∈ children v, ball (p w) (r w))
    (root : V) :
    hausdorffMeasure (k : ℝ) ((W ∩ ball (p root) (r root)) \
      ⋃ n, ⋃ v ∈ refinementMarkers children (id : V → V) (fun _ => ∅) n root, A v) = 0 := by
  classical
  let a : ℝ≥0∞ := ENNReal.ofReal η
  let f : V → ℝ≥0∞ := fun v => ENNReal.ofReal (r v) ^ k
  have ha : a < 1 := by
    simpa only [ENNReal.ofReal_one] using
      (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hη).mpr hη1
  have hafin : a ≠ ∞ := ENNReal.ofReal_ne_top
  have hcf (v : V) : ∑' w : children v, f w ≤ a * f v := by
    simpa only [a, f, ENNReal.ofReal_mul hη, ENNReal.ofReal_pow (hr v).le] using hcontent v
  by_cases hk : k = 0
  · subst k
    have hchildren (v : V) : children v = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro w hw
      have h1 : (1 : ℝ≥0∞) ≤ ∑' z : children v, f z := by
        simpa only [f, pow_zero] using (ENNReal.le_tsum (f := fun z : children v => f z) ⟨w, hw⟩)
      have hbad : (1 : ℝ≥0∞) ≤ a := by
        simpa only [f, pow_zero, mul_one] using h1.trans (hcf v)
      exact (not_le_of_gt ha) hbad
    have hempty : ((W ∩ ball (p root) (r root)) \
        ⋃ n, ⋃ v ∈ refinementMarkers children (id : V → V) (fun _ => ∅) n root,
          A v) = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      rintro y ⟨hy, hn⟩
      have hc : y ∈ A root := by
        rcases hcover root hy with hterm | hchild
        · exact hterm
        · obtain ⟨w, hw, _⟩ := mem_iUnion₂.mp hchild
          rw [hchildren root] at hw
          exact False.elim hw
      exact hn (mem_iUnion.mpr ⟨0, mem_iUnion₂.mpr ⟨root,
        by simp only [refinementMarkers, id_eq, mem_singleton_iff], hc⟩⟩)
    rw [hempty, measure_empty]
  · let G (n : ℕ) : Set V :=
      refinementMarkers children (id : V → V) (fun _ => ∅) n root
    have hmass (n : ℕ) : ∑' w : G n, f w ≤ a ^ n * f root :=
      Metric.tsum_refinement_generation_weight_le children f a hcf n root
    have hcount (n : ℕ) : (G n).Countable := by
      apply Metric.countable_of_finite_positive_radius_content (G n) r k (fun v _ => hr v)
      have hfin : a ^ n * f root ≠ ∞ := by dsimp only [f]; finiteness
      exact ne_top_of_le_ne_top hfin (hmass n)
    let : ∀ n : ℕ, Countable (G n) := hcount
    let S : Set X := (W ∩ ball (p root) (r root)) \
      ⋃ n, ⋃ v ∈ G n, A v
    have hS (n : ℕ) : S ⊆ ⋃ w : G n, ball (p w) (r w) := by
      rintro y ⟨⟨hyW, hyr⟩, hyA⟩
      have hn (d : ℕ) (v : V) (hv : v ∈ G d) : y ∉ A v := fun hy =>
        hyA (mem_iUnion.mpr ⟨d, mem_iUnion₂.mpr ⟨v, hv, hy⟩⟩)
      obtain ⟨w, hw, _, hyw, _⟩ := Metric.exists_descendant_ball_of_local_cover
        children p r A (fun _ => ∅) W hq hshrink hcover hyW hn hyr n
      exact mem_iUnion.mpr ⟨⟨w, hw⟩, hyw⟩
    have hradius (n : ℕ) (w : G n) : r w ≤ q ^ n * r root :=
      Metric.radius_le_of_mem_refinement_generation children r hq hshrink w.property
    have hdiam (n : ℕ) (w : G n) :
        ediam (ball (p w) (r w)) ≤ ENNReal.ofReal (2 * (q ^ n * r root)) :=
      Metric.ediam_ball_le_of_radius_le (p w) (hradius n w)
    have hdiamlim : Tendsto (fun n : ℕ => ENNReal.ofReal (2 * (q ^ n * r root)))
        atTop (𝓝 0) := by
      have hh : Tendsto (fun n : ℕ => 2 * (q ^ n * r root)) atTop (𝓝 (0 : ℝ)) := by
        simpa only [zero_mul, mul_zero] using
          ((tendsto_pow_atTop_nhds_zero_of_lt_one hq hq1).mul_const (r root)).const_mul 2
      simpa only [ENNReal.ofReal_zero, Function.comp_def] using
        (ENNReal.continuous_ofReal.tendsto 0).comp hh
    have hsum (n : ℕ) :
        (∑' w : G n, ediam (ball (p w) (r w)) ^ (k : ℝ)) ≤
          ((2 : ℝ≥0∞) ^ k * f root) * a ^ n := by
      calc
        (∑' w : G n, ediam (ball (p w) (r w)) ^ (k : ℝ)) ≤
            ∑' w : G n, (2 : ℝ≥0∞) ^ k * f w := by
          apply ENNReal.tsum_le_tsum
          intro w
          have hd := Metric.ediam_ball_le_of_radius_le (p w) (le_refl (r w))
          rw [ENNReal.rpow_natCast]
          have hh := pow_le_pow_left₀ (by positivity :
            (0 : ℝ≥0∞) ≤ ediam (ball (p w) (r w))) hd k
          simpa only [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
            ENNReal.ofReal_ofNat, mul_pow, f] using hh
        _ = (2 : ℝ≥0∞) ^ k * ∑' w : G n, f w := ENNReal.tsum_mul_left
        _ ≤ (2 : ℝ≥0∞) ^ k * (a ^ n * f root) :=
          mul_le_mul_of_nonneg_left (hmass n) zero_le
        _ = ((2 : ℝ≥0∞) ^ k * f root) * a ^ n := by ring
    have hlim : Tendsto (fun n : ℕ => ((2 : ℝ≥0∞) ^ k * f root) * a ^ n)
        atTop (𝓝 0) := by
      have hc : (2 : ℝ≥0∞) ^ k * f root ≠ ∞ := by dsimp only [f]; finiteness
      simpa only [mul_zero] using ENNReal.Tendsto.const_mul
        (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one ha) (Or.inr hc)
    have hH := hausdorffMeasure_le_liminf_tsum (k : ℝ) S
      (fun n : ℕ => ENNReal.ofReal (2 * (q ^ n * r root))) hdiamlim
      (fun n (w : G n) => ball (p w) (r w))
      (Eventually.of_forall hdiam) (Eventually.of_forall hS)
    exact le_antisymm (hH.trans
      ((Filter.liminf_le_liminf (Eventually.of_forall hsum)).trans_eq hlim.liminf_eq)) zero_le

/-- A finite root cover leaves the SAME uncovered subset of W null. Auxiliary
terminal centers are not inserted into this residual, including when k=0. -/
theorem hausdorffMeasure_forest_residual_eq_zero
    (children : V → Set V) (roots : Finset V) (p : V → X) (r : V → ℝ)
    (A : V → Set X) (W : Set X) (k : ℕ)
    (hr : ∀ v, 0 < r v) {q η : ℝ}
    (hq : 0 ≤ q) (hq1 : q < 1) (hη : 0 ≤ η) (hη1 : η < 1)
    (hshrink : ∀ v w, w ∈ children v → r w ≤ q * r v)
    (hcontent : ∀ v, ∑' w : children v, ENNReal.ofReal (r w) ^ k ≤
      ENNReal.ofReal (η * r v ^ k))
    (hcover : ∀ v, W ∩ ball (p v) (r v) ⊆
      A v ∪ ⋃ w ∈ children v, ball (p w) (r w))
    (hroots : W ⊆ ⋃ v ∈ roots, ball (p v) (r v)) :
    hausdorffMeasure (k : ℝ) (W \
      ⋃ root ∈ roots, ⋃ n,
        ⋃ v ∈ refinementMarkers children (id : V → V) (fun _ => ∅) n root, A v) = 0 := by
  let T (root : V) : Set X := ⋃ n,
    ⋃ v ∈ refinementMarkers children (id : V → V) (fun _ => ∅) n root, A v
  have hsub : (W \ ⋃ root ∈ roots, T root) ⊆
      ⋃ root ∈ roots, ((W ∩ ball (p root) (r root)) \ T root) := by
    rintro y ⟨hyW, hyA⟩
    obtain ⟨v, hv, hyv⟩ := mem_iUnion₂.mp (hroots hyW)
    exact mem_iUnion₂.mpr ⟨v, hv, ⟨⟨hyW, hyv⟩,
      fun hy => hyA (mem_iUnion₂.mpr ⟨v, hv, hy⟩)⟩⟩
  apply measure_mono_null hsub
  exact (measure_biUnion_null_iff roots.countable_toSet).mpr fun v _ =>
    hausdorffMeasure_refinement_residual_eq_zero children p r A W k hr hq hq1
      hη hη1 hshrink hcontent hcover v

end MeasureTheory.Measure
end

section
/-!
# Total weight of reachable refinement states

This sums its public
actual-generation bound. Repeated states across roots or depths are counted
only once on the left. No countability or finiteness assumption is needed.
-/

open Set Metric
open scoped ENNReal
noncomputable section
namespace Metric

/-- Actual child-content decay bounds the total content of all states reachable
from finitely many roots. The geometric-series coefficient is left extended,
so the assertion also applies when the series or the root content diverges. -/
theorem tsum_refinement_reachable_weight_le {V : Type*}
    (children : V → Set V) (roots : Finset V) (f : V → ℝ≥0∞) (a : ℝ≥0∞)
    (hc : ∀ v, ∑' w : children v, f w ≤ a * f v) :
    (∑' v : ⋃ root ∈ roots, ⋃ m,
      refinementMarkers children (id : V → V) (fun _ => ∅) m root, f v) ≤
        (∑' m : ℕ, a ^ m) * ∑' root : roots, f root := by
  let G (m : ℕ) (root : V) :=
    refinementMarkers children (id : V → V) (fun _ => ∅) m root
  calc
    (∑' v : ⋃ root ∈ roots, ⋃ m, G m root, f v) ≤
        ∑' root : roots, ∑' v : ⋃ m, G m root, f v :=
      ENNReal.tsum_biUnion_le_tsum f (roots : Set V) (fun root => ⋃ m, G m root)
    _ ≤ ∑' root : roots, ∑' m, ∑' v : G m root, f v :=
      ENNReal.tsum_le_tsum fun root => ENNReal.tsum_iUnion_le_tsum f (fun m => G m root)
    _ ≤ ∑' root : roots, ∑' m, a ^ m * f root := by
      apply ENNReal.tsum_le_tsum
      intro root
      exact ENNReal.tsum_le_tsum fun m =>
        tsum_refinement_generation_weight_le children f a hc m root
    _ = (∑' m : ℕ, a ^ m) * ∑' root : roots, f root := by
      simp_rw [ENNReal.tsum_mul_right]
      exact ENNReal.tsum_mul_left

end Metric
end

end
