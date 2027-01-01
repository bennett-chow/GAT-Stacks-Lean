import Mathlib.Topology.MetricSpace.Bounded

open Set
open scoped ENNReal

namespace Metric

theorem ediam_image_le_of_edist_le
    {X Y : Type*} [PseudoEMetricSpace Y] {f g : X → Y} {s : Set X} {ε : ℝ≥0∞}
    (hfg : ∀ x ∈ s, edist (f x) (g x) ≤ ε) :
    ediam (f '' s) ≤ ediam (g '' s) + 2 * ε := by
  apply ediam_image_le_iff.mpr
  intro x hx y hy
  calc
    edist (f x) (f y) ≤ edist (f x) (g x) + edist (g x) (g y) +
        edist (g y) (f y) := edist_triangle4 _ _ _ _
    _ ≤ ε + ediam (g '' s) + ε := add_le_add
      (add_le_add (hfg x hx) (edist_le_ediam_of_mem (mem_image_of_mem g hx)
        (mem_image_of_mem g hy))) (by simpa only [edist_comm] using hfg y hy)
    _ = ediam (g '' s) + 2 * ε := by rw [two_mul]; ac_rfl

theorem diam_image_le_of_dist_le
    {X Y : Type*} [PseudoMetricSpace Y] {f g : X → Y} {s : Set X} {ε : ℝ}
    (hε : 0 ≤ ε) (hg : Bornology.IsBounded (g '' s))
    (hfg : ∀ x ∈ s, dist (f x) (g x) ≤ ε) :
    diam (f '' s) ≤ diam (g '' s) + 2 * ε := by
  have h := ediam_image_le_of_edist_le (f := f) (g := g) (s := s)
    (ε := ENNReal.ofReal ε) (fun x hx => by
      simpa only [edist_dist] using ENNReal.ofReal_le_ofReal (hfg x hx))
  have htwo : (2 : ℝ≥0∞) * ENNReal.ofReal ε ≠ ⊤ :=
    ENNReal.mul_ne_top (by norm_num) ENNReal.ofReal_ne_top
  have hfinite : ediam (g '' s) + 2 * ENNReal.ofReal ε ≠ ⊤ :=
    ENNReal.add_ne_top.mpr ⟨hg.ediam_ne_top, htwo⟩
  have hreal := ENNReal.toReal_mono hfinite h
  simpa only [diam, ENNReal.toReal_add hg.ediam_ne_top htwo,
    ENNReal.toReal_mul, ENNReal.toReal_ofNat, ENNReal.toReal_ofReal hε] using hreal

end Metric
