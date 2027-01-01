/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import RicciFlow.Analysis.Elliptic.LeftmostMaximum
import RicciFlow.Analysis.Elliptic.CircleContact
import RicciFlow.Analysis.Elliptic.VerticalDisk

/-! # Convexity in the real parameter

Lift the real parameter to a complex coordinate with a silent
imaginary part. The submean inequality gives the left contact
needed at any local maximum after subtraction of a slope.
-/

open MeasureTheory Filter Set
open scoped Topology

namespace Real

/-- A continuous real function satisfying the projected disk
inequality is convex up to both endpoints. -/
theorem convexOn_of_vertical_means {f : ℝ → ℝ} {R : ℝ}
    (ν : Measure Circle) [IsProbabilityMeasure ν] [ν.IsMulRightInvariant] [ν.IsOpenPosMeasure]
    (cf : Continuous f) (means : ∀ r d : ℝ,
      (∀ z : ℂ, ‖z‖ ≤ 1 → r + d * z.re ∈ Ioo (-R) R) →
      f r ≤ ∫ i : Circle, f (r + d * (i : ℂ).re) ∂ν) :
    ConvexOn ℝ (Icc (-R) R) f := by
  apply convexOn_of_left_contacts cf
  intro k t ht hm S hs
  let g := fun y => f y - k * y
  have top : ∀ᶠ y in 𝓝 t, g y ≤ g t := hm
  obtain ⟨ε, he, small⟩ :=
    Metric.mem_nhds_iff.mp (inter_mem (inter_mem hs (isOpen_Ioo.mem_nhds ht)) top)
  let d := ε / 2
  have hd : 0 < d := half_pos he
  have near (z : ℂ) (hz : ‖z‖ ≤ 1) :
      (t + d * z.re ∈ S ∧ t + d * z.re ∈ Ioo (-R) R) ∧
        g (t + d * z.re) ≤ g t := by
    apply small
    rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_mul, abs_of_pos hd]
    have h₁ := (Complex.abs_re_le_norm z).trans hz
    exact (mul_le_of_le_one_right hd.le h₁).trans_lt (half_lt_self he)
  have cg : Continuous g := cf.sub (continuous_const.mul continuous_id)
  have cc : Continuous (fun i : Circle => t + d * (i : ℂ).re) :=
    continuous_const.add (continuous_const.mul (Complex.continuous_re.comp continuous_subtype_val))
  have av := circle_subtract_slope cf (means t d (fun z hz => (near z hz).1.2)) k
  have eq := circle_maximum (cg.comp cc)
    (fun i => (near i (by simp)).2) av (-1)
  have eq' : g (t - d) = g t := by simpa [sub_eq_add_neg] using eq
  have mem : t - d ∈ S := by simpa [sub_eq_add_neg] using (near (-1) (by simp)).1.1
  exact ⟨t - d, mem, sub_lt_self t hd, eq'⟩

end Real

namespace MeasureTheory

/-- A positive joint current forces convexity in the real
parameter at every point where the background vanishes on zero. -/
theorem HasPositiveJointCurrent.convex_profile {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    {μ : Measure E} [μ.IsAddHaarMeasure] {U : Set E} {R : ℝ}
    {b : E → E → ℝ} {u : E → ℝ → ℝ} {A : E →L[ℝ] E}
    (h : HasPositiveJointCurrent μ U R A b u) (ho : IsOpen U)
    {x : E} (hx : x ∈ U) (hz : b x 0 = 0)
    (ν : Measure Circle) [IsProbabilityMeasure ν] [ν.IsMulRightInvariant] [ν.IsOpenPosMeasure] :
    ConvexOn ℝ (Icc (-R) R) (u x) :=
  Real.convexOn_of_vertical_means ν (h.1.comp (continuous_const.prodMk continuous_id))
    (fun _ _ stay => h.vertical_mean ho hx hz stay ν)

end MeasureTheory
