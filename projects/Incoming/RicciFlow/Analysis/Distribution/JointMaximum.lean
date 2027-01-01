/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import RicciFlow.Analysis.Distribution.JointSmoothing
import RicciFlow.Analysis.Distribution.LeviMaximum
import RicciFlow.Analysis.Distribution.LeviQuadratic

/-! # Maxima and restriction to smaller strips

Regularize in coordinates first. Neither the maximum nor the input
potentials are required to have classical second derivatives.
-/

open Set Function Filter
open scoped ContDiff

namespace MeasureTheory

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
  {μ : Measure E} [μ.IsAddHaarMeasure] {U : Set E} {R : ℝ} {J : E → E}
  {b : E → E → ℝ} {u w : E → ℝ → ℝ}

/-- The maximum of two jointly positive families is jointly positive
in the same background, including along their coincidence set. -/
theorem HasPositiveJointCurrent.max (hu : HasPositiveJointCurrent μ U R J b u)
    (hw : HasPositiveJointCurrent μ U R J b w) (ho : IsOpen U) :
    HasPositiveJointCurrent μ U R J b (fun x r => max (u x r) (w x r)) := by
  refine HasPositiveJointCurrent.of_smooth_approximation (hu.1.max hw.1) hu.2.1 ?_
  intro K hc hs v a c δ hd
  have he := half_pos hd
  obtain ⟨F, hf, ef⟩ := hu.smooth_approximation ho hc hs v he
  obtain ⟨G, hg, eg⟩ := hw.smooth_approximation ho hc hs v he
  refine ⟨fun p => Real.smoothMax (δ / 2) (F p) (G p),
    (Real.smoothMax.contDiff _).comp (hf.prodMk hg), ?_⟩
  intro p hp
  obtain ⟨fv, fl⟩ := ef p hp
  obtain ⟨gv, gl⟩ := eg p hp
  constructor
  · have err := (Real.smoothMax.abs_sub_le_max (δ / 2) (F p) (G p)
      (u p.1 p.2.1) (w p.1 p.2.1)).trans (max_le fv gv)
    have lo := Real.smoothMax.max_le he (u p.1 p.2.1) (w p.1 p.2.1)
    have hi := Real.smoothMax.le_max_add he (u p.1 p.2.1) (w p.1 p.2.1)
    exact abs_le.mpr ⟨by linarith [(abs_le.mp err).1], by linarith [(abs_le.mp err).2]⟩
  · have h := Real.leviTest_smoothMax he J hf hg v a c p.1 p.2.1 p.2.2
      (B := -δ / 2 - b p.1 v / 2) (by linarith [fl a c]) (by linarith [gl a c])
    linarith

/-- A convex parameter quadratic against a semipositive spatial background. -/
theorem HasPositiveJointCurrent.quadratic (R : ℝ) (J : E → E)
    (hb : ∀ v, Continuous (fun x => b x v)) (pos : ∀ x ∈ U, ∀ v, 0 ≤ b x v)
    {C : ℝ} (hc : 0 ≤ C) (K : ℝ) :
    HasPositiveJointCurrent μ U R J b (fun _ r => -K + 2 * C * r ^ 2) := by
  apply HasPositiveJointCurrent.of_smooth_approximation (by unfold uncurry; fun_prop) hb
  intro T _ hs v a c δ hd
  refine ⟨fun p => -K + 2 * C * p.2.1 ^ 2, by fun_prop, ?_⟩
  intro p hp
  refine ⟨by simpa using hd.le, ?_⟩
  rw [Real.leviTest_add_quadratic J (f := fun _ => -K) contDiff_const]
  have hz : Real.leviTest J (fun _ => -K) v a c p.1 p.2.1 p.2.2 = 0 := by
    simp [Real.leviTest]
  rw [hz]
  have hp' := pos p.1 (hs hp).1 v
  exact (neg_nonpos.mpr hd.le).trans (by positivity)

omit [BorelSpace E] [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure] in
/-- Positivity is local in the open parameter interval. A compact test
is contained in a single smaller strip, with no common smaller width
needed for all tests. -/
theorem HasPositiveJointCurrent.of_smaller_strips (hr : 0 < R)
    (sub : ∀ s : ℝ, 0 < s → s < R → HasPositiveJointCurrent μ U s J b u) :
    HasPositiveJointCurrent μ U R J b u := by
  have h := sub (R / 2) (half_pos hr) (half_lt_self hr)
  refine ⟨h.1, h.2.1, ?_⟩
  intro φ hφ hc hs hp v a c
  by_cases ne : (tsupport φ).Nonempty
  · obtain ⟨p, mem, big⟩ := IsCompact.exists_isMaxOn hc ne
      (show Continuous (fun p : E × ℝ × ℝ => |p.2.1|) from
        continuous_snd.fst.abs).continuousOn
    obtain ⟨s, lo, hi⟩ := exists_between (abs_lt.mpr (hs mem).2.1)
    apply (sub s ((abs_nonneg _).trans_lt lo) hi).2.2 φ hφ hc _ hp v a c
    exact fun y hy => ⟨(hs hy).1, abs_lt.mp ((big hy).trans_lt lo), trivial⟩
  · exact h.2.2 φ hφ hc (fun y hy => (ne ⟨y, hy⟩).elim) hp v a c

end MeasureTheory
