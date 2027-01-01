/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.ODE.EulerIntegral.Deriv
import Mathlib.Topology.Order.ProjIcc
import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-! # Euler primitives on a single protected interval

Only the original forcing on the closed interval is used. In particular,
values and regularity outside that interval are unconstrained.
-/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology

namespace EulerIntegral

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem mul_mem_interval {a b s t : ℝ} (ha : a ≤ 0) (hb : 0 ≤ b)
    (hs : s ∈ Icc a b) (ht : t ∈ Icc (0 : ℝ) 1) : s * t ∈ Icc a b := by
  by_cases h : 0 ≤ s
  · exact ⟨ha.trans (mul_nonneg h ht.1),
      (mul_le_mul_of_nonneg_left ht.2 h).trans (by simpa using hs.2)⟩
  · have hn : s ≤ 0 := (lt_of_not_ge h).le
    exact ⟨hs.1.trans (by simpa using mul_le_mul_of_nonpos_left ht.2 hn),
      (mul_nonpos_of_nonpos_of_nonneg hn ht.1).trans hb⟩

/-- Weighted averages depend only on the forcing on the interval containing
both zero and the evaluation point. -/
theorem average_congrOn_Icc {a b : ℝ} (ha : a ≤ 0) (hb : 0 ≤ b)
    {F G : ℝ → E} (hFG : EqOn F G (Icc a b)) (l : ℝ) {s : ℝ}
    (hs : s ∈ Icc a b) : average l F s = average l G s := by
  apply intervalIntegral.integral_congr
  intro t ht
  have ht' : t ∈ Icc (0 : ℝ) 1 := by
    simpa only [uIcc_of_le zero_le_one] using ht
  dsimp only
  rw [hFG (mul_mem_interval ha hb hs ht')]

omit [NormedSpace ℝ E] in
private theorem exists_extension {a b : ℝ} (hab : a ≤ b) {F : ℝ → E}
    (hF : ContinuousOn F (Icc a b)) :
    ∃ G : ℝ → E, Continuous G ∧ EqOn G F (Icc a b) := by
  refine ⟨IccExtend hab ((Icc a b).domRestrict F), ?_, ?_⟩
  · exact (continuousOn_iff_continuous_domRestrict.mp hF).Icc_extend'
  · intro s hs
    exact IccExtend_of_mem hab _ hs

/-- The average is continuous on the whole original closed interval. -/
theorem continuousOn_average_Icc {l a b : ℝ} (hl : 0 ≤ l) (ha : a ≤ 0)
    (hb : 0 ≤ b) {F : ℝ → E} (hF : ContinuousOn F (Icc a b)) :
    ContinuousOn (average l F) (Icc a b) := by
  obtain ⟨G, hG, he⟩ := exists_extension (ha.trans hb) hF
  apply (continuous_average hl hG).continuousOn.congr
  intro s hs
  exact average_congrOn_Icc ha hb he.symm l hs

/-- The primitive remains continuous up to both endpoints. -/
theorem continuousOn_primitive_Icc {l a b : ℝ} (hl : 0 ≤ l) (ha : a ≤ 0)
    (hb : 0 ≤ b) {F : ℝ → E} (hF : ContinuousOn F (Icc a b)) :
    ContinuousOn (primitive l F) (Icc a b) :=
  continuousOn_id.smul (continuousOn_average_Icc hl ha hb hF)

/-- The full two-sided derivative at every interior point, including zero
when it is interior, needs only continuity on the protected closed interval. -/
theorem hasDerivAt_primitive_Icc [CompleteSpace E] {l a b : ℝ} (hl : 0 ≤ l)
    (ha : a ≤ 0) (hb : 0 ≤ b) {F : ℝ → E} (hF : ContinuousOn F (Icc a b))
    {s : ℝ} (hs : s ∈ Ioo a b) :
    HasDerivAt (primitive l F) (F s - l • average l F s) s := by
  obtain ⟨G, hG, he⟩ := exists_extension (ha.trans hb) hF
  have heA : EqOn (average l G) (average l F) (Icc a b) :=
    fun _ ht => average_congrOn_Icc ha hb he l ht
  have hd := hasDerivAt_primitive hl hG s
  rw [he ⟨hs.1.le, hs.2.le⟩, heA ⟨hs.1.le, hs.2.le⟩] at hd
  apply hd.congr_of_eventuallyEq
  filter_upwards [Icc_mem_nhds hs.1 hs.2] with t ht
  rw [primitive, primitive, heA ht]

/-- A continuous forcing produces a `C¹` primitive on the same open interval;
there is no loss of radius at the singular point. -/
theorem contDiffOn_one_primitive_Icc [CompleteSpace E] {l a b : ℝ} (hl : 0 ≤ l)
    (ha : a ≤ 0) (hb : 0 ≤ b) {F : ℝ → E} (hF : ContinuousOn F (Icc a b)) :
    ContDiffOn ℝ 1 (primitive l F) (Ioo a b) := by
  rw [contDiffOn_one_iff_derivWithin isOpen_Ioo.uniqueDiffOn]
  constructor
  · intro s hs
    exact (hasDerivAt_primitive_Icc hl ha hb hF hs).differentiableAt.differentiableWithinAt
  · apply ((hF.sub ((continuousOn_average_Icc hl ha hb hF).const_smul l)).mono
      Ioo_subset_Icc_self).congr
    intro s hs
    exact (hasDerivAt_primitive_Icc hl ha hb hF hs).hasDerivWithinAt.derivWithin
      (isOpen_Ioo.uniqueDiffWithinAt hs)

/-- A uniform forcing bound yields the sharp pointwise resolvent bound
throughout the protected interval. -/
theorem norm_primitive_le_Icc {l a b M : ℝ} (hl : 0 ≤ l) (ha : a ≤ 0)
    (hb : 0 ≤ b) {F : ℝ → E} (hF : ∀ t ∈ Icc a b, ‖F t‖ ≤ M)
    {s : ℝ} (hs : s ∈ Icc a b) :
    ‖primitive l F s‖ ≤ |s| * (M / (l + 1)) :=
  norm_primitive_le hl (fun _ ht => hF _ (mul_mem_interval ha hb hs ht))

private theorem intervalIntegrable_weighted {l a b : ℝ} (hl : 0 ≤ l) (ha : a ≤ 0)
    (hb : 0 ≤ b) {F : ℝ → E} (hF : ContinuousOn F (Icc a b))
    {s : ℝ} (hs : s ∈ Icc a b) :
    IntervalIntegrable (fun t : ℝ => t ^ l • F (s * t)) volume 0 1 := by
  apply ContinuousOn.intervalIntegrable_of_Icc zero_le_one
  exact (Real.continuous_rpow_const hl).continuousOn.smul
    (hF.comp (continuousOn_const.mul continuousOn_id)
      (fun _ ht => mul_mem_interval ha hb hs ht))

/-- The actual integral is additive under subtraction of continuous local
forcing functions, on the same closed interval. -/
theorem average_sub_Icc {l a b : ℝ} (hl : 0 ≤ l) (ha : a ≤ 0) (hb : 0 ≤ b)
    {F G : ℝ → E} (hF : ContinuousOn F (Icc a b)) (hG : ContinuousOn G (Icc a b))
    {s : ℝ} (hs : s ∈ Icc a b) :
    average l (F - G) s = average l F s - average l G s := by
  simp only [average, Pi.sub_apply, smul_sub]
  exact intervalIntegral.integral_sub (intervalIntegrable_weighted hl ha hb hF hs)
    (intervalIntegrable_weighted hl ha hb hG hs)

/-- The sharp difference estimate required to contract a local nonlinear
forcing operator. Only continuity and a bound on the forcing difference are inputs. -/
theorem norm_primitive_sub_le_Icc {l a b M : ℝ} (hl : 0 ≤ l) (ha : a ≤ 0)
    (hb : 0 ≤ b) {F G : ℝ → E} (hF : ContinuousOn F (Icc a b))
    (hG : ContinuousOn G (Icc a b)) (hFG : ∀ t ∈ Icc a b, ‖F t - G t‖ ≤ M)
    {s : ℝ} (hs : s ∈ Icc a b) :
    ‖primitive l F s - primitive l G s‖ ≤ |s| * (M / (l + 1)) := by
  have he : primitive l F s - primitive l G s = primitive l (F - G) s := by
    rw [primitive, primitive, primitive, average_sub_Icc hl ha hb hF hG hs, smul_sub]
  rw [he]
  exact norm_primitive_le_Icc hl ha hb hFG hs

end EulerIntegral
