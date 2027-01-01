/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Signed turning at boundary and interior branch points

The parity test uses the signed speed along a smooth Jordan rim.
In polar coordinates write the conformal scale as r^m times a positive
factor q. Integrating the inward turn at the new semicircles and circles
gives the limiting formula on the original disk. The geometric inputs are
the polar factorization and its bounds, the two right angle corners at
each notch, and ordinary Gauss–Bonnet on the truncated domains.
-/

open Filter Set Real MeasureTheory Topology
open scoped Interval

noncomputable section
namespace RicciFlow.Poincare.BranchTurning

/-- The angular range removed around a branch. -/
def opening (rim : Bool) : ℝ := if rim then π else 2 * π

def corners (rim : Bool) : ℝ := if rim then π / 2 + π / 2 else 0

def hole (rim : Bool) : ℝ := if rim then 0 else 1

/-- The scale is r^m exp(f). -/
def logScale (m : ℕ) (f : ℝ → ℝ → ℝ) (r θ : ℝ) : ℝ := m * log r + f r θ

def slope (f : ℝ → ℝ → ℝ) (r θ : ℝ) : ℝ := deriv (fun s => f s θ) r

/-- Signed integral on a deleted circular arc, with the remaining surface on the left. -/
def arc (m : ℕ) (f : ℝ → ℝ → ℝ) (a r : ℝ) : ℝ :=
  -(∫ θ in (0 : ℝ)..a, 1 + r * deriv (fun s => logScale m f s θ) r)

-- BEGIN READER even_order
theorem even_order {m : ℕ} {g : ℝ → ℝ} (hg : ContinuousAt g 0) (hne : g 0 ≠ 0)
    (hs : ∀ᶠ x in 𝓝 (0 : ℝ), 0 ≤ x ^ m * g x) : Even m := by
  by_contra h
  have hp : ∀ᶠ x in 𝓝[>] (0 : ℝ), 0 < x := self_mem_nhdsWithin
  have hpos : 0 ≤ g 0 := by
    apply ge_of_tendsto (hg.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0)))
    filter_upwards [hp, hs.filter_mono nhdsWithin_le_nhds] with x hx hxg
    exact nonneg_of_mul_nonneg_right hxg (pow_pos hx _)
  have hn : Tendsto (fun x : ℝ => -x) (𝓝[>] 0) (𝓝 0) := by
    simpa using (tendsto_id.mono_left (nhdsWithin_le_nhds (a := (0 : ℝ)) (s := Ioi 0))).neg
  have hneg : g 0 ≤ 0 := by
    apply le_of_tendsto (hg.tendsto.comp hn)
    filter_upwards [hp, hn.eventually hs] with x hx hxg
    rw [(Nat.not_even_iff_odd.mp h).neg_pow, neg_mul, neg_nonneg] at hxg
    exact nonpos_of_mul_nonpos_right hxg (pow_pos hx _)
  exact hne (le_antisymm hneg hpos)
-- END READER even_order

-- BEGIN READER radial_density
theorem radial_density {m : ℕ} {f : ℝ → ℝ → ℝ} {r θ : ℝ} (hr : 0 < r)
    (hf : DifferentiableAt ℝ (fun s => f s θ) r) :
    1 + r * deriv (fun s => logScale m f s θ) r = (1 + m : ℝ) + r * slope f r θ := by
  have hd := ((Real.hasDerivAt_log hr.ne').const_mul (m : ℝ)).add hf.hasDerivAt
  unfold logScale slope
  erw [hd.deriv]
  field_simp
  ring
-- END READER radial_density

/-- Only the angular interval and a small positive collar in radius are needed.
Continuity at the axis is understood for an extension of the radial derivative. -/
def Polar (f : ℝ → ℝ → ℝ) (a : ℝ) : Prop :=
  ∃ d > (0 : ℝ), ContinuousOn (Function.uncurry (slope f)) (Icc 0 d ×ˢ uIcc 0 a) ∧
    ∀ r ∈ Ioc 0 d, ∀ θ ∈ uIcc 0 a, DifferentiableAt ℝ (fun s => f s θ) r

-- BEGIN READER arc_error
theorem arc_error {m : ℕ} {f : ℝ → ℝ → ℝ} {a r C : ℝ} (hr : 0 < r)
    (hd : ∀ θ ∈ uIcc 0 a, DifferentiableAt ℝ (fun s => f s θ) r)
    (hc : ContinuousOn (slope f r) (uIcc 0 a))
    (hb : ∀ θ ∈ uIcc 0 a, ‖slope f r θ‖ ≤ C) :
    ‖arc m f a r - (-(1 + m : ℝ) * a)‖ ≤ ‖r‖ * (C * |a|) := by
  have eq : arc m f a r = -((1 + m : ℝ) * a + r * ∫ θ in (0 : ℝ)..a, slope f r θ) := by
    unfold arc
    congr 1
    calc
      _ = ∫ θ in (0 : ℝ)..a, ((1 + m : ℝ) + r * slope f r θ) :=
        intervalIntegral.integral_congr (fun θ hθ => radial_density hr (hd θ hθ))
      _ = _ := by
        rw [intervalIntegral.integral_add intervalIntegrable_const
          ((hc.intervalIntegrable).const_mul r), intervalIntegral.integral_const_mul,
          intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm a]
  have hi := intervalIntegral.norm_integral_le_of_norm_le_const
    (f := slope f r) (a := 0) (b := a) (fun θ hθ => hb θ (uIoc_subset_uIcc hθ))
  rw [sub_zero] at hi
  rw [eq, show ∀ b : ℝ, -((1 + m : ℝ) * a + r * b) - (-(1 + m : ℝ) * a) = -(r * b)
    from fun b => by ring, norm_neg, norm_mul]
  exact mul_le_mul_of_nonneg_left hi (norm_nonneg _)
-- END READER arc_error

-- BEGIN READER arc_limit
theorem arc_limit {m : ℕ} {f : ℝ → ℝ → ℝ} {a : ℝ} (h : Polar f a) :
    Tendsto (arc m f a) (𝓝[>] 0) (𝓝 (-(1 + m : ℝ) * a)) := by
  obtain ⟨d, hd, hc, hf⟩ := h
  obtain ⟨C, hb⟩ := (isCompact_Icc.prod isCompact_uIcc).exists_bound_of_continuousOn hc
  have hz : Tendsto (fun r : ℝ => ‖r‖ * (C * |a|)) (𝓝[>] 0) (𝓝 0) := by
    simpa using (tendsto_id.mono_left (nhdsWithin_le_nhds (a := (0 : ℝ))
      (s := Ioi 0))).norm.mul_const (C * |a|)
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _ hz
  filter_upwards [Ioc_mem_nhdsGT hd] with r hr
  have hr' : r ∈ Icc 0 d := ⟨hr.1.le, hr.2⟩
  apply arc_error hr.1 (hf r hr) _ (fun θ hθ => hb (r, θ) ⟨hr', hθ⟩)
  exact hc.comp (continuousOn_const.prodMk continuousOn_id) (fun _ hθ => ⟨hr', hθ⟩)
-- END READER arc_limit

structure Branch where
  rim : Bool
  order : ℕ
  regular : ℝ → ℝ → ℝ

def Ready (b : Branch) := Polar b.regular (opening b.rim)

def cost (b : Branch) : ℝ := b.order * opening b.rim

def turn (b : Branch) (r : ℝ) : ℝ :=
  arc b.order b.regular (opening b.rim) r + corners b.rim

-- BEGIN READER turn_limit
theorem turn_limit (b : Branch) (hb : Ready b) :
    Tendsto (turn b) (𝓝[>] 0) (𝓝 (-(cost b + 2 * π * hole b.rim))) := by
  have ht := (arc_limit (m := b.order) hb).add_const (corners b.rim)
  have he : -(1 + b.order : ℝ) * opening b.rim + corners b.rim =
      -(cost b + 2 * π * hole b.rim) := by
    unfold cost
    cases b.rim <;> simp only [opening, corners, hole, Bool.false_eq_true,
      ↓reduceIte] <;> ring
  rwa [he] at ht
-- END READER turn_limit

-- BEGIN READER monomial
theorem monomial (m : ℕ) (c : ℝ) {r : ℝ} (hr : 0 < r) :
    turn ⟨true, m, fun _ _ => c⟩ r = -(m : ℝ) * π := by
  have he (θ : ℝ) : 1 + r * deriv (fun s => logScale m (fun _ _ => c) s θ) r =
      (1 + m : ℝ) := by
    rw [radial_density hr (differentiableAt_const c)]
    simp [slope]
  simp only [turn, opening, corners, arc, ↓reduceIte, he, intervalIntegral.integral_const,
    smul_eq_mul, sub_zero]
  ring
-- END READER monomial

-- BEGIN READER cubic
theorem cubic {r : ℝ} (hr : 0 < r) :
    turn ⟨true, 2, fun _ _ => log 3⟩ r = -(2 * π) := by
  rw [monomial 2 (log 3) hr]
  push_cast
  ring
-- END READER cubic

variable {ι : Type*} (s : Finset ι) (b : ι → Branch)

def defect : ℝ := ∑ i ∈ s, cost (b i)

def euler : ℝ := 1 - ∑ i ∈ s, hole (b i).rim

/-- Gauss–Bonnet on the remaining surface. J uses the outward conormal
on the old rim. K and J are integrals on the truncated domains. -/
def Truncated (K J : ℝ → ℝ) : Prop :=
  ∀ᶠ r in 𝓝[>] (0 : ℝ), K r - J r + ∑ i ∈ s, turn (b i) r = 2 * π * euler s b

-- BEGIN READER total_turn
theorem total_turn (h : ∀ i ∈ s, Ready (b i)) :
    Tendsto (fun r => ∑ i ∈ s, turn (b i) r) (𝓝[>] 0)
      (𝓝 (-(defect s b + 2 * π * (1 - euler s b)))) := by
  have ht := tendsto_finsetSum s (fun i hi => turn_limit (b i) (h i hi))
  simp only [Finset.sum_neg_distrib, Finset.sum_add_distrib, ← Finset.mul_sum] at ht
  simpa only [defect, euler, sub_sub_cancel] using ht
-- END READER total_turn

-- BEGIN READER disk_limit
theorem disk_limit {K J : ℝ → ℝ} {j : ℝ} (h : ∀ i ∈ s, Ready (b i))
    (hgb : Truncated s b K J) (hj : Tendsto J (𝓝[>] 0) (𝓝 j)) :
    Tendsto K (𝓝[>] 0) (𝓝 (j + 2 * π + defect s b)) := by
  have ht := (hj.add_const (2 * π * euler s b)).sub (total_turn s b h)
  rw [show j + 2 * π * euler s b - -(defect s b + 2 * π * (1 - euler s b)) =
    j + 2 * π + defect s b by ring] at ht
  apply ht.congr'
  filter_upwards [hgb] with r hr
  linarith
-- END READER disk_limit

-- BEGIN READER disk_formula
theorem disk_formula {K J : ℝ → ℝ} {k j : ℝ} (h : ∀ i ∈ s, Ready (b i))
    (hgb : Truncated s b K J) (hj : Tendsto J (𝓝[>] 0) (𝓝 j))
    (hk : Tendsto K (𝓝[>] 0) (𝓝 k)) :
    k - j = 2 * π + defect s b := by
  rw [tendsto_nhds_unique hk (disk_limit s b h hgb hj)]
  ring
-- END READER disk_formula

-- BEGIN READER defect_nonneg
theorem defect_nonneg : 0 ≤ defect s b := by
  apply Finset.sum_nonneg
  intro i _
  apply mul_nonneg (Nat.cast_nonneg _)
  unfold opening
  split
  · exact Real.pi_pos.le
  · exact mul_nonneg (by norm_num) Real.pi_pos.le
-- END READER defect_nonneg

-- BEGIN READER first_variation
theorem first_variation {k j sec scalar bending rate : ℝ}
    (hgb : k - j = 2 * π + defect s b)
    (hgauss : k = sec - bending / 2)
    (htest : rate ≤ j - (scalar / 2 + sec)) :
    rate ≤ -(2 * π + defect s b) - (scalar + bending) / 2 := by
  linarith
-- END READER first_variation

-- BEGIN READER full_turn
theorem full_turn {k j sec scalar bending rate lower area : ℝ}
    (hgb : k - j = 2 * π + defect s b) (hgauss : k = sec - bending / 2)
    (htest : rate ≤ j - (scalar / 2 + sec))
    (hr : lower * area ≤ scalar) (hb : 0 ≤ bending) :
    rate ≤ -(2 * π) - lower * area / 2 := by
  linarith [first_variation s b hgb hgauss htest, defect_nonneg s b]
-- END READER full_turn

end RicciFlow.Poincare.BranchTurning

end
