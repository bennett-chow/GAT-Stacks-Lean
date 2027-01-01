/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.SolitonCalculus
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-! # A global supersolution for the vector correction on a steady soliton

For a normalized soliton with increasing potential `f`, the barrier
`(a + f)⁻ᵉ` has outward drift Laplacian at most `-(e/2)(a+f)⁻¹⁻ᵉ` for
`a ≥ 2(1+e)`. This is the scalar barrier in the Dirichlet construction of
Zhao–Zhu, *Rigidity of the Bryant Ricci soliton*, Lemma 3.2.
-/

noncomputable section
open Bundle Filter Set Manifold
open scoped Topology Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Curvature

namespace BryantBlueprint

private theorem shifted_power_profile {a p : ℝ} (ha : 2 < a) :
    ∃ φ : ℝ → ℝ, ContDiff ℝ ∞ φ ∧ ∀ s ≥ 0, φ s = (a + s) ^ p ∧
      deriv φ s = p * (a + s) ^ (p - 1) ∧
      deriv (deriv φ) s = p * (p - 1) * (a + s) ^ (p - 2) := by
  let b := fun s : ℝ => a + s * Real.smoothTransition (s + 2)
  have hb : ContDiff ℝ ∞ b := contDiff_const.add
    (contDiff_id.mul (Real.smoothTransition.contDiff.comp (contDiff_id.add contDiff_const)))
  have hbpos (s : ℝ) : 0 < b s := by
    dsimp [b]
    by_cases hs : s ≤ -2
    · rw [Real.smoothTransition.zero_of_nonpos (by linarith), mul_zero, add_zero]
      linarith
    · have ht := Real.smoothTransition.nonneg (s + 2)
      have ht' := Real.smoothTransition.le_one (s + 2)
      nlinarith [mul_nonneg (show 0 ≤ s + 2 by linarith) ht]
  let φ := fun s : ℝ => (b s) ^ p
  have hφ : ContDiff ℝ ∞ φ := contDiff_iff_contDiffAt.mpr
    fun s => hb.contDiffAt.rpow_const_of_ne (hbpos s).ne'
  have hd (s : ℝ) (hs : -1 < s) (q : ℝ) :
      HasDerivAt (fun y : ℝ => (a + y) ^ q) (q * (a + s) ^ (q - 1)) s := by
    have h := ((hasDerivAt_id s).const_add a).rpow_const
      (p := q) (Or.inl (show a + s ≠ 0 by linarith))
    simpa using h
  have he (s : ℝ) (hs : -1 < s) : φ =ᶠ[𝓝 s] fun y => (a + y) ^ p := by
    filter_upwards [Ioi_mem_nhds hs] with y hy
    have hy' : 1 ≤ y + 2 := by change -1 < y at hy; linarith
    simp [φ, b, Real.smoothTransition.one_of_one_le hy']
  have hdφ (s : ℝ) (hs : -1 < s) : deriv φ s = p * (a + s) ^ (p - 1) :=
    (he s hs).deriv_eq.trans (hd s hs p).deriv
  refine ⟨φ, hφ, fun s hs => ?_⟩
  have hs' : -1 < s := by linarith
  have hdg : deriv φ =ᶠ[𝓝 s] fun y => p * (a + y) ^ (p - 1) := by
    filter_upwards [Ioi_mem_nhds hs'] with y hy using hdφ y hy
  refine ⟨(he s hs').eq_of_nhds, hdφ s hs', ?_⟩
  rw [hdg.deriv_eq, ((hd s hs' (p - 1)).const_mul p).deriv]
  rw [show p - 1 - 1 = p - 2 by ring]
  ring

local notation "I₄" => 𝓘(ℝ, Euc 4)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (Euc 4) M]
  [IsManifold I₄ ∞ M] [T3Space M] {g : SmoothRiemannianMetric I₄ M}
  {f : C^∞⟮I₄, M; ℝ⟯}

/-- The shifted negative power is globally smooth and dominates the forcing of order
`(a+f)⁻¹⁻ᵉ` under the negative outward drift Laplacian. -/
theorem PositiveSolitonChart.exists_power_barrier (h : PositiveSolitonChart g f)
    {e a : ℝ} (he : 0 < e) (ha : 2 * (1 + e) ≤ a) :
    ∃ u : C^∞⟮I₄, M; ℝ⟯, (∀ x, u x = (a + f x) ^ (-e)) ∧
      ∀ x, e / 2 * (a + f x) ^ (-e - 1) ≤ -weightedLaplacian g (-f) u x := by
  obtain ⟨φ, hφ, hval⟩ := shifted_power_profile (p := -e) (show 2 < a by linarith)
  let u : C^∞⟮I₄, M; ℝ⟯ := ⟨fun x => φ (f x), hφ.contMDiff.comp f.contMDiff⟩
  refine ⟨u, fun x => (hval _ (h.potential_nonneg x)).1, ?_⟩
  intro x
  have hx := h.potential_nonneg x
  have ht : 0 < a + f x := by linarith
  have hR := h.scalar_pos x
  obtain ⟨_, hd, hdd⟩ := hval (f x) hx
  rw [show weightedLaplacian g (-f) u x = _ from h.weightedLaplacian_profile hφ x, hd, hdd]
  have hid : (a + f x) ^ (-e - 1) = (a + f x) ^ (-e - 2) * (a + f x) := by
    rw [← Real.rpow_add_one ht.ne' (-e - 2)]
    congr 1
    ring
  rw [hid]
  have hp := Real.rpow_pos_of_pos ht (-e - 2)
  have hbound : (1 + e) * (1 - metricScalarAt g x) ≤ (a + f x) / 2 := by
    nlinarith [mul_nonneg (show 0 ≤ 1 + e by linarith) hR.le]
  nlinarith [mul_nonneg (mul_pos he hp).le (sub_nonneg.mpr hbound)]

end BryantBlueprint
