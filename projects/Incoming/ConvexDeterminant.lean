/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu, Bennett Chow (Codex-assisted)
-/
import ConvexContact
import ConvexBarrier
import ConcaveInitialSpeed

/-! # A determinant bound from the affine pole and corrected concavity

The term sℓ is the positive comparison potential used for the trace.
The same perturbation works on every positive slab. The first derivative
is enough to recover the volume estimate from concavity.
-/

open Filter Set MeasureTheory Manifold DifferentialGeometry DifferentialGeometry.ComplexDifferential
open FCapacityCanonicalApproximation
open scoped Manifold ContDiff Topology

namespace MMPCheck.Projective

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {N : Type*} [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℂ, E) ∞ N]

private local instance : IsManifold 𝓘(ℝ, E) ∞ N := ComplexManifold.realIsManifold

local notation "II" => 𝓘(ℝ, E)
local notation "JJ" => ComplexManifold.canonicalRealTangentJ (E := E) (M := N)

set_option maxHeartbeats 1100000 in
-- Compare the actual Hermitian forms at contact before applying the scalar secant.
/-- The estimate holds at every proper time in the chosen interval. -/
theorem convex_determinant
    (β Θ ρplus ρminus : DifferentialForm II N 2) (ω₁ : ℝ → DifferentialForm II N 2)
    (U P ℓ R : N → ℝ) (F V : ℝ → N → ℝ) (ε : ℝ → ℝ)
    {T c A L R₀ : ℝ} (hT : 0 < T) (hc : 0 < c) (hA : 0 ≤ A)
    (hU : ContMDiff II 𝓘(ℝ) ∞ U) (hP : ContMDiff II 𝓘(ℝ) ∞ P) (hl : ContMDiff II 𝓘(ℝ) ∞ ℓ)
    (hsm : ∀ s ∈ Ioo 0 T, ContMDiff II 𝓘(ℝ) ∞ (F s))
    (hΘ : Θ = β + manifoldDdc JJ U hU) (hρ : manifoldDdc JJ P hP = ρplus - ρminus)
    (hω : ∀ s (hs : s ∈ Ioo 0 T), ω₁ s = β - (2 * s) • ρplus + manifoldDdc JJ (F s) (hsm s hs))
    (hΘpos : IsReal11 Θ ∧ ∀ y, PosAt Θ y)
    (hωpos : ∀ s ∈ Ioo 0 T, IsReal11 (ω₁ s) ∧ ∀ y, PosAt (ω₁ s) y)
    (hb : ∀ y, SemiposAt β y) (hi : ∀ y, SemiposAt (Θ - c • β) y)
    (hr : ∀ y, SemiposAt (ρminus + A • β) y)
    (hR : ∀ y, 0 ≤ R y ∧ R y ≤ R₀)
    (hvol : ∀ s ∈ Ioo 0 T, ∀ y,
      Real.exp (V s y / 2 - P y) = volumeRatio (ω₁ s) Θ y * R y)
    (hmin : ∀ y, L ≤ P y) (hn : ∀ y, ℓ y ≤ 0) (hk : ∀ r, IsCompact {y | r ≤ ℓ y})
    (hlog : ∀ s ∈ Ioo 0 T, ∀ y,
      SemiposAt (β - (2 * s) • ρplus + s • manifoldDdc JJ ℓ hl) y)
    (hU₀ : ∃ M : ℝ, ∀ x, |U x| ≤ M)
    (reg : ∀ a t, 0 < a → a < t → t < T →
      ContinuousOn (fun z : ℝ × N => F z.1 z.2) (Icc a t ×ˢ univ) ∧
      ∃ M : ℝ, ∀ s ∈ Icc a t, ∀ y, F s y ≤ M)
    (hε : Tendsto ε (𝓝[>] 0) (𝓝 0))
    (initial : ∀ᶠ t in 𝓝[>] 0, ∀ x, |F t x - U x| ≤ ε t)
    (deriv : ∀ t ∈ Ioo 0 T, ∀ x, HasDerivAt (fun s => F s x) (V t x) t)
    (conc : ∀ x, ConcaveOn ℝ (Ioo 0 T)
      (fun t => F t x - (Module.finrank ℝ E : ℝ) * t * Real.log t)) :
    ∃ C : ℝ, (∀ t ∈ Ioo 0 T, ∀ x, F t x ≤ U x + t * (2 * P x + C)) ∧
      ∀ t ∈ Ioo 0 T, ∀ x, V t x ≤ 2 * P x + C + (Module.finrank ℝ E : ℝ) ∧
        Real.exp (V t x / 2 - P x) ≤ Real.exp ((C + (Module.finrank ℝ E : ℝ)) / 2) := by
  let n := Module.finrank ℂ E
  let B := 2 * T * A / c
  let D := (1 + B) ^ n * R₀
  let C := 2 * (|D| + |L| + 1)
  have hB : 0 ≤ B := div_nonneg (mul_nonneg (mul_pos two_pos hT).le hA) hc.le
  have hC : D < Real.exp (C / 2) := by
    apply lt_of_lt_of_le _ (Real.add_one_le_exp _)
    dsimp only [C]
    linarith only [le_abs_self D, abs_nonneg L]
  have hP₀ (x : N) : 0 ≤ 2 * P x + C := by
    dsimp only [C]
    linarith only [hmin x, neg_le_abs L, abs_nonneg D]
  have upper : ∀ t ∈ Ioo 0 T, ∀ x, F t x ≤ U x + t * (2 * P x + C) := by
    apply convex_barrier T C U P ℓ F V ε hU.continuous hP.continuous hl.continuous
      hP₀ hn hk hU₀ reg hε (initial.mono fun t h x => (le_abs_self _).trans (h x))
      (fun x t h => deriv t h x)
    have hid : Tendsto (fun δ : ℝ => δ) (𝓝[>] 0) (𝓝 0) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    have hpow : Tendsto (fun δ : ℝ => (1 - δ) ^ n) (𝓝[>] 0) (𝓝 1) := by
      simpa only [sub_zero, one_pow] using
        (((tendsto_const_nhds (x := (1 : ℝ))).sub hid).pow n)
    have hgap := (hpow.mul_const (Real.exp (C / 2))).eventually
      (lt_mem_nhds (show D < 1 * Real.exp (C / 2) by simpa only [one_mul] using hC))
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1), hgap] with δ hδ hg
    intro s hs x hm
    have hsc : 2 * s * A ≤ B * c := by
      dsimp only [B]
      rw [div_mul_cancel₀ _ hc.ne']
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs.2.le two_pos.le) hA
    have hh := convex_contact β Θ ρplus ρminus (ω₁ s) U P ℓ (F s) x
      hs.1 hB hsc hδ.1 hδ.2 hU hP hl (hsm s hs) hΘ hρ (hω s hs)
      ⟨hΘpos.1, hΘpos.2 x⟩ ⟨(hωpos s hs).1, (hωpos s hs).2 x⟩
      (hb x) (hi x) (hr x) (hlog s hs x) (hR x) (hvol s hs x) hm
    by_contra! h
    have he : Real.exp (C / 2) ≤ Real.exp (V s x / 2 - P x) :=
      Real.exp_le_exp.mpr (by linarith only [h])
    exact (not_le.mpr hg)
      ((mul_le_mul_of_nonneg_left he (pow_nonneg (sub_nonneg.mpr hδ.2.le) n)).trans hh)
  exact ⟨C, upper, concave_initial_speed hε initial conc upper deriv⟩

end MMPCheck.Projective
