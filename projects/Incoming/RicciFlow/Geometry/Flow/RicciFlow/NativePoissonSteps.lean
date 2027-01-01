/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeVolumePoisson

/-! # Finite accumulation of quadratic density errors -/
noncomputable section
open scoped Topology NNReal ContDiff
open Filter Set MeasureTheory
namespace DifferentialGeometry.PDE.RicciFlow

/-- R f e says the error f is controlled at size e in the
chosen chart norm. This avoids assigning a finite norm to
arbitrary nonsmooth functions. The final tolerance is arbitrary. -/
def nativePoissonStepsContract : Prop :=
  ∀ {X U : Type*} (P : U → Prop) (G : U → X → ℝ) (A B : X → ℝ)
    (R : (X → ℝ) → ℝ → Prop) (r C d : ℝ),
    0 < r → 0 ≤ C → 0 < d →
    R 0 0 → (∀ f a g b, R f a → R g b → R (f + g) (a + b)) →
    (∀ f a, R f a → ∀ x, |f x| ≤ a) →
    (∃ u, P u ∧ G u = A) →
    (∀ t ∈ Icc (0 : ℝ) 1, ∀ u, P u → ∀ e ≤ r,
      R (fun x => G u x - (A x + t * (B x - A x))) e →
      ∀ s ∈ Ioc (0 : ℝ) d, ∃ v, P v ∧
        R (fun x => G v x - G u x - s * (B x - A x)) (C * s ^ 2)) →
    ∀ τ : ℝ, 0 < τ → ∃ u, P u ∧ ∀ x, |G u x - B x| ≤ τ

/-- A single integer controls both the step size and the
accumulated error. The induction needs only one witness at
each index and no limiting nonlinear solution. -/
theorem native_poisson_steps : nativePoissonStepsContract := by
  intro X U P G A B R r C d hr hC hd hzero hadd hbound hstart hstep τ hτ
  have hm : 0 < min r τ := lt_min hr hτ
  obtain ⟨N, hN⟩ := exists_nat_gt (max (1 / d) (C / min r τ))
  have hd' := (le_max_left _ _).trans_lt hN
  have hN₀ : 0 < (N : ℝ) := lt_trans (by positivity) hd'
  let s : ℝ := 1 / N
  have hs : s ∈ Ioc (0 : ℝ) d :=
    ⟨by unfold s; positivity, (div_le_iff₀ hN₀).mpr
      (by rw [mul_comm]; exact ((div_lt_iff₀ hd).mp hd').le)⟩
  have hs' : 0 < s := hs.1
  have he : (N : ℝ) * s = 1 := mul_one_div_cancel hN₀.ne'
  have hc : C * s ≤ min r τ := by
    rw [show C * s = C / N by unfold s; ring, div_le_iff₀ hN₀, mul_comm]
    exact ((div_lt_iff₀ hm).mp ((le_max_right _ _).trans_lt hN)).le
  have ht (j : ℕ) (hj : j ≤ N) : (j : ℝ) * s ∈ Icc (0 : ℝ) 1 :=
    ⟨by positivity, (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hj) hs'.le).trans he.le⟩
  have herr (j : ℕ) (hj : j ≤ N) : (j : ℝ) * (C * s ^ 2) ≤ min r τ := by
    rw [show (j : ℝ) * (C * s ^ 2) = (j * s) * (C * s) by ring]
    exact (mul_le_of_le_one_left (by positivity) (ht j hj).2).trans hc
  have run (j : ℕ) (hj : j ≤ N) :
      ∃ u, P u ∧ R (fun x => G u x - (A x + j * s * (B x - A x))) (j * (C * s ^ 2)) := by
    induction j with
    | zero =>
      obtain ⟨u, hu, hG⟩ := hstart
      refine ⟨u, hu, ?_⟩
      simpa [hG, Pi.zero_def] using hzero
    | succ j ih =>
      have hj' := Nat.le_of_succ_le hj
      obtain ⟨u, hu, hu'⟩ := ih hj'
      obtain ⟨v, hv, hv'⟩ := hstep _ (ht j hj') u hu _
        ((herr j hj').trans (min_le_left _ _)) hu' s hs
      refine ⟨v, hv, ?_⟩
      convert hadd _ _ _ _ hu' hv' using 1
      · funext x
        simp only [Pi.add_apply, Nat.cast_succ]
        ring
      · rw [Nat.cast_succ, add_mul, one_mul]
  obtain ⟨u, hu, hu'⟩ := run N le_rfl
  refine ⟨u, hu, fun x => ?_⟩
  have h := (hbound _ _ hu' x).trans ((herr N le_rfl).trans (min_le_right _ _))
  simpa [he] using h

end DifferentialGeometry.PDE.RicciFlow
end
