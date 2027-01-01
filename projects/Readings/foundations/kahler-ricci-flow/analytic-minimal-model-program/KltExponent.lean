/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import RicciFlow.Analysis.Elliptic.CrossingPowers
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal

/-! # The mixed exponent in a Jacobian chart -/

open Filter
open scoped Topology

namespace Real

/-- A single power above one works for the whole list of pairs.
The order of the Jacobian has coefficient zero at the starting power. -/
theorem exists_klt_exponent {ι : Type*} [Finite ι] {a : ι → ℝ} (b : ι → ℝ)
    (ha : ∀ i, -1 < a i) :
    ∃ p : ℝ, 1 < p ∧ ∀ i, -1 < p * a i + (1 - p) * b i := by
  have near : ∀ᶠ p : ℝ in 𝓝 1, ∀ i, -1 < p * a i + (1 - p) * b i := by
    refine eventually_all.2 fun i => ?_
    have c : Continuous (fun p : ℝ => p * a i + (1 - p) * b i) := by fun_prop
    exact c.continuousAt.eventually (lt_mem_nhds (by simpa using ha i :
      -1 < (1 : ℝ) * a i + (1 - 1) * b i))
  exact (near.filter_mono nhdsWithin_le_nhds |>.and
    (self_mem_nhdsWithin (s := Set.Ioi 1))).exists.imp fun p h => ⟨h.2, h.1⟩

/-- A pole of the ratio is integrated in the vanishing volume.
The extra factor of the Jacobian changes the exponent by its full order. -/
theorem jacobian_ratio_power {f J : ℝ} (hf : 0 ≤ f) (hj : 0 < J) (p : ℝ) :
    J * (f / J) ^ p = f ^ p * J ^ (1 - p) := by
  rw [div_rpow hf hj.le, div_eq_mul_inv, mul_left_comm, rpow_sub hj, rpow_one,
    div_eq_mul_inv]

/-- Combine the two divisorial factors before choosing an integrable
majorant. A negative power of the Jacobian needs a lower comparison. -/
theorem jacobian_chart_bound {ι : Type*} [Fintype ι] {z : ι → ℂ} {a b : ι → ℝ}
    {p f J A B : ℝ} (hp : 1 < p) (hz : ∀ i, 0 < ‖z i‖)
    (hf : 0 ≤ f) (hA : 0 ≤ A) (hB : 0 < B)
    (adapted : f ≤ A * ∏ i, ‖z i‖ ^ (2 * a i))
    (ambient : B * ∏ i, ‖z i‖ ^ (2 * b i) ≤ J) :
    J * (f / J) ^ p ≤ A ^ p * B ^ (1 - p) *
      ∏ i, ‖z i‖ ^ (2 * (p * a i + (1 - p) * b i)) := by
  have pos (u : ι → ℝ) : 0 < ∏ i, ‖z i‖ ^ (2 * u i) :=
    Finset.prod_pos fun i _ => rpow_pos_of_pos (hz i) _
  have hb := mul_pos hB (pos b)
  rw [jacobian_ratio_power hf (hb.trans_le ambient)]
  refine (mul_le_mul (rpow_le_rpow hf adapted (zero_lt_one.trans hp).le)
    (rpow_le_rpow_of_nonpos hb ambient (sub_nonpos.mpr hp.le))
    (rpow_nonneg (hb.le.trans ambient) _) (rpow_nonneg (hf.trans adapted) _)).trans ?_
  rw [mul_rpow hA (pos a).le, mul_rpow hB.le (pos b).le, mul_mul_mul_comm,
    ← finsetProd_rpow _ _ (fun i _ => rpow_nonneg (hz i).le _),
    ← finsetProd_rpow _ _ (fun i _ => rpow_nonneg (hz i).le _),
    ← Finset.prod_mul_distrib]
  apply le_of_eq
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  rw [← rpow_mul (hz i).le, ← rpow_mul (hz i).le, ← rpow_add (hz i)]
  ring_nf

end Real
