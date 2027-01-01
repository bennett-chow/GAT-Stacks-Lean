/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas

/-!
# A squeeze with multiplicative constants

`RicciFlow.Geometry.tendsto_of_forall_mul_bounds`: if `a → ℓ ≥ 0` and, for every `K > 1`,
eventually `a ≤ K b` and `b ≤ K a` (with `b ≥ 0`), then `b → ℓ`. It is used for distance
comparisons with constants `K ↓ 1` (the two-point limit of the local Myers–Steenrod theorem).

Moved without change of name or statement from `RicciFlow.Bamler.Spacetime.MyersSteenrodLocal`,
which imports this module.
-/

open Filter
open scoped Topology

namespace RicciFlow.Geometry

/-- A squeeze with multiplicative constants: if `a → ℓ` and, for every `K > 1`, eventually
`a ≤ K b` and `b ≤ K a`, then `b → ℓ`. -/
theorem tendsto_of_forall_mul_bounds {α : Type*} {l : Filter α} {a b : α → ℝ} {ℓ : ℝ}
    (hℓ : 0 ≤ ℓ) (ha : Tendsto a l (𝓝 ℓ)) (hb : ∀ᶠ x in l, 0 ≤ b x)
    (hK : ∀ K : ℝ, 1 < K → ∀ᶠ x in l, a x ≤ K * b x ∧ b x ≤ K * a x) :
    Tendsto b l (𝓝 ℓ) := by
  rw [tendsto_order]
  refine ⟨fun c hc => ?_, fun c hc => ?_⟩
  · rcases lt_or_ge c 0 with hc0 | hc0
    · filter_upwards [hb] with x hx using hc0.trans_le hx
    set m := (c + ℓ) / 2 with hm
    have hcm : c < m := by rw [hm]; linarith
    have hmℓ : m < ℓ := by rw [hm]; linarith
    have hm0 : 0 < m := hc0.trans_lt hcm
    have hd : 0 < (c + m) / 2 := by linarith
    set K := m / ((c + m) / 2) with hKdef
    have hK1 : 1 < K := by rw [hKdef, one_lt_div hd]; linarith
    filter_upwards [hK K hK1, (tendsto_order.1 ha).1 m hmℓ] with x hx hax
    have hKpos : 0 < K := zero_lt_one.trans hK1
    have h1 : m < K * b x := hax.trans_le hx.1
    have h2 : (c + m) / 2 < b x := by
      rw [hKdef, div_mul_eq_mul_div, lt_div_iff₀ hd] at h1
      nlinarith
    linarith
  · set m := (ℓ + c) / 2 with hm
    have hℓm : ℓ < m := by rw [hm]; linarith
    have hmc : m < c := by rw [hm]; linarith
    have hm0 : 0 < m := hℓ.trans_lt hℓm
    set K := (m + c) / (2 * m) with hKdef
    have hK1 : 1 < K := by rw [hKdef, one_lt_div (by positivity)]; linarith
    have hKm : K * m < c := by
      rw [hKdef, div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
      nlinarith
    filter_upwards [hK K hK1, (tendsto_order.1 ha).2 m hℓm] with x hx hax
    have hKpos : 0 < K := zero_lt_one.trans hK1
    calc b x ≤ K * a x := hx.2
      _ ≤ K * m := mul_le_mul_of_nonneg_left hax.le hKpos.le
      _ < c := hKm

end RicciFlow.Geometry
