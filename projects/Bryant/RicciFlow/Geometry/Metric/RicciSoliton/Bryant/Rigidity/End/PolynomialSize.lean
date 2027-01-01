/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.End.WeightedShell
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.End.InverseGram

/-! # Polynomial size of coefficients in Cartesian normal transport -/

noncomputable section
open Filter
open scoped Topology ContDiff

namespace BryantBlueprint

abbrev Cart := Euc 4
local notation "L∞" => comap (norm : Cart → ℝ) atTop

/-- Zeroth-order polynomial growth in Cartesian radius. It is used for individual
coefficients in divergence form, including first derivatives of inverse Gram maps. -/
def PolynomialSize {F : Type*} [NormedAddCommGroup F] (u : Cart → F) : Prop :=
  ∃ K ≥ 0, ∃ m : ℕ, ∀ᶠ x in L∞, ‖u x‖ ≤ K * ‖x‖ ^ m

namespace PolynomialSize

variable {F G J : Type*} [NormedAddCommGroup F] [NormedAddCommGroup G] [NormedAddCommGroup J]

theorem const (v : F) : PolynomialSize (fun _ : Cart => v) :=
  ⟨‖v‖, norm_nonneg _, 0, .of_forall (by simp)⟩

theorem radius : PolynomialSize (norm : Cart → ℝ) :=
  ⟨1, zero_le_one, 1, .of_forall (by simp)⟩

theorem of_le {u : Cart → F} {v : Cart → G} (hu : PolynomialSize u)
    (h : ∀ᶠ x in L∞, ‖v x‖ ≤ ‖u x‖) : PolynomialSize v := by
  obtain ⟨K, hK, m, hm⟩ := hu
  exact ⟨K, hK, m, (h.and hm).mono fun _ hx => hx.1.trans hx.2⟩

theorem of_product {u : Cart → F} {v : Cart → G} {w : Cart → J}
    (hu : PolynomialSize u) (hv : PolynomialSize v)
    (h : ∀ᶠ x in L∞, ‖w x‖ ≤ ‖u x‖ * ‖v x‖) : PolynomialSize w := by
  obtain ⟨K, hK, m, hm⟩ := hu
  obtain ⟨B, hB, n, hn⟩ := hv
  refine ⟨K * B, mul_nonneg hK hB, m + n, ?_⟩
  filter_upwards [h, hm, hn] with x hx hy hz
  rw [pow_add]
  exact hx.trans ((mul_le_mul hy hz (norm_nonneg _) (by positivity)).trans_eq (by ring))

theorem mul {u v : Cart → ℝ} (hu : PolynomialSize u) (hv : PolynomialSize v) :
    PolynomialSize (fun x => u x * v x) := hu.of_product hv (.of_forall fun _ => (norm_mul ..).le)

theorem smul [NormedSpace ℝ F] {u : Cart → ℝ} {v : Cart → F}
    (hu : PolynomialSize u) (hv : PolynomialSize v) :
    PolynomialSize (fun x => u x • v x) := hu.of_product hv (.of_forall fun _ => (norm_smul ..).le)

theorem clm_apply [NormedSpace ℝ F] [NormedSpace ℝ G] {u : Cart → F →L[ℝ] G} {v : Cart → F}
    (hu : PolynomialSize u) (hv : PolynomialSize v) :
    PolynomialSize (fun x => u x (v x)) :=
  hu.of_product hv (.of_forall fun x => (u x).le_opNorm (v x))

theorem of_sum {u : Cart → F} {v : Cart → G} {w : Cart → J}
    (hu : PolynomialSize u) (hv : PolynomialSize v)
    (h : ∀ᶠ x in L∞, ‖w x‖ ≤ ‖u x‖ + ‖v x‖) : PolynomialSize w := by
  obtain ⟨K, hK, m, hm⟩ := hu
  obtain ⟨B, hB, n, hn⟩ := hv
  refine ⟨K + B, add_nonneg hK hB, m + n, ?_⟩
  filter_upwards [h, hm, hn, tendsto_comap.eventually_ge_atTop (1 : ℝ)] with x hx hy hz hr
  have h₁ : ‖x‖ ^ m ≤ ‖x‖ ^ (m + n) := pow_le_pow_right₀ hr (Nat.le_add_right ..)
  have h₂ : ‖x‖ ^ n ≤ ‖x‖ ^ (m + n) := pow_le_pow_right₀ hr (Nat.le_add_left ..)
  rw [add_mul]
  exact hx.trans (add_le_add (hy.trans (mul_le_mul_of_nonneg_left h₁ hK))
    (hz.trans (mul_le_mul_of_nonneg_left h₂ hB)))

theorem add {u v : Cart → F} (hu : PolynomialSize u) (hv : PolynomialSize v) :
    PolynomialSize (fun x => u x + v x) := hu.of_sum hv (.of_forall fun _ => norm_add_le ..)

theorem neg {u : Cart → F} (hu : PolynomialSize u) : PolynomialSize (fun x => -u x) :=
  hu.of_le (.of_forall fun x => (norm_neg (u x)).le)

theorem norm {u : Cart → F} (hu : PolynomialSize u) : PolynomialSize (fun x => ‖u x‖) :=
  hu.of_le (.of_forall fun x => (norm_norm (u x)).le)

theorem of_jets [NormedSpace ℝ F] {u : Cart → F} (h : PolynomialJetGrowth u) :
    PolynomialSize u := by
  obtain ⟨m, hm⟩ := h 0
  exact ⟨1, zero_le_one, m, hm.mono (fun x hx => by simpa using hx 0 le_rfl)⟩

theorem fderiv_of_jets [NormedSpace ℝ F] {u : Cart → F} (h : PolynomialJetGrowth u) :
    PolynomialSize (fderiv ℝ u) := by
  obtain ⟨m, hm⟩ := h 1
  exact ⟨1, zero_le_one, m, hm.mono (fun x hx => by simpa using hx 1 le_rfl)⟩

theorem inverseGram {G : Cart → CartesianBilinear} {m : ℕ}
    (hc : ∀ᶠ x in L∞, ∀ v : Cart, ‖v‖ ^ 2 ≤ ‖x‖ ^ m * G x v v) :
    PolynomialSize (fun x => (G x).inverse) :=
  ⟨1, zero_le_one, m, hc.mono fun x hx => (norm_inverseGram_le (G x) (by positivity) hx).trans_eq
    (one_mul _).symm⟩

end PolynomialSize

/-- An integrable error may be multiplied by any single polynomially bounded
coefficient. The resulting function needs only exterior continuity for measurability. -/
theorem WeightedShell.of_polynomialSize {u v c : Cart → ℝ} {μ : MeasureTheory.Measure Cart}
    (hu : WeightedShell μ u) (hc : PolynomialSize c) (hv : ∀ᶠ x in L∞, ContinuousAt v x)
    (h : ∀ᶠ x in L∞, |v x| ≤ ‖c x‖ * |u x|) : WeightedShell μ v := by
  obtain ⟨K, hK, m, hm⟩ := hc
  apply hu.of_polynomial_bound hv hK m
  filter_upwards [h, hm] with x hx hx'
  exact hx.trans (mul_le_mul_of_nonneg_right hx' (abs_nonneg _))

end BryantBlueprint
