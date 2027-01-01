/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.KernelEntropyEnvelope

/-! # An integrable Gaussian envelope for complete terminal entropy

There is no spatially constant remainder. The same dimensional time power and
reference distance are retained, with only a doubling of the Gaussian width.
-/
noncomputable section
open Set
namespace RicciFlow.Analysis.Heat.Evolving.Pseudolocality

/-- Scalar entropy inherits a pure Gaussian envelope from a normalized density.
Zero density is included, and no positive lower bound is needed. -/
theorem exists_scalar_gaussian_entropy_envelope (n : ℕ) {C c : ℝ}
    (hC : 0 ≤ C) (hc : 0 < c) :
    ∃ B ≥ 0, ∀ τ : ℝ, 0 < τ → ∀ d z : ℝ, 0 ≤ z →
      z ≤ C * Real.exp (-d ^ 2 / (c * τ)) →
      |(-Real.log z) * ((4 * Real.pi * τ) ^ (-(n : ℝ) / 2) * z)| ≤
        B * τ ^ (-(n : ℝ) / 2) * Real.exp (-d ^ 2 / (2 * c * τ)) := by
  obtain ⟨H, hH, hh⟩ := RicciFlow.Analysis.exists_abs_mul_log_le_sqrt C
  let A : ℝ := (4 * Real.pi) ^ (-(n : ℝ) / 2)
  have hA : 0 ≤ A := Real.rpow_nonneg (by positivity) _
  refine ⟨A * H * Real.sqrt C, by positivity, ?_⟩
  intro τ hτ d z hz hub
  have hexp : Real.exp (-d ^ 2 / (c * τ)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (sq_nonneg d)) (mul_pos hc hτ).le)
  have hzC : z ≤ C := hub.trans (mul_le_of_le_one_right hC hexp)
  have he : (Real.exp (-d ^ 2 / (2 * c * τ))) ^ 2 =
      Real.exp (-d ^ 2 / (c * τ)) := by
    rw [sq, ← Real.exp_add]
    congr 1
    ring
  have hroot : Real.sqrt z ≤ Real.sqrt C * Real.exp (-d ^ 2 / (2 * c * τ)) := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, ?_⟩
    simpa only [mul_pow, Real.sq_sqrt hC, he] using hub
  have hpref : (4 * Real.pi * τ) ^ (-(n : ℝ) / 2) = A * τ ^ (-(n : ℝ) / 2) :=
    Real.mul_rpow (by positivity) hτ.le
  have hfactor : 0 ≤ A * τ ^ (-(n : ℝ) / 2) := by positivity
  calc
    _ = (A * τ ^ (-(n : ℝ) / 2)) * |z * Real.log z| := by
      rw [hpref, show (-Real.log z) * (A * τ ^ (-(n : ℝ) / 2) * z) =
        -(A * τ ^ (-(n : ℝ) / 2) * (z * Real.log z)) by ring,
        abs_neg, abs_mul, abs_of_nonneg hfactor]
    _ ≤ (A * τ ^ (-(n : ℝ) / 2)) * (H * Real.sqrt z) :=
      mul_le_mul_of_nonneg_left (hh z ⟨hz, hzC⟩) hfactor
    _ ≤ (A * τ ^ (-(n : ℝ) / 2)) *
        (H * (Real.sqrt C * Real.exp (-d ^ 2 / (2 * c * τ)))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hroot hH) hfactor
    _ = _ := by ring

/-- A dimensional upper Gaussian bound on the actual nonnegative terminal
density gives the pure absolute entropy envelope needed on an infinite-volume
manifold. The reference distance is arbitrary and stays unchanged. -/
theorem terminal_entropy_gaussian_envelope {M : Type*}
    (n : ℕ) (K : KernelFunction M) (p : M) (T : ℝ) (d : M → ℝ)
    {H C c : ℝ} (hC : 0 ≤ C) (hc : 0 < c)
    (hu : ∀ τ ∈ Ioc (0 : ℝ) H, ∀ y, 0 ≤ terminalDensity K p T τ y)
    (hbound : ∀ τ ∈ Ioc (0 : ℝ) H, ∀ y,
      terminalDensity K p T τ y ≤ C * τ ^ (-(n : ℝ) / 2) *
        Real.exp (-d y ^ 2 / (c * τ))) :
    ∃ B ≥ 0, ∀ τ ∈ Ioc (0 : ℝ) H, ∀ y,
      |terminalPotential n K p T τ y * terminalDensity K p T τ y| ≤
        B * τ ^ (-(n : ℝ) / 2) * Real.exp (-d y ^ 2 / (2 * c * τ)) := by
  let D := (4 * Real.pi) ^ ((n : ℝ) / 2) * C
  have hD : 0 ≤ D := mul_nonneg (Real.rpow_nonneg (by positivity) _) hC
  obtain ⟨B, hB, hb⟩ := exists_scalar_gaussian_entropy_envelope n hD hc
  refine ⟨B, hB, ?_⟩
  intro τ hτ y
  have hτpos : 0 < τ := hτ.1
  have hpref : (4 * Real.pi * τ) ^ ((n : ℝ) / 2) =
      (4 * Real.pi) ^ ((n : ℝ) / 2) * τ ^ ((n : ℝ) / 2) :=
    Real.mul_rpow (by positivity) hτ.1.le
  have hcancel : τ ^ ((n : ℝ) / 2) * τ ^ (-(n : ℝ) / 2) = 1 := by
    rw [← Real.rpow_add hτ.1]
    rw [show (n : ℝ) / 2 + -(n : ℝ) / 2 = 0 by ring, Real.rpow_zero]
  have hz : 0 ≤ normalizedTerminalDensity n K p T τ y :=
    mul_nonneg (Real.rpow_nonneg (by positivity) _) (hu τ hτ y)
  have hzb : normalizedTerminalDensity n K p T τ y ≤
      D * Real.exp (-d y ^ 2 / (c * τ)) := by
    have hh := mul_le_mul_of_nonneg_left (hbound τ hτ y)
      (Real.rpow_nonneg (by positivity : 0 ≤ 4 * Real.pi * τ) ((n : ℝ) / 2))
    change normalizedTerminalDensity n K p T τ y ≤ _ at hh
    rw [hpref] at hh
    apply hh.trans_eq
    dsimp only [D]
    calc
      _ = (4 * Real.pi) ^ ((n : ℝ) / 2) * C *
          (τ ^ ((n : ℝ) / 2) * τ ^ (-(n : ℝ) / 2)) *
          Real.exp (-d y ^ 2 / (c * τ)) := by ring
      _ = _ := by rw [hcancel]; ring
  rw [terminalPotential_eq_neg_log_normalized n K p T hτ.1 y,
    terminalDensity_eq_prefactor_mul_normalized n K p T hτ.1 y]
  exact hb τ hτ.1 (d y) _ hz hzb

end RicciFlow.Analysis.Heat.Evolving.Pseudolocality
