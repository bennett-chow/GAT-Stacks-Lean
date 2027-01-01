/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.KernelDiagonalPotential
import RicciFlow.Analysis.SpecialFunctions.LogBounds

/-!
# The absolute entropy envelope from normalized density control

The first component of the original entropy control follows from the first
component of the original density control. The estimate is uniform in space
and retains the exact Gaussian exponent and square-root time error. Neither
the original density estimate nor the ordered entropy tail law is asserted.
-/

set_option autoImplicit false
noncomputable section
open Set
namespace RicciFlow.Analysis.Heat.Evolving.Pseudolocality

/-- Scalar entropy estimate with the exact Gaussian and time powers needed by
closed entropy control. It includes zero density and has no lower bound away
from zero. -/
theorem exists_scalar_entropy_envelope (n : ℕ) {C : ℝ} (hC : 0 ≤ C) :
    ∃ B ≥ 0, ∀ τ ∈ Ioc (0 : ℝ) 1, ∀ d z : ℝ, 0 ≤ z →
      z ≤ C * Real.exp (-(d ^ 2) / (4 * τ)) + C * τ ^ (n + 1) →
      |(-Real.log z) * ((4 * Real.pi * τ) ^ (-(n : ℝ) / 2) * z)| ≤
        B * τ ^ (-(n : ℝ) / 2) * Real.exp (-(d ^ 2) / (8 * τ)) +
          B * Real.sqrt τ := by
  obtain ⟨H, hH, hh⟩ := RicciFlow.Analysis.exists_abs_mul_log_le_sqrt (2 * C)
  let A : ℝ := (4 * Real.pi) ^ (-(n : ℝ) / 2)
  have hA : 0 ≤ A := Real.rpow_nonneg (by positivity) _
  refine ⟨A * H * Real.sqrt C, by positivity, ?_⟩
  intro τ hτ d z hz hub
  have hτ0 : 0 < τ := hτ.1
  have hexp : Real.exp (-(d ^ 2) / (4 * τ)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg d))
      (by positivity))
  have hpow : τ ^ (n + 1) ≤ 1 := pow_le_one₀ hτ.1.le hτ.2
  have hzC : z ≤ 2 * C := by
    calc
      z ≤ C * Real.exp (-(d ^ 2) / (4 * τ)) + C * τ ^ (n + 1) := hub
      _ ≤ C * 1 + C * 1 := add_le_add (mul_le_mul_of_nonneg_left hexp hC)
        (mul_le_mul_of_nonneg_left hpow hC)
      _ = 2 * C := by ring
  have he : (Real.exp (-(d ^ 2) / (8 * τ))) ^ 2 =
      Real.exp (-(d ^ 2) / (4 * τ)) := by
    rw [sq, ← Real.exp_add]
    congr 1
    ring
  have hp : (τ ^ (((n : ℝ) + 1) / 2)) ^ 2 = τ ^ (n + 1) := by
    calc
      _ = τ ^ ((((n : ℝ) + 1) / 2) * 2) := by
        rw [Real.rpow_mul hτ.1.le, Real.rpow_two]
      _ = τ ^ (n + 1) := by
        rw [show (((n : ℝ) + 1) / 2) * 2 = ((n + 1 : ℕ) : ℝ) by push_cast; ring,
          Real.rpow_natCast]
  have hroot : Real.sqrt z ≤ Real.sqrt C *
      (Real.exp (-(d ^ 2) / (8 * τ)) + τ ^ (((n : ℝ) + 1) / 2)) := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, ?_⟩
    calc
      z ≤ C * Real.exp (-(d ^ 2) / (4 * τ)) + C * τ ^ (n + 1) := hub
      _ ≤ (Real.sqrt C * (Real.exp (-(d ^ 2) / (8 * τ)) +
          τ ^ (((n : ℝ) + 1) / 2))) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hC, add_sq, he, hp]
        nlinarith [mul_nonneg hC (mul_nonneg
          (Real.exp_pos (-(d ^ 2) / (8 * τ))).le
          (Real.rpow_nonneg hτ.1.le (((n : ℝ) + 1) / 2)))]
  have hcancel : τ ^ (-(n : ℝ) / 2) * τ ^ (((n : ℝ) + 1) / 2) = Real.sqrt τ := by
    rw [← Real.rpow_add hτ.1, Real.sqrt_eq_rpow]
    congr 1
    ring
  have hpref : (4 * Real.pi * τ) ^ (-(n : ℝ) / 2) = A * τ ^ (-(n : ℝ) / 2) :=
    Real.mul_rpow (by positivity) hτ.1.le
  have hfactor : 0 ≤ A * τ ^ (-(n : ℝ) / 2) := by positivity
  calc
    |(-Real.log z) * ((4 * Real.pi * τ) ^ (-(n : ℝ) / 2) * z)| =
        (A * τ ^ (-(n : ℝ) / 2)) * |z * Real.log z| := by
      rw [hpref, show (-Real.log z) * (A * τ ^ (-(n : ℝ) / 2) * z) =
        -(A * τ ^ (-(n : ℝ) / 2) * (z * Real.log z)) by ring,
        abs_neg, abs_mul, abs_of_nonneg hfactor]
    _ ≤ (A * τ ^ (-(n : ℝ) / 2)) * (H * Real.sqrt z) :=
      mul_le_mul_of_nonneg_left (hh z ⟨hz, hzC⟩) hfactor
    _ ≤ (A * τ ^ (-(n : ℝ) / 2)) * (H * (Real.sqrt C *
        (Real.exp (-(d ^ 2) / (8 * τ)) + τ ^ (((n : ℝ) + 1) / 2)))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hroot hH) hfactor
    _ = A * H * Real.sqrt C * τ ^ (-(n : ℝ) / 2) *
        Real.exp (-(d ^ 2) / (8 * τ)) + A * H * Real.sqrt C * Real.sqrt τ := by
      calc
        _ = A * H * Real.sqrt C * τ ^ (-(n : ℝ) / 2) *
            Real.exp (-(d ^ 2) / (8 * τ)) + A * H * Real.sqrt C *
              (τ ^ (-(n : ℝ) / 2) * τ ^ (((n : ℝ) + 1) / 2)) := by ring
        _ = _ := by rw [hcancel]

/-- Exact reconstruction of the original terminal density from its
normalization at positive backward time. -/
theorem terminalDensity_eq_prefactor_mul_normalized {M : Type*}
    (n : ℕ) (K : KernelFunction M) (p : M) (T : ℝ) {τ : ℝ} (hτ : 0 < τ) (y : M) :
    terminalDensity K p T τ y = (4 * Real.pi * τ) ^ (-(n : ℝ) / 2) *
      normalizedTerminalDensity n K p T τ y := by
  have hb : 0 < 4 * Real.pi * τ := by positivity
  unfold normalizedTerminalDensity
  rw [← mul_assoc, ← Real.rpow_add hb]
  simp only [neg_div, neg_add_cancel, Real.rpow_zero, one_mul]

open DifferentialGeometry DifferentialGeometry.Geometry.Riemannian
open scoped Manifold ContDiff
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- The exact normalized upper envelope implies the exact absolute entropy
envelope in the original consumer contract. This does not assert the ordered
tail law, and does not assume or assert kernel existence. -/
theorem ClosedDensityControl.entropy_envelope
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b : ℝ}
    (h : ClosedDensityControl g K a b) {T : ℝ} (hT : T ∈ Ioc a b) (p : M) :
    ∃ C ≥ 0, ∃ δ > 0, ∀ τ ∈ Ioc (0 : ℝ) (min δ (T - a)), ∀ y,
      |terminalPotential (Module.finrank ℝ E) K p T τ y * terminalDensity K p T τ y| ≤
        C * τ ^ (-(Module.finrank ℝ E : ℝ) / 2) *
          Real.exp (-((riemannianEDistOf (g T) p y).toReal ^ 2) / (8 * τ)) +
            C * Real.sqrt τ := by
  obtain ⟨C, hC, δ, hδ, hd⟩ := (h T hT p).1
  obtain ⟨B, hB, hb⟩ := exists_scalar_entropy_envelope (Module.finrank ℝ E) hC
  refine ⟨B, hB, min δ 1, lt_min hδ zero_lt_one, ?_⟩
  intro τ hτ y
  have ht : τ ∈ Ioc (0 : ℝ) (min δ (T - a)) :=
    ⟨hτ.1, le_min ((le_min_iff.mp (le_min_iff.mp hτ.2).1).1) (le_min_iff.mp hτ.2).2⟩
  have ht1 : τ ∈ Ioc (0 : ℝ) 1 :=
    ⟨hτ.1, (le_min_iff.mp (le_min_iff.mp hτ.2).1).2⟩
  have he := hb τ ht1 (riemannianEDistOf (g T) p y).toReal
    (normalizedTerminalDensity (Module.finrank ℝ E) K p T τ y) (hd τ ht y).1 (hd τ ht y).2
  rw [terminalPotential_eq_neg_log_normalized _ K p T hτ.1 y,
    terminalDensity_eq_prefactor_mul_normalized (Module.finrank ℝ E) K p T hτ.1 y]
  exact he

end RicciFlow.Analysis.Heat.Evolving.Pseudolocality
