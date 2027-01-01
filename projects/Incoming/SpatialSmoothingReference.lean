/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu restart argument.
-/
import SpatialSmoothingDensity
import SpatialSmoothingContact

/-! # Comparison functions on the whole smoothing sequence

The power supplied by the crossing charts determines the one moment needed
for the contact argument. All smooth auxiliary problems use the same class
and the same reference probability as the equation being compared.
-/

open Filter Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.ComplexDifferential
open scoped Manifold ContDiff Topology

namespace MMPCheck

open FCapacityCanonicalApproximation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
variable [CompactSpace M] [Nonempty M]
private local instance : IsManifold 𝓘(ℝ, E) ∞ M := ComplexManifold.realIsManifold
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
local notation "II" => 𝓘(ℝ, E)
local notation "Sc" => C^∞⟮II, M; ℝ⟯

/-- The factor ρ converts volume ratios into densities relative to μ.
The conclusion compares directly with the original unnormalized f. -/
theorem spatial_smoothing_reference (μ : Measure M) [IsProbabilityMeasure μ]
    [μ.IsOpenPosMeasure] (β : DifferentialForm II M 2)
    (θ : ℕ → DifferentialForm II M 2) (f : ℕ → Sc) {g : M → ℝ}
    (data : HasKltSmoothing μ (fun j x => f j x) g) (hf : ∀ j x, 0 < f j x)
    {L : ℕ → ℝ} {ρ H d : ℝ} (hρ : 0 < ρ) (hL : ∀ j, 0 < L j)
    (hd : 0 < d) (vol : Tendsto (fun j => ρ * L j) atTop (𝓝 d))
    (hβ : IsReal11 β) (hβp : ∀ x, PosAt β x)
    (hθ : ∀ j, IsReal11 (θ j)) (hθp : ∀ j x, PosAt (θ j) x)
    (hle : ∀ j x, SemiposAt (H • β - θ j) x) :
    let J := ComplexManifold.canonicalRealTangentJ (E := E) (M := M)
    let Ω := fun j (w : Sc) => θ j + manifoldDdc J w w.contMDiff
    let normalized := fun w : Sc => (∀ x, w x ≤ 0) ∧ ∃ x, w x = 0
    let good := fun j (w : Sc) => normalized w ∧ ∀ x, PosAt (Ω j w) x
    (∀ k : ℝ, 0 < k → ∃ C : ℝ, 0 ≤ C ∧ ∀ w : Sc, normalized w →
      (∀ x, SemiposAt (H • β + manifoldDdc J w w.contMDiff) x) →
      (∫ x, (-w x) ^ k ∂μ) ≤ C) →
    (∀ j, ∀ G : Sc, (∀ x, 0 < G x) → (∫ x, G x ∂μ) = 1 →
      ∃ w, good j w ∧ ∀ x, L j * G x / 2 ≤ volumeRatio (Ω j w) β x ∧
        volumeRatio (Ω j w) β x ≤ 3 * (L j * G x) / 2) →
    ∃ W R : ℝ, ∀ j, ∃ (r : Sc) (c : ℝ), 0 < c ∧ |Real.log c| ≤ R ∧
      (∀ x, -W ≤ r x ∧ r x ≤ 0) ∧ (∀ x, PosAt (Ω j r) x) ∧
      ∀ x, c * f j x / 2 ≤ ρ * volumeRatio (Ω j r) β x ∧
        ρ * volumeRatio (Ω j r) β x ≤ 2 * c * f j x := by
  intro J Ω normalized good moment solve
  obtain ⟨p, K, R, hp, hK, _, bounds⟩ := spatial_smoothing_normalization (NeZero.ne μ)
    data (fun j => (f j).contMDiff.continuous) hf hd
    (D := fun j => ρ * L j) (fun j => mul_pos hρ (hL j)) vol
  let q := Real.conjExponent p
  have hpq : p.HolderConjugate q := Real.HolderConjugate.conjExponent hp
  have hq := zero_lt_one.trans hpq.symm.lt
  let m := 2 * Module.finrank ℂ E + 1
  have hm : 0 < m := Nat.succ_pos _
  obtain ⟨C, hC, mom⟩ := moment ((m : ℝ) * q) (by positivity)
  let T := C ^ (1 / q)
  have hT : 0 ≤ T := Real.rpow_nonneg hC _
  refine ⟨4 * (3 * (1 + K * T)) ^ (1 / (m : ℝ)), R, ?_⟩
  intro j
  let Z := ∫ x, f j x ∂μ
  let F : Sc := ⟨fun x => (1 / Z) * f j x, contMDiff_const.mul (f j).contMDiff⟩
  obtain ⟨hz, shift, unit, power⟩ := bounds j
  have hF (x) : 0 < F x := mul_pos (one_div_pos.mpr hz) (hf j x)
  obtain ⟨r, hr, eq⟩ := solve j F hF unit
  have osc : ∀ x, -r x ≤ 4 * (3 * (1 + K * T)) ^ (1 / (m : ℝ)) := by
    refine spatial_smoothing_oscillation μ (θ j) β inferInstance inferInstance
      m p q H K T (L j) F r hm (Nat.le_succ _) hpq hK hT (hL j)
      (hθ j) hβ (hθp j) hβp (hle j) ?_ ?_ hF unit power hr ?_
    · intro w hw lower
      exact Real.rpow_le_rpow
        (integral_nonneg fun x => Real.rpow_nonneg (neg_nonneg.mpr (hw.1 x)) _)
        (mom w hw lower) (by positivity)
    · intro G hG normG
      obtain ⟨u, hu, target⟩ := solve j G hG normG
      exact ⟨u, hu, fun x => (target x).1⟩
    · intro x
      rw [mul_assoc]
      exact (eq x).2
  let c := ρ * L j / Z
  have hc : 0 < c := div_pos (mul_pos hρ (hL j)) hz
  refine ⟨r, c, hc, shift, fun x => ⟨neg_le.mp (osc x), hr.1.1 x⟩, hr.2, ?_⟩
  intro x
  have factor : c * f j x = ρ * (L j * F x) := by
    change ρ * L j / Z * f j x = ρ * (L j * (1 / Z * f j x))
    ring
  constructor
  · rw [factor, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (eq x).1 hρ.le
  have high := mul_le_mul_of_nonneg_left (eq x).2 hρ.le
  rw [mul_assoc, factor]
  have hpos := mul_pos hρ (mul_pos (hL j) (hF x))
  linarith only [high, hpos]

end MMPCheck
