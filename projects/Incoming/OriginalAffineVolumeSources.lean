/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeAffineVolume
import OriginalLogLineSources

/-! # Green comparison from the trace of the actual path -/
noncomputable section
open scoped Topology NNReal ContDiff
open Filter Set MeasureTheory
namespace DifferentialGeometry.PDE.RicciFlow

/-- The partition cost here is proportional to the integrated
trace. Green is used only in space on each ordinary metric. -/
def nativeVolumeGreenContract : Prop :=
  ∀ {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    (n : ℕ) (a b : X → ℝ) (C : ℝ), Measurable a → Measurable b →
    (∀ x, 0 < a x ∧ a x ≤ C ∧ 0 < b x ∧ b x ≤ C) →
    let A := fun (s : ℝ) x => 1 - s + s * a x
    let B := fun (s : ℝ) x => 1 - s + s * b x
    let K := fun s x => A s x ^ n * B s x
    let σ := fun s => μ.withDensity (fun x => ENNReal.ofReal (K s x))
    let R := fun s x => (n : ℝ) * ((a x - 1) / A s x) + (b x - 1) / B s x
    let T := fun s x => (n : ℝ) / A s x + 1 / B s x
    ∀ (W ℓ : X → ℝ) (α L J : ℝ), Measurable W → Measurable ℓ →
    (∀ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ → Integrable (fun x => ψ (W x)) μ) →
    (∀ x, |ℓ x| ≤ L) → 0 ≤ α → 0 ≤ L → 0 ≤ J →
    (∀ s ∈ Ioo (0 : ℝ) 1, (∫ x, R s x ∂σ s) = 0 ∧
      ∃ p u q : X → ℝ, Integrable p (σ s) ∧ Integrable u (σ s) ∧ Integrable q (σ s) ∧
        (∀ᵐ z ∂σ s, 0 ≤ p z ∧ 0 ≤ q z ∧
          ∀ t : ℝ, 0 ≤ p z * (t * t) + 2 * u z * t + q z) ∧
        nativePartitionGreen (σ s) p α (J * ∫ x, T s x ∂σ s) ∧
        (∫ x, ℓ x * R s x ∂σ s) = -(∫ x, q x ∂σ s) ∧
        ∀ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ →
          (∫ x, ψ (W x) * R s x ∂σ s) = -(∫ x, deriv ψ (W x) * u x ∂σ s)) →
    IsFiniteMeasure (σ 1) ∧ (σ 1).real univ = μ.real univ ∧
    ∀ (ψ : ℝ → ℝ) (D : ℝ), ContDiff ℝ ∞ ψ → 0 ≤ D → (∀ t, |deriv ψ t| ≤ D) →
      |(∫ z, ψ (W z) ∂σ 1) - ∫ z, ψ (W z) ∂μ| ≤
        D * Real.sqrt (4 * (α * L) * (J * ((n + 1 : ℝ) * μ.real univ)) * μ.real univ)

/-- The integrated trace is the actual dimension times the
common initial mass. Thus the final error has no dependence on
the pointwise coefficient bound. -/
theorem native_volume_green : nativeVolumeGreenContract := by
  intro X _ μ _ n a b C ha hb hc A B K σ R T W ℓ α L J hw hl hi hL hα hl0 hJ hg
  obtain ⟨h0, hfin, hd, ht⟩ := native_affine_volume μ n a b C ha hb hc
  have htrace := (ht fun s hs => (hg s hs).1).2
  have hℓ : Integrable ℓ μ :=
    Integrable.of_bound hl.aestronglyMeasurable L
      (Eventually.of_forall fun z => by simpa using hL z)
  let M := J * ((n + 1 : ℝ) * μ.real univ)
  have hst : nativePathStokes σ W α L M := by
    refine ⟨ℓ, hL, (hd ℓ hℓ).1, fun ψ hψ => (hd _ (hi ψ hψ)).1, ?_⟩
    intro s hs
    obtain ⟨_, p, u, q, hp, hu, hq, hpos, he, hf, htest⟩ := hg s hs
    rw [(htrace s hs).2] at he
    refine ⟨p, u, q, hp, hu, hq, hpos, he, ?_, ?_⟩
    · rw [← hf]
      exact ((hd ℓ hℓ).2 s hs).2
    intro ψ hψ
    rw [← htest ψ hψ]
    exact ((hd _ (hi ψ hψ)).2 s hs).2
  have hfin0 : IsFiniteMeasure (σ 0) := hfin 0 (left_mem_Icc.mpr zero_le_one)
  have hfin1 : IsFiniteMeasure (σ 1) := hfin 1 (right_mem_Icc.mpr zero_le_one)
  have hh := native_path_comparison σ W α L M hw hα hl0 (by unfold M; positivity) hst
  change σ 0 = μ at h0
  rw [h0] at hh
  exact ⟨hfin1, hh⟩

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_volume_green))

end DifferentialGeometry.PDE.RicciFlow
end
