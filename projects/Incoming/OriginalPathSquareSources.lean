/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativePathSquare
import OriginalChartDistanceSources

/-! # Moving volume comparison by ordinary Green identities -/
noncomputable section
open scoped Topology NNReal ContDiff
open Filter Set MeasureTheory
namespace DifferentialGeometry.PDE.RicciFlow

/-- Scalar data for interpolation by positive metrics. The fixed
logarithm generates the entire path. Each interior volume has its
own gradient Gram matrix and ordinary partition Green equalities. -/
def nativePathStokes {X : Type*} [MeasurableSpace X] (σ : ℝ → Measure X)
    (W : X → ℝ) (α B M : ℝ) : Prop :=
  ∃ ℓ : X → ℝ, (∀ z, |ℓ z| ≤ B) ∧
    ContinuousOn (fun s => ∫ z, ℓ z ∂σ s) (Icc 0 1) ∧
    (∀ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ →
      ContinuousOn (fun s => ∫ z, ψ (W z) ∂σ s) (Icc 0 1)) ∧
    ∀ s ∈ Ioo (0 : ℝ) 1, ∃ p u q : X → ℝ,
      Integrable p (σ s) ∧ Integrable u (σ s) ∧ Integrable q (σ s) ∧
      (∀ᵐ z ∂σ s, 0 ≤ p z ∧ 0 ≤ q z ∧
        ∀ t : ℝ, 0 ≤ p z * (t * t) + 2 * u z * t + q z) ∧
      nativePartitionGreen (σ s) p α M ∧
      HasDerivAt (fun v => ∫ z, ℓ z ∂σ v) (-(∫ z, q z ∂σ s)) s ∧
      ∀ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ →
        HasDerivAt (fun v => ∫ z, ψ (W z) ∂σ v) (-(∫ z, deriv ψ (W z) * u z ∂σ s)) s

/-- Recover equal mass and the absolute smooth law estimate from
ordinary metrics, with one partition budget for the whole path. -/
def nativePathComparisonContract : Prop :=
  ∀ {X : Type*} [MeasurableSpace X] (σ : ℝ → Measure X)
    [IsFiniteMeasure (σ 0)] [IsFiniteMeasure (σ 1)] (W : X → ℝ) (α B M : ℝ),
    Measurable W → 0 ≤ α → 0 ≤ B → 0 ≤ M → nativePathStokes σ W α B M →
    (σ 1).real univ = (σ 0).real univ ∧
    ∀ (ψ : ℝ → ℝ) (D : ℝ), ContDiff ℝ ∞ ψ → 0 ≤ D → (∀ t, |deriv ψ t| ≤ D) →
      |(∫ z, ψ (W z) ∂σ 1) - ∫ z, ψ (W z) ∂σ 0| ≤
        D * Real.sqrt (4 * (α * B) * M * (σ 0).real univ)

private theorem integrated_gram {X : Type*} [MeasurableSpace X] {σ : Measure X}
    {p u q g : X → ℝ} {D : ℝ}
    (hp : Integrable p σ) (hu : Integrable u σ) (hq : Integrable q σ)
    (hpos : ∀ᵐ z ∂σ, 0 ≤ p z ∧ 0 ≤ q z ∧
      ∀ t : ℝ, 0 ≤ p z * (t * t) + 2 * u z * t + q z)
    (hg : Measurable g) (hb : ∀ z, |g z| ≤ D) :
    ∀ x : ℝ, 0 ≤ D ^ 2 * (∫ z, p z ∂σ) * (x * x) +
      2 * (∫ z, g z * u z ∂σ) * x + ∫ z, q z ∂σ := by
  have hgu : Integrable (fun z => g z * u z) σ :=
    hu.bdd_mul hg.aestronglyMeasurable
      (Eventually.of_forall fun z => by simpa using hb z)
  intro x
  have hi := (hp.const_mul (D ^ 2)).mul_const (x * x)
  have hj := (hgu.const_mul 2).mul_const x
  have hij : Integrable (fun z => D ^ 2 * p z * (x * x) + 2 * (g z * u z) * x) σ :=
    hi.add hj
  rw [← integral_const_mul, ← integral_mul_const, ← integral_const_mul,
    ← integral_mul_const, ← integral_add hi hj, ← integral_add hij hq]
  apply integral_nonneg_of_ae
  filter_upwards [hpos] with z hz
  have hs : g z ^ 2 ≤ D ^ 2 := by
    rw [← sq_abs]
    exact (sq_le_sq₀ (abs_nonneg _) ((abs_nonneg _).trans (hb z))).mpr (hb z)
  have hh := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hs hz.1) (sq_nonneg x)
  change 0 ≤ D ^ 2 * p z * (x * x) + 2 * (g z * u z) * x + q z
  linarith only [hh, hz.2.2 (g z * x)]

/-- Use the local Gram inequality for all slopes. Test first with
the constant one to determine the mass, then bound the logarithmic
endpoint difference using that common mass. -/
theorem native_path_comparison : nativePathComparisonContract := by
  intro X _ σ _ _ W α B M hW hα hB hM hs
  obtain ⟨ℓ, hb, hℓ, hc, hpath⟩ := hs
  have hsq (ψ : ℝ → ℝ) (D : ℝ) (hψ : ContDiff ℝ ∞ ψ) (hd : ∀ t, |deriv ψ t| ≤ D) :
      ((∫ z, ψ (W z) ∂σ 1) - ∫ z, ψ (W z) ∂σ 0) ^ 2 ≤
        D ^ 2 * (2 * α * M) * ((∫ z, ℓ z ∂σ 0) - ∫ z, ℓ z ∂σ 1) := by
    refine native_path_square _ _ _ (hc ψ hψ) hℓ ?_
    intro s hsi
    obtain ⟨p, u, q, hp, hu, hq, hpos, he, hg, hf⟩ := hpath s hsi
    refine ⟨_, _, hf ψ hψ, hg, ?_⟩
    intro t
    have hmeas := (hψ.continuous_deriv (by simp)).measurable.comp hW
    have hh := integrated_gram hp hu hq hpos hmeas (D := D) (fun z => hd (W z)) t
    have hi := native_partition_energy (σ s) p α M hp hα he
    have ht := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hi
      (sq_nonneg D)) (sq_nonneg t)
    simp only [Function.comp_apply] at hh
    linarith only [hh, ht]
  have hm : (σ 1).real univ = (σ 0).real univ := by
    have hh := hsq (fun _ => 1) 0 contDiff_const (by simp)
    have he : ((σ 1).real univ - (σ 0).real univ) ^ 2 ≤ 0 := by simpa using hh
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm he (sq_nonneg _)))
  refine ⟨hm, ?_⟩
  intro ψ D hψ hD hd
  have hle (ν : Measure X) [IsFiniteMeasure ν] : |∫ z, ℓ z ∂ν| ≤ B * ν.real univ := by
    rw [← Real.norm_eq_abs]
    exact norm_integral_le_of_norm_le_const (Eventually.of_forall fun z => by simpa using hb z)
  have he : (∫ z, ℓ z ∂σ 0) - (∫ z, ℓ z ∂σ 1) ≤ 2 * B * (σ 0).real univ := by
    have hh := hle (σ 1)
    rw [hm] at hh
    linarith only [(abs_le.mp hh).1, (abs_le.mp (hle (σ 0))).2]
  apply (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp
  rw [sq_abs, mul_pow, Real.sq_sqrt (by positivity)]
  exact (hsq ψ D hψ hd).trans
    ((mul_le_mul_of_nonneg_left he (by positivity)).trans_eq (by ring))

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_path_comparison))

end DifferentialGeometry.PDE.RicciFlow
end
