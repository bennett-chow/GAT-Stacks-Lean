/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Operator.TwoFieldCalibration
import RicciFlow.Analysis.Integration.FiniteL1Combination
import Mathlib.Data.Fin.VecNotation

/-!
# L1 assembly of two source calibration fields

The two actual weighted scores and three actual directional errors produce
integrable vanishing frequency errors. The coefficients are fixed before
the source index tends to its limit. No uniformity in frequency is claimed.
-/

noncomputable section
open MeasureTheory Filter
open scoped Topology
namespace MeasureTheory
/-- Two fixed real multiples preserve vanishing L1 errors on varying sources. -/
private theorem tendsto_abs_two {J : Type*} {Ω : J → Type*} [∀ i, MeasurableSpace (Ω i)]
    {μ : (i : J) → Measure (Ω i)} {l : Filter J}
    {f g : (i : J) → Ω i → ℝ} (a b : ℝ)
    (hf : ∀ i, Integrable (f i) (μ i)) (hg : ∀ i, Integrable (g i) (μ i))
    (hf0 : Tendsto (fun i => ∫ x, |f i x| ∂μ i) l (𝓝 0))
    (hg0 : Tendsto (fun i => ∫ x, |g i x| ∂μ i) l (𝓝 0)) :
    Tendsto (fun i => ∫ x, |a * f i x + b * g i x| ∂μ i) l (𝓝 0) := by
  have hi : ∀ i j, j ∈ (Finset.univ : Finset (Fin 2)) →
      Integrable ((![f i, g i]) j) (μ i) := by
    intro i
    exact Fin.forall_fin_two.mpr ⟨fun _ => hf i, fun _ => hg i⟩
  have hl : ∀ j ∈ (Finset.univ : Finset (Fin 2)),
      Tendsto (fun i => ∫ x, ‖(![f i,g i]) j x‖ ∂μ i) l (𝓝 0) := by
    refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
    · intro _
      simpa only [Matrix.cons_val_zero, Real.norm_eq_abs] using hf0
    · intro _
      simpa only [Matrix.cons_val_one, Matrix.cons_val_zero, Real.norm_eq_abs] using hg0
  have hh := tendsto_integral_norm_finset_smul Finset.univ ![a,b] hi hl
  simpa only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    smul_eq_mul, Real.norm_eq_abs] using hh
end MeasureTheory

noncomputable section
open Bundle MeasureTheory Filter
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.Geometry.Operator
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [MeasurableSpace M] {J : Type*} {l : Filter J} {μ : J → Measure M}

/-- The actual combined score is integrable and vanishes in L1 from the two coordinate scores. -/
theorem two_field_score_l1
    (g : J → SmoothRiemannianMetric I M) (m X Y : J → M → ℝ) (a b : ℝ)
    (B H : J → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hB : ∀ i, Integrable (fun x => weightedDivergence (g i) (m i) (B i) x + X i x / 2) (μ i))
    (hH : ∀ i, Integrable (fun x => weightedDivergence (g i) (m i) (H i) x + Y i x / 2) (μ i))
    (hB0 : Tendsto (fun i => ∫ x,
      |weightedDivergence (g i) (m i) (B i) x + X i x / 2| ∂μ i) l (𝓝 0))
    (hH0 : Tendsto (fun i => ∫ x,
      |weightedDivergence (g i) (m i) (H i) x + Y i x / 2| ∂μ i) l (𝓝 0)) :
    (∀ i, Integrable (fun x => weightedDivergence (g i) (m i) (a • B i + b • H i) x +
      (a * X i x + b * Y i x) / 2) (μ i)) ∧
    Tendsto (fun i => ∫ x,
      |weightedDivergence (g i) (m i) (a • B i + b • H i) x +
        (a * X i x + b * Y i x) / 2| ∂μ i) l (𝓝 0) := by
  constructor
  · intro i
    simp_rw [weightedDivergence_two_field_score]
    convert ((hB i).const_mul a).add ((hH i).const_mul b) using 1
  · simpa only [weightedDivergence_two_field_score, Pi.add_apply] using
      MeasureTheory.tendsto_abs_two a b hB hH hB0 hH0

omit [FiniteDimensional ℝ E] in
/-- Three coordinate errors give an integrable combined directional error vanishing in L1. -/
theorem two_field_directional_error_l1
    (X Y : J → C^∞⟮I, M; ℝ⟯) (a b : ℝ)
    (B H : J → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (h₁ : ∀ i, Integrable (fun x => mvfderiv I (X i) x (B i x) - 1) (μ i))
    (h₂ : ∀ i, Integrable (fun x =>
      mvfderiv I (Y i) x (B i x) + mvfderiv I (X i) x (H i x)) (μ i))
    (h₃ : ∀ i, Integrable (fun x => mvfderiv I (Y i) x (H i x) - 1) (μ i))
    (h₁0 : Tendsto (fun i => ∫ x, |mvfderiv I (X i) x (B i x) - 1| ∂μ i) l (𝓝 0))
    (h₂0 : Tendsto (fun i => ∫ x,
      |mvfderiv I (Y i) x (B i x) + mvfderiv I (X i) x (H i x)| ∂μ i) l (𝓝 0))
    (h₃0 : Tendsto (fun i => ∫ x, |mvfderiv I (Y i) x (H i x) - 1| ∂μ i) l (𝓝 0)) :
    (∀ i, Integrable (fun x =>
      mvfderiv I (a • X i + b • Y i) x ((a • B i + b • H i) x) - (a ^ 2 + b ^ 2)) (μ i)) ∧
    Tendsto (fun i => ∫ x,
      |mvfderiv I (a • X i + b • Y i) x ((a • B i + b • H i) x) -
        (a ^ 2 + b ^ 2)| ∂μ i) l (𝓝 0) := by
  have h12 := fun i => ((h₁ i).const_mul (a ^ 2)).add ((h₂ i).const_mul (a * b))
  have h120 := MeasureTheory.tendsto_abs_two (a ^ 2) (a * b) h₁ h₂ h₁0 h₂0
  constructor
  · intro i
    simp_rw [directional_two_field_error]
    convert (h12 i).add ((h₃ i).const_mul (b ^ 2)) using 1
  · simpa only [directional_two_field_error, Pi.add_apply, one_mul] using
      MeasureTheory.tendsto_abs_two 1 (b ^ 2) h12 h₃ h120 h₃0
end DifferentialGeometry.Geometry.Operator

