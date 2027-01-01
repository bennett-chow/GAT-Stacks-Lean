/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeRowEnergyTransfer

/-! # Recover a square bound from compact duality -/
noncomputable section
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.VectorField
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Analysis.Sobolev DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open scoped BoundedContinuousFunction ENNReal Manifold ContDiff Topology InnerProductSpace NNReal
namespace DifferentialGeometry.PDE.RicciFlow
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Integral.DivergenceTheorem

local notation "Sc" => C^∞⟮I, M; ℝ⟯

attribute [local instance] normedAddCommGroupTangentSpace normedSpaceTangentSpace

/-- An inequality on compact smooth tests yields square integrability and
compact approximation without prior integrability of the tested function. -/
def nativeCutoffDualContract (ν : Measure M) : Prop :=
  IsFiniteMeasure ν → ∀ D : C^∞⟮I, M; ℝ⟯, ∀ q m : ℝ, 0 < q → 0 ≤ m →
    (∃ χ : ℕ → C^∞⟮I, M; ℝ⟯, (∀ j, HasCompactSupport (χ j)) ∧
      (∀ j x, χ j x ∈ Icc 0 1) ∧ (∀ x, Tendsto (fun j => χ j x) atTop (𝓝 1))) →
    (∀ h : C^∞⟮I, M; ℝ⟯, HasCompactSupport h →
      2 * q * (∫ x, h x * D x ∂ν) ^ 2 ≤ m * ∫ x, h x ^ 2 ∂ν) →
    Integrable (fun x => D x ^ 2) ν ∧ 2 * q * (∫ x, D x ^ 2 ∂ν) ≤ m ∧
      ∃ h : ℕ → C^∞⟮I, M; ℝ⟯, (∀ j, HasCompactSupport (h j)) ∧
        Tendsto (fun j => ∫ x, (D x - h j x) ^ 2 ∂ν) atTop (𝓝 0)

open private mass_limit from RicciFlow.Geometry.Flow.RicciFlow.NativeActionLimit

omit [I.Boundaryless] [SigmaCompactSpace M] [FiniteDimensional ℝ E]
  [IsManifold I ∞ M] [T2Space M] in
/-- First bound the single-cutoff integral, then apply Fatou. Domination
for the approximation becomes available only after this step. -/
theorem native_cutoff_dual (ν : Measure M) : nativeCutoffDualContract (I := I) ν := by
  intro hν D q m hq hm hχ hb
  obtain ⟨χ, hs, hr, ht⟩ := hχ
  let h : ℕ → Sc := fun j => ⟨_, (χ j).contMDiff.mul D.contMDiff⟩
  have hc (j) : HasCompactSupport (h j) := (hs j).mul_right
  let f := fun j x => h j x * D x
  have hf (j x) : f j x = χ j x * D x ^ 2 := by
    change χ j x * D x * D x = _
    rw [sq, mul_assoc]
  have hq' := mul_pos two_pos hq
  have hi (j) : Integrable (f j) ν ∧ (∀ᵐ x ∂ν, 0 ≤ f j x) ∧
      (∫ x, f j x ∂ν) ≤ m / (2 * q) := by
    have h1 : Integrable (f j) ν :=
      ((h j).contMDiff.continuous.mul D.contMDiff.continuous).integrable_of_hasCompactSupport
        (hc j).mul_right
    have h2 (x) : 0 ≤ f j x := by
      rw [hf]
      exact mul_nonneg (hr j x).1 (sq_nonneg _)
    refine ⟨h1, Eventually.of_forall h2, ?_⟩
    have hp : (∫ x, h j x ^ 2 ∂ν) ≤ ∫ x, f j x ∂ν := by
      apply integral_mono _ h1
      · intro x
        rw [hf]
        change (χ j x * D x) ^ 2 ≤ _
        rw [mul_pow]
        exact mul_le_mul_of_nonneg_right (by
          rw [sq]
          exact mul_le_of_le_one_right (hr j x).1 (hr j x).2) (sq_nonneg _)
      · simp only [sq]
        exact ((h j).contMDiff.continuous.mul
          (h j).contMDiff.continuous).integrable_of_hasCompactSupport (hc j).mul_right
    rcases (integral_nonneg (μ := ν) (f := f j) (fun x => h2 x)).eq_or_lt with hz | hz
    · rw [← hz]
      exact div_nonneg hm hq'.le
    apply (le_div_iff₀' hq').mpr
    apply le_of_mul_le_mul_right _ hz
    rw [mul_assoc, ← sq]
    exact (hb (h j) (hc j)).trans (mul_le_mul_of_nonneg_left hp hm)
  have hlim : ∀ᵐ x ∂ν, Tendsto (fun j => f j x) atTop (𝓝 (D x ^ 2)) := by
    filter_upwards [] with x
    simp only [hf]
    simpa only [one_mul] using (ht x).mul_const (D x ^ 2)
  have hl := (tendsto_const_nhds (α := ℕ) (f := atTop)
    (x := ENNReal.ofReal (m / (2 * q)))).liminf_eq
  obtain ⟨hiD, _, hle⟩ := mass_limit ν f (fun x => D x ^ 2) (fun _ => m / (2 * q))
    hi hlim (hl.trans_lt ENNReal.ofReal_lt_top)
  rw [hl, ENNReal.toReal_ofReal (div_nonneg hm hq'.le)] at hle
  refine ⟨hiD, (le_div_iff₀' hq').mp hle, h, hc, ?_⟩
  have hz : (0 : ℝ) = ∫ _ : M, (0 : ℝ) ∂ν := (integral_zero _ _).symm
  conv_rhs => rw [hz]
  apply tendsto_integral_of_dominated_convergence (fun x => D x ^ 2)
    (fun j => ((D.contMDiff.continuous.sub (h j).contMDiff.continuous).pow
      2).aestronglyMeasurable) hiD
  · intro j
    filter_upwards [] with x
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    change (D x - χ j x * D x) ^ 2 ≤ _
    rw [← one_sub_mul, mul_pow]
    exact mul_le_of_le_one_left (sq_nonneg _)
      (pow_le_one₀ (sub_nonneg.mpr (hr j x).2) (sub_le_self _ (hr j x).1))
  filter_upwards [] with x
  change Tendsto (fun j => (D x - χ j x * D x) ^ 2) atTop (𝓝 0)
  simpa only [one_mul, sub_self, zero_pow (by decide : 2 ≠ 0)] using
    ((tendsto_const_nhds (x := D x)).sub ((ht x).mul_const (D x))).pow 2

end DifferentialGeometry.PDE.RicciFlow
end
