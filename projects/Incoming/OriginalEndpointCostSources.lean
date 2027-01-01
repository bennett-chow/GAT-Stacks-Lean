/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeEndpointCost
import OriginalGaussianLiftSources

/-! # A signed majorant for the physical comparison -/
noncomputable section
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.VectorField
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Analysis.Sobolev DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Laplacian.MetricExtension
open DifferentialGeometry.Geometry.Riemannian
open scoped BoundedContinuousFunction ENNReal Manifold ContDiff Topology InnerProductSpace NNReal
namespace DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.ComplexDifferential.KahlerDirichletHessian

/-- The coefficients are fixed before specifying the smooth distance
trial, the physical rows or the two truncation weights. -/
def nativePricedProfilesContract : Prop :=
  ∃ c : ℝ, 0 ≤ c ∧ ∀ R : ℝ, 8 ≤ R → ∃ C : ℝ, 1 ≤ C ∧ ∀ L : ℕ,
    ∃ f h : ℝ → ℝ, ContDiff ℝ ∞ f ∧ ContDiff ℝ ∞ h ∧
      HasCompactSupport f ∧ HasCompactSupport h ∧ (∀ x, 0 ≤ f x) ∧ (∀ y, 0 ≤ h y) ∧
      ∀ x y A F Y : ℝ, (L : ℝ) ≤ A → F ∈ Icc 0 A →
        let U := Y - x - (A - L)
        let D := nativePlaneDerivative
        (f x * h y ≠ 0 → |Y - F| ≤ 1 → |U| ≤ A + L + 6) ∧
        ∀ χ θ τ Q : ℝ, χ ∈ Icc 0 1 → θ ∈ Icc 0 1 → 0 ≤ τ →
          (χ ≠ 0 → |Y - F| ≤ 1) →
          Q ∈ Icc 0 1 → (Q ≠ 0 → |x| ≤ 4 ∧ |y| ≤ 4) →
          χ * θ * U * (D f x * h y) -
              χ * τ * (D (D f) x * h y + f x * D (D h) y) / 4 ≤
            nativeProfileMajorant L R c C A x F χ θ τ Q

private lemma charge_operator {p r χ τ C T d S : ℝ}
    (hc : χ ∈ Icc 0 1) (ht : 0 ≤ τ) (hC : 0 ≤ C) (hT : 0 ≤ T) (hd : 0 ≤ d) (hS : 0 ≤ S)
    (hop : -(p + r) ≤ C * (1 + T) + d * S) :
    -(χ * τ * (p + r) / 4) ≤ (C * (1 + T) + d * S) * τ := by
  have h₁ := mul_le_mul_of_nonneg_left hop (mul_nonneg hc.1 ht)
  have h₂ := mul_le_of_le_one_left (mul_nonneg ht
    (show 0 ≤ C * (1 + T) + d * S by positivity)) hc.2
  linarith only [h₁, h₂, mul_nonneg (show 0 ≤ C * (1 + T) + d * S by positivity) ht]

/-- Use the same spatial weight in both terms. The signed bound is
valid at the zero cutoff as well as on the smoothing compact. -/
theorem native_priced_profiles : nativePricedProfilesContract := by
  obtain ⟨c, hc, hr⟩ := native_weighted_profiles
  refine ⟨c, hc, ?_⟩
  intro R hR
  obtain ⟨C, hC, hl⟩ := hr R hR
  refine ⟨C, hC, ?_⟩
  intro L
  obtain ⟨f, h, w, z, hf, hh, hfc, hhc, hf0, hh0, hprof⟩ := hl L
  refine ⟨f, h, hf, hh, hfc, hhc, hf0, hh0, ?_⟩
  intro x y A F Y hA hF U D
  obtain ⟨hs, he, hw, hz, hw0, hz0, hw1, hop⟩ := hprof x y
  have hL : 0 ≤ (L : ℝ) := by positivity
  constructor
  · intro hx hy
    obtain ⟨hl', hu⟩ := hs hx
    obtain ⟨hd, hd'⟩ := abs_le.mp hy
    unfold U
    exact abs_le.mpr (by constructor <;> linarith only [hd, hd', hl', hu, hA, hL, hF.1, hF.2])
  intro χ θ τ Q hχ hθ hτ hy hQ hb
  have hq : Q / 2 ≤ w x y := by
    by_cases h0 : Q = 0
    · rw [h0, zero_div]
      exact hw.1
    exact (div_le_div_of_nonneg_right hQ.2 (by norm_num : (0 : ℝ) ≤ 2)).trans
      (hw1 (hb h0).1 (hb h0).2)
  have hbase := native_endpoint_cost L A x F Y (w x y) (z x y) χ θ C
    (nativeCappedShift L L x) Q hL hA hF hχ hθ hy hw hz hw0 hz0 hQ hq
  have ht (j : ℕ) : 0 ≤ nativeCappedShift L j x :=
    le_min (Real.exp_pos _).le (Real.exp_pos _).le
  have hcost := charge_operator hχ hτ (zero_le_one.trans hC) (ht L)
    (div_nonneg hc (by linarith : 0 ≤ R)) (Finset.sum_nonneg fun j _ => ht j) hop
  unfold D nativeProfileMajorant U
  rw [he, ← Finset.sum_mul]
  dsimp only at hbase
  linarith only [hbase, hcost]

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_priced_profiles))

end DifferentialGeometry.PDE.RicciFlow
end
