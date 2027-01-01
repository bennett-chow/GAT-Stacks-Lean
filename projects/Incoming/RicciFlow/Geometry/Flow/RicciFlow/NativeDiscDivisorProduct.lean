/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscReferenceCores

/-! # Local equations of the exceptional product -/
noncomputable section
open scoped Matrix.Norms.Elementwise Topology ENNReal NNReal ContDiff
open Filter Set MeasureTheory
namespace DifferentialGeometry.PDE.RicciFlow

open Metric

/-- Multiply the given individual divisor-frame equations,
including all zeros and the empty divisor. -/
def nativeDiscDivisorProductContract : Prop :=
  ∀ {X E ι : Type*} [TopologicalSpace X] [NormedAddCommGroup E] [NormedSpace ℂ E]
    [Fintype ι] (T : X → OpenPartialHomeomorph X E) (U : X → Set E) (r : X → ι → ℝ),
    (∀ i, Continuous (fun x => r x i)) → (∀ x i, r x i ∈ Icc (0 : ℝ) 1) →
    (∀ p i, ∃ (L : E → ℝ) (D : E → ℂ), ContDiffOn ℝ 2 L (U p) ∧ AnalyticOnNhd ℂ D (U p) ∧
      ∀ z ∈ U p, r ((T p).symm z) i = Real.exp (L z) * ‖D z‖ ^ 2) →
    let R := fun x => ∏ i, r x i
    Continuous R ∧ (∀ x, R x ∈ Icc (0 : ℝ) 1) ∧
    ∀ p, ∃ (L : E → ℝ) (D : E → ℂ), ContDiffOn ℝ 2 L (U p) ∧ AnalyticOnNhd ℂ D (U p) ∧
      ∀ z ∈ U p, R ((T p).symm z) = Real.exp (L z) * ‖D z‖ ^ 2

/-- No division is needed in the local frame identity. The
exceptional product therefore agrees on the divisor too. -/
theorem native_disc_divisor_product : nativeDiscDivisorProductContract := by
  intro X E ι _ _ _ _ T U r hc hr he R
  refine ⟨continuous_finsetProd (f := fun i x => r x i) Finset.univ (fun i _ => hc i),
    fun x => ⟨Finset.prod_nonneg fun i _ => (hr x i).1,
      Finset.prod_le_one₀ (fun i _ => (hr x i).1) (fun i _ => (hr x i).2)⟩, ?_⟩
  intro p
  choose L D hL hD hd using he p
  refine ⟨fun z => ∑ i, L i z, fun z => ∏ i, D i z,
    ContDiffOn.sum (f := L) (fun i _ => hL i),
    Finset.univ.analyticOnNhd_fun_prod (f := D) (fun i _ => hD i), ?_⟩
  intro z hz
  rw [Real.exp_sum, norm_prod, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ => hd i z hz

end DifferentialGeometry.PDE.RicciFlow
end
