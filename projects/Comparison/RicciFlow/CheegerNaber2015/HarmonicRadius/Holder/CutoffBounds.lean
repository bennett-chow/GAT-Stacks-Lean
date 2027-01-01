/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.HarmonicRadius.Holder.InteriorEstimate
import RicciFlow.CheegerNaber2015.HarmonicRadius.Compactness.ScalarFluxBounds

/-! # Uniform cutoff bounds and reconstruction of the gradient from directional components -/

noncomputable section
open Set Filter Metric
open scoped Topology ContDiff NNReal
namespace DifferentialGeometry.HarmonicRadius
open Tensor.Coordinates

variable {X T : Type*} {U : Set X}

def BoundedScalarFamilyOn (U : Set X) (f : T → X → ℝ) : Prop :=
  ∃ C : ℝ≥0, ∀ s, ∀ x ∈ U, |f s x| ≤ C

theorem boundedScalarFamilyOn_of_le {f : T → X → ℝ} {C : ℝ}
    (h : ∀ s, ∀ x ∈ U, |f s x| ≤ C) : BoundedScalarFamilyOn U f :=
  ⟨Real.toNNReal C, fun s x hx => (h s x hx).trans (Real.le_coe_toNNReal _)⟩

theorem BoundedScalarFamilyOn.add {f g : T → X → ℝ} (hf : BoundedScalarFamilyOn U f)
    (hg : BoundedScalarFamilyOn U g) : BoundedScalarFamilyOn U (fun s x => f s x + g s x) := by
  obtain ⟨A, hA⟩ := hf
  obtain ⟨B, hB⟩ := hg
  exact ⟨A + B, fun s x hx => (abs_add_le ..).trans (add_le_add (hA s x hx) (hB s x hx))⟩

theorem BoundedScalarFamilyOn.mul {f g : T → X → ℝ} (hf : BoundedScalarFamilyOn U f)
    (hg : BoundedScalarFamilyOn U g) : BoundedScalarFamilyOn U (fun s x => f s x * g s x) := by
  obtain ⟨A, hA⟩ := hf
  obtain ⟨B, hB⟩ := hg
  exact ⟨A * B, fun s x hx => (abs_mul ..).trans_le
    (mul_le_mul (hA s x hx) (hB s x hx) (abs_nonneg _) A.coe_nonneg)⟩

theorem boundedScalarFamilyOn_sum {I : Type*} [Fintype I] {f : I → T → X → ℝ}
    (hf : ∀ i, BoundedScalarFamilyOn U (f i)) :
    BoundedScalarFamilyOn U (fun s x => ∑ i, f i s x) := by
  choose C hC using hf
  exact ⟨∑ i, C i, fun s x hx => (Finset.abs_sum_le_sum_abs _ _).trans
    ((Finset.sum_le_sum fun i _ => hC i s x hx).trans_eq (NNReal.coe_sum ..).symm)⟩

theorem BoundedScalarFamilyOn.congr {f g : T → X → ℝ} (hf : BoundedScalarFamilyOn U f)
    (heq : ∀ s, EqOn (f s) (g s) U) : BoundedScalarFamilyOn U g := by
  obtain ⟨C, hC⟩ := hf
  exact ⟨C, fun s x hx => (heq s hx) ▸ hC s x hx⟩

theorem boundedScalarFamilyOn_of_compact_support [TopologicalSpace X] {f : X → ℝ}
    (hf : Continuous f) (hc : HasCompactSupport f) : BoundedScalarFamilyOn U (fun _ : T => f) := by
  obtain ⟨C, hC⟩ := hc.exists_bound_of_continuous hf
  exact boundedScalarFamilyOn_of_le fun _ x _ => hC x

variable {n : ℕ}
local notation "E" => Coordinates n
local notation "I" => ModelIndex n

theorem covector_norm_le_of_basis {p : E →L[ℝ] ℝ} (C : I → ℝ≥0)
    (hC : ∀ i, |p (modelBasis n i)| ≤ C i) :
    ‖p‖ ≤ ∑ i, (C i : ℝ) * modelBasisBound n := by
  apply p.opNorm_le_bound (Finset.sum_nonneg fun i _ => mul_nonneg (C i).coe_nonneg
    (modelBasisBound_pos n).le)
  intro x
  have heq : p x = ∑ i, ((modelBasis n).coord i x) * p (modelBasis n i) := by
    conv_lhs => rw [← (modelBasis n).sum_repr x]
    simp only [map_sum, map_smul, smul_eq_mul, Module.Basis.coord_apply]
  rw [heq, Finset.sum_mul]
  apply (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [abs_mul]
  have hh := (((modelBasis n).coord i).toContinuousLinearMap.le_opNorm x).trans
    (mul_le_mul_of_nonneg_right (modelBasis_norm_bounds i).2 (norm_nonneg x))
  exact (mul_le_mul hh (hC i) (abs_nonneg _) (mul_nonneg (modelBasisBound_pos n).le
    (norm_nonneg _))).trans_eq (by ring)

theorem exists_norm_fderiv_bound_of_partials {u : T → E → ℝ} {V : Set E}
    (hD : ∀ i, BoundedScalarFamilyOn V (fun s => partialDeriv i (u s))) :
    ∃ C : ℝ≥0, ∀ s, ∀ x ∈ V, ‖fderiv ℝ (u s) x‖ ≤ C := by
  choose C hC using hD
  refine ⟨Real.toNNReal (∑ i, (C i : ℝ) * modelBasisBound n), fun s x hx => ?_⟩
  exact (covector_norm_le_of_basis C (fun i => hC i s x hx)).trans (Real.le_coe_toNNReal _)

end DifferentialGeometry.HarmonicRadius
