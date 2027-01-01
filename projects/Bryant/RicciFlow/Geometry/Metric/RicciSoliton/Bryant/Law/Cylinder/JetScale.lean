/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/

import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Cylinder.ContractionJets
import DifferentialGeometry.Geometry.Metric.Tensor.Scaling
import Mathlib.Data.Nat.Choose.Sum

/-! # Scale-dependent estimates for derivatives of curvature contractions

The inverse length scale is a positive real. A starting power of two is
appropriate for curvature, while a normalized tensor starts with power zero.
All constants in the product estimate are independent of the evaluation point,
the scale and the input tensors. -/

noncomputable section
open Bundle Manifold
open scoped Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Tensor.RSTensor
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.Tensor BryantBlueprint
namespace BryantLaw
local notation "I₄" => 𝓘(ℝ, Euc 4)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (Euc 4) M] [IsManifold I₄ ∞ M]
  [T3Space M]
local notation "Field" => Tensor0SField (𝕜 := ℝ) (E := Euc 4) (H := Euc 4) (I := I₄) (M := M) ∞

/-- Bounds through order `m` at inverse length scale `w`, starting with power `d`. -/
def ScaleJetBound (g : SmoothRiemannianMetric I₄ M) {r : ℕ} (A : Field r) (x : M)
    (m d : ℕ) (w B : ℝ) : Prop :=
  ∀ j ≤ m, covariantJetSize g A j x ≤ B * w ^ (d+j)

theorem covariantJetSize_derivative (g : SmoothRiemannianMetric I₄ M) {r : ℕ}
    (A : Field r) (m : ℕ) (x : M) :
    covariantJetSize g (metricNabla0S g A) m x = covariantJetSize g A (m+1) x := by
  obtain ⟨e,he⟩ := BryantComparison.exists_frame g x finrank_euclideanSpace_fin
  exact congrArg Real.sqrt (normSq0S_iterCov_shift g A m x e
    (metricInverseInBasis_of_orthonormal g e he)).symm

/-- Iterating covariant derivatives before measuring their norm adds their orders. -/
theorem covariantJetSize_iter (g : SmoothRiemannianMetric I₄ M) {r : ℕ} (A : Field r)
    (j m : ℕ) (x : M) :
    covariantJetSize g (iterCov g r A j) m x = covariantJetSize g A (j+m) x := by
  induction j generalizing m with
  | zero => rw [Nat.zero_add]; rfl
  | succ j ih =>
    change covariantJetSize g (metricNabla0S g (iterCov g r A j)) m x = _
    rw [covariantJetSize_derivative,ih]
    congr 1
    omega

/-- The finite-dimensional and Leibniz constants for a double metric trace. -/
def doubleTraceConstant (r j : ℕ) : ℝ :=
  (√((4 : ℝ) ^ (r+j+2)) * √((4 : ℝ) ^ ((r+2)+j+2))) * (2:ℝ)^j

theorem doubleTraceConstant_nonneg (r j : ℕ) : 0 ≤ doubleTraceConstant r j := by
  unfold doubleTraceConstant
  positivity

/-- Bounds on both input jets give the natural sum of their scaling powers
for every product followed by two contractions. -/
theorem doubleContract_scale_bound (g : SmoothRiemannianMetric I₄ M) {a b r : ℕ}
    (σ : Fin (a + b) ≃ Fin ((r + 2) + 2)) (A : Field a) (B : Field b)
    (x : M) {j d e : ℕ} {w K L : ℝ} (hw : 0 ≤ w) (hK : 0 ≤ K)
    (hA : ScaleJetBound g A x j d w K) (hB : ScaleJetBound g B x j e w L) :
    covariantJetSize g (doubleContract g σ A B) j x ≤
      doubleTraceConstant r j * (K*L) * w ^ (d+e+j) := by
  let V := (K*L) * w ^ (d+e+j)
  have hsum : (∑ c ∈ Finset.range (j+1), (j.choose c : ℝ) * covariantJetSize g A c x *
      covariantJetSize g B (j-c) x) ≤ (2:ℝ)^j * V := by
    calc
      _ ≤ ∑ c ∈ Finset.range (j+1), (j.choose c : ℝ) * V := by
        apply Finset.sum_le_sum
        intro c hc
        have hc' : c ≤ j := Nat.le_of_lt_succ (Finset.mem_range.mp hc)
        rw [mul_assoc]
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
        calc
          _ ≤ (K*w^(d+c)) * (L*w^(e+(j-c))) :=
            mul_le_mul (hA c hc') (hB _ (Nat.sub_le ..)) (covariantJetSize_nonneg ..)
              (mul_nonneg hK (pow_nonneg hw _))
          _ = V := by
            dsimp only [V]
            rw [show d+e+j = (d+c)+(e+(j-c)) by omega, pow_add]
            ring
      _ = _ := by
        rw [← Finset.sum_mul]
        congr 1
        exact_mod_cast Nat.sum_range_choose j
  exact (doubleContract_jet_bound g σ A B j x).trans
    ((mul_le_mul_of_nonneg_left hsum (by positivity)).trans_eq (by
      unfold doubleTraceConstant V
      ring))

end BryantLaw
