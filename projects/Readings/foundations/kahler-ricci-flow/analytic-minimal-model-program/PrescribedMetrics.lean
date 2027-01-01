/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import RicciFlow.Analysis.Elliptic.PrescribedScale
import RicciFlow.Analysis.Elliptic.ReferenceCalculus
import Mathlib.Analysis.InnerProductSpace.Laplacian

/-! # Numerical hypotheses of the smooth uniform Sobolev theorem

The analytic input below is the implication for the given family
of smooth metrics. We verify its class and entropy hypotheses.
-/

open Real Set Filter InnerProductSpace Laplacian
open scoped Topology

namespace MeasureTheory

variable {Z : Type*} [MeasurableSpace Z]
  {V : Measure Z} {f : ℕ → Z → ℝ} {g : Z → ℝ} {d : ℕ}
  {P : ℕ → Set (Z → ℝ)} {m : ℕ → (Z → ℝ) → Measure Z}

/-- A single exponential integrability theorem in the fixed metric.
Each chart is centered at its base point with unitary differential.
The real disk Laplacian is four times the complex Hessian. -/
def HasReferenceAlpha [TopologicalSpace Z] (V : Measure Z)
    (χ : Z → (Fin d → ℂ) → Z) : Prop :=
  ∃ a E : ℝ, 0 < a ∧ ∀ u : Z → ℝ, Continuous u → (∀ x, u x ≤ 0) → (∃ x, u x = 0) →
    (∀ x, ContDiffAt ℝ 2 (u ∘ χ x) 0) →
    (∀ x (e : Fin d → ℂ), -(4 * ∑ i, ‖e i‖ ^ 2) ≤
      Δ (fun z : ℂ => u (χ x (z • e))) 0) →
    (∫ x, exp (-a * u x) ∂V) ≤ E

/-- Control the varying background by a constant times the fixed
metric, then divide the normalized potential by that same constant. -/
theorem HasReferenceAlpha.varying [TopologicalSpace Z] [CompactSpace Z]
    {χ : Z → (Fin d → ℂ) → Z} {S : Z → Fin d → ℝ} {δ : ℕ → ℝ} {w : ℕ → Z → ℝ}
    (fixed : HasReferenceAlpha V χ) (cs : Continuous S) (small : ∀ j, δ j ≤ 1)
    (cw : ∀ j, Continuous (w j)) (neg : ∀ j x, w j x ≤ 0) (zero : ∀ j, ∃ x, w j x = 0)
    (smooth : ∀ j x, ContDiffAt ℝ 2 (w j ∘ χ x) 0)
    (positive : ∀ j x (e : Fin d → ℂ), -(4 * ∑ i, (S x i + δ j) * ‖e i‖ ^ 2) ≤
      Δ (fun z : ℂ => w j (χ x (z • e))) 0) :
    ∃ a E : ℝ, 0 < a ∧ ∀ j, (∫ x, exp (-a * w j x) ∂V) ≤ E := by
  obtain ⟨a, E, ha, bound⟩ := fixed
  obtain ⟨B, hb⟩ := isCompact_univ.exists_bound_of_continuousOn cs.continuousOn
  let K := |B| + 1
  have hk : 0 < K := by unfold K; positivity
  refine ⟨a * K⁻¹, E, by positivity, fun j => ?_⟩
  have test (x) (e : Fin d → ℂ) : -(4 * ∑ i, ‖e i‖ ^ 2) ≤
      Δ (fun z : ℂ => K⁻¹ * w j (χ x (z • e))) 0 := by
    have scale : (∑ i, (S x i + δ j) * ‖e i‖ ^ 2) ≤ K * ∑ i, ‖e i‖ ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      have le : S x i ≤ B := (le_abs_self _).trans
        ((norm_le_pi_norm (S x) i).trans (hb x (mem_univ x)))
      exact add_le_add (le.trans (le_abs_self B)) (small j)
    have line : ContDiffAt ℝ 2 (fun z : ℂ => z • e) 0 := by fun_prop
    have comp := (show ContDiffAt ℝ 2 (w j ∘ χ x) ((0 : ℂ) • e) by
        simpa only [zero_smul] using smooth j x).comp 0 line
    have sm : ContDiffAt ℝ 2 (fun z : ℂ => w j (χ x (z • e))) 0 := comp
    change _ ≤ Δ (K⁻¹ • (fun z : ℂ => w j (χ x (z • e)))) 0
    rw [laplacian_smul _ sm, smul_eq_mul, le_inv_mul_iff₀ hk]
    linarith [positive j x e]
  obtain ⟨x, hx⟩ := zero j
  have h := bound (fun x => K⁻¹ * w j x) (continuous_const.mul (cw j))
    (fun y => mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hk.le) (neg j y))
    ⟨x, by rw [hx, mul_zero]⟩ (fun y => (smooth j y).const_smul (K⁻¹ : ℝ)) test
  simpa only [neg_mul, mul_assoc] using h

/-- Density of the probability volume of the solution, using multiplier
c and class volume D. -/
noncomputable def relativeEntropyDensity (c D : ℝ) (f : Z → ℝ) (k : ℕ) (x : Z) : ℝ :=
  (c * f x / D) * |log (c * f x / D)| ^ k

/-- The prescribed-volume equations and the external smooth inputs.
The spectrum S and the Stokes identities determine the volumes and
mixed intersections. The alpha estimate is for the fixed background. The last implication
is the smooth case of Guo–Phong–Song–Sturm, arXiv:2405.18280,
Definition 1.1 and Theorem 1.1(2), at exponent d + 1. -/
def HasPrescribedMetrics [TopologicalSpace Z]
    (V : Measure Z) (f : ℕ → Z → ℝ) (J : Z → ℝ) (δ : ℕ → ℝ) (d : ℕ)
    (P : ℕ → Set (Z → ℝ)) (m : ℕ → (Z → ℝ) → Measure Z) : Prop :=
  ∃ (C : ℕ → ReferenceCalculus Z d) (D I c : ℕ → ℝ) (w : ℕ → Z → ℝ)
    (S : Z → Fin d → ℝ) (χ : Z → (Fin d → ℂ) → Z),
    Continuous S ∧ (∀ x i, 0 ≤ S x i) ∧ (∀ᵐ x ∂V, ∏ i, S x i = J x) ∧
    (∀ j, D j = ∫ x, ∏ i, (S x i + δ j) ∂V) ∧
    (∀ j, I j = ∫ x, (∑ i, (S x i + δ j)) / d ∂V) ∧
    (∀ j, w j ∈ P j ∧ (∃ x, w j x = 0) ∧ (m j (w j)).real univ = D j ∧
      m j (w j) = (V.withDensity (fun x => ENNReal.ofReal (f j x))).withDensity
        (fun _ => ENNReal.ofReal (c j)) ∧ (C j).IsReference (m j (w j)) (w j)) ∧
    HasReferenceAlpha V χ ∧ (∀ j x, ContDiffAt ℝ 2 (w j ∘ χ x) 0) ∧
    (∀ j x (e : Fin d → ℂ), -(4 * ∑ i, (S x i + δ j) * ‖e i‖ ^ 2) ≤
      Δ (fun z : ℂ => w j (χ x (z • e))) 0) ∧
    ∀ A K : ℝ, 0 < A → 0 < K →
      (∀ j, I j ≤ A ∧ A⁻¹ ≤ D j) →
      (∀ j, Integrable (relativeEntropyDensity (c j) (D j) (f j) (d + 1)) V ∧
        (∫ x, relativeEntropyDensity (c j) (D j) (f j) (d + 1) x ∂V) ≤ K) →
      ∃ q S : ℝ, 1 < q ∧ 1 ≤ S ∧ ∀ j, (C j).Sobolev (m j (w j)) q S

/-- The class volume cancels before applying the entropy estimate. -/
theorem HasKltSmoothing.reference_entropy [IsFiniteMeasure V]
    (snc : HasKltSmoothing V f g) (nz : V ≠ 0) (pos : ∀ j x, 0 < f j x)
    {D c : ℕ → ℝ} {μ : ℕ → Measure Z} (hd : ∀ j, 0 < D j)
    (vol : ∀ j, (μ j).real univ = D j)
    (eq : ∀ j, μ j = (V.withDensity (fun x => ENNReal.ofReal (f j x))).withDensity
      (fun _ => ENNReal.ofReal (c j))) (k : ℕ) :
    ∃ K : ℝ, 0 < K ∧ ∀ j, Integrable (relativeEntropyDensity (c j) (D j) (f j) k) V ∧
      (∫ x, relativeEntropyDensity (c j) (D j) (f j) k x ∂V) ≤ K := by
  have ratios := fun j => prescribed_scale (pos j) (snc.1 j) (hd j) (vol j) (eq j)
  obtain ⟨K, hk, bound⟩ := snc.entropy nz pos (fun j => (ratios j).1) k
  refine ⟨K, hk, fun j => ?_⟩
  unfold relativeEntropyDensity
  simpa only [(ratios j).2.2.2] using bound j

end MeasureTheory
