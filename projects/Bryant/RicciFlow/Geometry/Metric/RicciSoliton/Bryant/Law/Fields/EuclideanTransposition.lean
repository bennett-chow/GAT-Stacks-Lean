/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Fields.EuclideanSystem
import DifferentialGeometry.Analysis.Elliptic.Euclidean.WeakFormulation
import DifferentialGeometry.Analysis.Sobolev.Euclidean.Multiplication.SmoothCoefWeakPartialIBP

/-! # Moving derivatives off a compact Euclidean bundle test

These are the two integration-by-parts operations used to pass from the
distributional, fully transposed system to the first Sobolev weak form.
-/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ENNReal
open DifferentialGeometry.Analysis.Sobolev.Euclidean DeGiorgi

namespace BryantBlueprint

variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)

/-- The ordinary directional derivative in coordinate direction `i`. -/
def componentPartial (i : Fin d) (u : E → ℝ) (x : E) : ℝ :=
  fderiv ℝ u x (EuclideanSpace.single i 1)

theorem componentPartial_smooth {u : E → ℝ} (h : ContDiff ℝ ∞ u) (i : Fin d) :
    ContDiff ℝ ∞ (componentPartial i u) :=
  (h.fderiv_right (by simp)).clm_apply contDiff_const

/-- Flux of an adjoint scalar test for a smooth principal coefficient. -/
def componentTestFlux (A : E → Matrix (Fin d) (Fin d) ℝ) (ψ : E → ℝ) (i : Fin d)
    (x : E) : ℝ := ∑ j, A x j i * componentPartial j ψ x

theorem componentTestFlux_tsupport (A : E → Matrix (Fin d) (Fin d) ℝ)
    (ψ : E → ℝ) (i : Fin d) : tsupport (componentTestFlux A ψ i) ⊆ tsupport ψ := by
  apply closure_minimal _ (isClosed_tsupport _)
  intro x hx
  by_contra hn
  apply hx
  apply Finset.sum_eq_zero
  intro j _
  rw [show componentPartial j ψ x = 0 from image_eq_zero_of_notMem_tsupport
    (fun hz => hn (tsupport_fderiv_apply_subset (f := ψ) ℝ (EuclideanSpace.single j 1) hz)),
    mul_zero]

/-- The flux of a compact smooth test extends smoothly across the patch boundary. -/
theorem componentTestFlux_smooth {A : E → Matrix (Fin d) (Fin d) ℝ}
    {Ω : Set E} (hΩ : IsOpen Ω) (hA : ∀ i j, ContDiffOn ℝ ∞ (fun x => A x i j) Ω)
    {ψ : E → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hs : tsupport ψ ⊆ Ω) (i : Fin d) :
    ContDiff ℝ ∞ (componentTestFlux A ψ i) := by
  apply ContDiffOn.contDiff_of_tsupport_subset _ hΩ ((componentTestFlux_tsupport A ψ i).trans hs)
  apply ContDiffOn.sum
  intro j _
  exact (hA j i).mul (componentPartial_smooth hψ j).contDiffOn

/-- Transposition of the entire scalar divergence-form principal operator,
allowing nonsymmetric smooth matrices and an arbitrary first Sobolev solution. -/
theorem integral_componentTestFlux (A : E → Matrix (Fin d) (Fin d) ℝ)
    {Ω : Set E} (hΩ : IsOpen Ω) (hA : ∀ i j, ContDiffOn ℝ ∞ (fun x => A x i j) Ω)
    {u ψ : E → ℝ} (hu : MemW1pWitness 2 u Ω) (hψ : ContDiff ℝ ∞ ψ)
    (hc : HasCompactSupport ψ) (hs : tsupport ψ ⊆ Ω) :
    (∫ x in Ω, u x * ∑ i, componentPartial i (componentTestFlux A ψ i) x) =
      -∫ x in Ω, ∑ i, matMulE (A x) (hu.weakGrad x) i * componentPartial i ψ x := by
  let T := componentTestFlux A ψ
  have hTs (i) : tsupport (T i) ⊆ tsupport ψ := componentTestFlux_tsupport ..
  have hTc (i) : HasCompactSupport (T i) :=
    hc.of_isClosed_subset (isClosed_tsupport _) (hTs i)
  have hT (i) : ContDiff ℝ ∞ (T i) := componentTestFlux_smooth hΩ hA hψ hs i
  have hL (i) : Integrable (fun x => u x * componentPartial i (T i) x) (volume.restrict Ω) := by
    have h := hu.memLp.locallyIntegrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
    exact h.integrable_smul_right_of_hasCompactSupport
      (componentPartial_smooth (hT i) i).continuous ((hTc i).fderiv_apply ℝ _)
  have hR (i) : Integrable (fun x => hu.weakGrad x i * T i x) (volume.restrict Ω) :=
    ((hu.weakGrad_component_memLp i).locallyIntegrable
      (by norm_num : (1 : ℝ≥0∞) ≤ 2)).integrable_smul_right_of_hasCompactSupport
        (hT i).continuous (hTc i)
  have hI (i) := hu.isWeakGrad i (T i) (hT i) (hTc i) ((hTs i).trans hs)
  have hsum (x) : (∑ i, hu.weakGrad x i * T i x) =
      ∑ i, matMulE (A x) (hu.weakGrad x) i * componentPartial i ψ x := by
    simp only [T, componentTestFlux, matMulE_apply, Matrix.mulVec, dotProduct, Finset.mul_sum,
      Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    change hu.weakGrad x j * (A x i j * componentPartial i ψ x) =
      (A x i j * hu.weakGrad x j) * componentPartial i ψ x
    ring
  simp_rw [Finset.mul_sum, ← hsum, ← show T = componentTestFlux A ψ from rfl]
  rw [integral_finsetSum _ (fun i _ => hL i), integral_finsetSum _ (fun i _ => hR i),
    ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ => hI i

/-- The first-order term in the distributional test gives a weak derivative of
the solution and a separate derivative of its smooth coefficient. -/
theorem integral_componentTest_firstOrder {Ω : Set E} (hΩ : IsOpen Ω)
    {u B ψ : E → ℝ} (hu : MemW1pWitness 2 u Ω) (hB : ContDiffOn ℝ ∞ B Ω)
    (i : Fin d) (hψ : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ) (hs : tsupport ψ ⊆ Ω) :
    (∫ x in Ω, B x * u x * componentPartial i ψ x) =
      -∫ x in Ω, (B x * hu.weakGrad x i + componentPartial i B x * u x) * ψ x := by
  apply DeGiorgi.HasWeakPartialDeriv.mul_contDiffOn hΩ (hu.isWeakGrad i) hB
    (hu.memLp.locallyIntegrable (by norm_num)) ((hu.weakGrad_component_memLp i).locallyIntegrable
      (by norm_num)) ψ hψ hc hs

end BryantBlueprint
