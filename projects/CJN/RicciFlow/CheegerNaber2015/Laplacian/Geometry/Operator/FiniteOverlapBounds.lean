/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.Laplacian.Geometry.Operator.FiniteSumBounds

/-! Local support multiplicity controls derivatives of a finite smooth sum. -/
noncomputable section
open Bundle Manifold Set Filter
open scoped Manifold ContDiff Topology BigOperators
namespace DifferentialGeometry
open Geometry.Operator Geometry.Connection Geometry.Riemannian
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

open Classical in
/-- A finite sum has gradient and Laplacian bounds controlled by local support
multiplicity, regardless of the total number of summands. -/
theorem finite_smooth_sum_derivative_bounds_of_overlap {ι : Type*}
    (g : SmoothRiemannianMetric I M) (s : Finset ι) (f : ι → M → ℝ)
    (hf : ∀ i ∈ s, ContMDiff I 𝓘(ℝ) ∞ (f i))
    {G D N : ℝ} (hG : 0 ≤ G) (hD : 0 ≤ D) (hN : 0 ≤ N)
    (hg : ∀ i ∈ s, ∀ x, normGradSqFun g (f i) x ≤ G)
    (hl : ∀ i ∈ s, ∀ x, |laplacian (LeviCivita g) g (f i) x| ≤ D)
    (hoverlap : ∀ x, ((s.filter (fun i => x ∈ tsupport (f i))).card : ℝ) ≤ N) :
    ∀ x, normGradSqFun g (fun y => ∑ i ∈ s, f i y) x ≤ N ^ 2 * G ∧
      |laplacian (LeviCivita g) g (fun y => ∑ i ∈ s, f i y) x| ≤ N * D := by
  classical
  intro x
  let t := s.filter (fun i => x ∈ tsupport (f i))
  have ht : t ⊆ s := Finset.filter_subset _ _
  have hft : ∀ i ∈ t, ContMDiff I 𝓘(ℝ) ∞ (f i) := fun i hi => hf i (ht hi)
  have hnear : (fun y => ∑ i ∈ s, f i y) =ᶠ[𝓝 x] (fun y => ∑ i ∈ t, f i y) := by
    have hz : ∀ᶠ y in 𝓝 x, ∀ i ∈ s, i ∉ t → f i y = 0 := by
      apply (eventually_all_finset s).mpr
      intro i hi
      by_cases hit : i ∈ t
      · exact Eventually.of_forall fun _ hh => False.elim (hh hit)
      · have hn : x ∉ tsupport (f i) := fun hh => hit (Finset.mem_filter.mpr ⟨hi, hh⟩)
        exact (notMem_tsupport_iff_eventuallyEq.mp hn).mono fun _ hh _ => hh
    filter_upwards [hz] with y hy
    exact (Finset.sum_subset ht (fun i hi hit => hy i hi hit)).symm
  have hs : ContMDiff I 𝓘(ℝ) ∞ (fun y => ∑ i ∈ s, f i y) := contMDiff_finsetSum hf
  have hts : ContMDiff I 𝓘(ℝ) ∞ (fun y => ∑ i ∈ t, f i y) := contMDiff_finsetSum hft
  have hgrad : gradFun g (fun y => ∑ i ∈ s, f i y) x =
      gradFun g (fun y => ∑ i ∈ t, f i y) x := by
    rw [gradFun_def, gradFun_def, hnear.mfderiv_eq]
    rfl
  have hcard : (t.card : ℝ) ≤ N := hoverlap x
  have hsq : (t.card : ℝ) ^ 2 ≤ N ^ 2 := (sq_le_sq₀ (Nat.cast_nonneg _) hN).mpr hcard
  constructor
  · rw [normGradSqFun_def, hgrad, ← normGradSqFun_def]
    exact (normGradSq_finset_sum_le g t f hft x (fun i hi => hg i (ht hi) x)).trans
      (mul_le_mul_of_nonneg_right hsq hG)
  · rw [laplacian_congr_of_eventuallyEq (LeviCivita g) g hs.contMDiffAt hts.contMDiffAt hnear]
    exact (abs_laplacian_finset_sum_le g t f hft x (fun i hi => hl i (ht hi) x)).trans
      (mul_le_mul_of_nonneg_right hcard hD)
end DifferentialGeometry
