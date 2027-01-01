/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.Laplacian.Geometry.Operator.FiniteOverlapBounds
import RicciFlow.CheegerNaber2015.Laplacian.Geometry.Operator.SmoothCompositionBounds
import RicciFlow.CheegerNaber2015.Laplacian.Analysis.SpecialFunctions.Plateau

/-! A genuine smooth cutoff from finitely many local cutoff pieces. -/
noncomputable section
open Bundle Manifold Set Filter
open scoped Manifold ContDiff Topology BigOperators
namespace DifferentialGeometry
open Geometry.Operator Geometry.Connection Geometry.Riemannian Analysis
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

open Classical in
/-- Finite local smooth pieces with bounded overlap glue to one actual compact
cutoff. The bounds depend on local multiplicity, not the number of pieces. -/
theorem exists_smooth_cutoff_of_finite_pieces {ι : Type*}
    (g : SmoothRiemannianMetric I M) (s : Finset ι) (f : ι → M → ℝ)
    (hf : ∀ i ∈ s, ContMDiff I 𝓘(ℝ) ∞ (f i))
    {A K : Set M} (hK : IsCompact K) (hs : ∀ i ∈ s, tsupport (f i) ⊆ K)
    (h0 : ∀ i ∈ s, ∀ x, 0 ≤ f i x)
    (hcover : ∀ x ∈ A, ∃ i ∈ s, 1 ≤ f i x)
    {G D N : ℝ} (hG : 0 ≤ G) (hD : 0 ≤ D) (hN : 0 ≤ N)
    (hg : ∀ i ∈ s, ∀ x, normGradSqFun g (f i) x ≤ G)
    (hl : ∀ i ∈ s, ∀ x, |laplacian (LeviCivita g) g (f i) x| ≤ D)
    (hoverlap : ∀ x, ((s.filter (fun i => x ∈ tsupport (f i))).card : ℝ) ≤ N) :
    let B := CutoffProfile.derivBound
    ∃ χ : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ χ ∧ HasCompactSupport χ ∧
      tsupport χ ⊆ K ∧ (∀ x, χ x ∈ Icc (0 : ℝ) 1) ∧
      EqOn χ (fun _ => 1) A ∧
      (∀ x, normGradSqFun g χ x ≤ B ^ 2 * (N ^ 2 * G)) ∧
      (∀ x, |laplacian (LeviCivita g) g χ x| ≤ B * (N * D) + B * (N ^ 2 * G)) := by
  classical
  dsimp only
  let S := fun x => ∑ i ∈ s, f i x
  have hS : ContMDiff I 𝓘(ℝ) ∞ S := contMDiff_finsetSum hf
  have hSb := finite_smooth_sum_derivative_bounds_of_overlap g s f hf
    hG hD hN hg hl hoverlap
  obtain ⟨ψ, hψ, hψr, hψ0, hψ1, hψd, hψdd⟩ :=
    exists_smooth_plateau_with_derivative_bounds (by norm_num : (0 : ℝ) < 1)
  norm_num only [sub_zero, one_pow, div_one] at hψd hψdd
  let χ := fun x => ψ (S x)
  have hχ : ContMDiff I 𝓘(ℝ) ∞ χ := hψ.contMDiff.comp hS
  have hχs : tsupport χ ⊆ K := by
    apply closure_minimal _ hK.isClosed
    intro x hx
    by_contra hnx
    have hz (i : ι) (hi : i ∈ s) : f i x = 0 :=
      image_eq_zero_of_notMem_tsupport (fun hh => hnx (hs i hi hh))
    have hS0 : S x = 0 := Finset.sum_eq_zero hz
    exact hx (by dsimp only [χ]; rw [hS0]; exact hψ0 0 le_rfl)
  have hχone : EqOn χ (fun _ => 1) A := by
    intro x hx
    obtain ⟨i, hi, hix⟩ := hcover x hx
    apply hψ1
    exact hix.trans (Finset.single_le_sum (fun j hj => h0 j hj x) hi)
  have hcomp (x : M) := gradient_laplacian_comp_bounds g hS x hψ
    (hψd (S x)) (hψdd (S x)) (hSb x).1 (hSb x).2
  exact ⟨χ, hχ, hK.of_isClosed_subset (isClosed_tsupport χ) hχs, hχs,
    fun x => hψr (S x), hχone, fun x => (hcomp x).1, fun x => (hcomp x).2⟩
end DifferentialGeometry
