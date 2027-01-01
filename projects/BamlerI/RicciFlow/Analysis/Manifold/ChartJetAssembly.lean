/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Manifold.ChartJetRegularity

/-!
# Finite assembly of actual operator jet bounds

This is the finite assembly step, explicitly conditional on genuine local
regularity and estimates for the same actual output function. It constructs one
constant before every input and preserves the exact finite derivative order.
-/

set_option autoImplicit false
noncomputable section
open Set
open scoped ContDiff Topology Manifold
namespace ChartedSpace
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M]

/-- Finitely many actual chart estimates give global regularity and a uniform
bound in the actual finite observation norm. The nonnegative weight may be one
or a positive-time power; neither it nor the output function is replaced. -/
theorem exists_finiteChartJet_operator_bound
    {ι κ P : Type*} [Fintype ι] [Fintype κ]
    (A : ι → CompactPreferredChartCore I M) (B : κ → CompactPreferredChartCore I M)
    (hcover : ∀ y : M, ∃ i, y ∈ (extChartAt I (A i).center).symm '' (A i).carrier)
    (U : ι → Set E) (hU : ∀ i, IsOpen (U i)) (hAU : ∀ i, (A i).carrier ⊆ U i)
    (m : ℕ) [IsManifold I m M] (C : Set P) (w : P → ℝ) (hw : ∀ p ∈ C, 0 ≤ w p)
    (T : P → (M → ℝ) → M → ℝ)
    (hlocal : ∀ i, ∃ D : ℝ, 0 ≤ D ∧ ∀ φ : M → ℝ,
      ∀ hφ : ContMDiff I 𝓘(ℝ, ℝ) m φ, ∀ p ∈ C,
        ContDiffOn ℝ m (T p φ ∘ (extChartAt I (A i).center).symm) (U i) ∧
        ∀ x ∈ (A i).carrier, ∀ q : ℕ, q ≤ m →
          ‖iteratedFDeriv ℝ q (T p φ ∘ (extChartAt I (A i).center).symm) x‖ ≤
            D * ‖finiteChartJetObservation B m φ hφ‖ * w p) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ φ : M → ℝ, ∀ hφ : ContMDiff I 𝓘(ℝ, ℝ) m φ,
      ∀ p ∈ C, ∃ hT : ContMDiff I 𝓘(ℝ, ℝ) m (T p φ),
        ‖finiteChartJetObservation A m (T p φ) hT‖ ≤
          D * ‖finiteChartJetObservation B m φ hφ‖ * w p := by
  classical
  choose d hd hb using hlocal
  let D := 1 + ∑ i, d i
  have hs : 0 ≤ ∑ i, d i := Finset.sum_nonneg (fun i _ => hd i)
  have hD : 1 ≤ D := by dsimp only [D]; linarith
  have hi (i : ι) : d i ≤ D := by
    have ht := Finset.single_le_sum (fun j (_ : j ∈ (Finset.univ : Finset ι)) => hd j)
      (Finset.mem_univ i)
    dsimp only [D]
    linarith
  refine ⟨D, hD, ?_⟩
  intro φ hφ p hp
  have hT := contMDiff_of_chart_core_neighborhoods A hcover U hU hAU m (T p φ)
    (fun i => (hb i φ hφ p hp).1)
  refine ⟨hT, ?_⟩
  apply (norm_finiteChartJetObservation_le_iff A m (T p φ) hT
    (mul_nonneg (mul_nonneg (zero_le_one.trans hD) (norm_nonneg _)) (hw p hp))).mpr
  intro i x hx q hq
  exact ((hb i φ hφ p hp).2 x hx q hq).trans
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (hi i) (norm_nonneg _)) (hw p hp))

end ChartedSpace
