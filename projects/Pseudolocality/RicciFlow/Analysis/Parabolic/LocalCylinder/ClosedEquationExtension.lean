/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Parabolic.LocalCylinder.ClosedParameterJets

/-! # The actual cylinder equation extends to the original time faces -/
noncomputable section
open Set
open scoped ContDiff
namespace RicciFlow.Analysis.Parabolic.LocalCylinder
variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ι]

/-- The actual parabolic operator of a smooth closed-cylinder function is
smooth within the same cylinder, including its original time faces. -/
theorem cylinderOperator_contDiffOn
    {a b : ℝ} (hab : a < b) {U : Set E} (hU : IsOpen U)
    (e : ι → E) (A : ℝ → E → Matrix ι ι ℝ) (drift : ℝ → E → E)
    (u : ℝ → E → ℝ)
    (hu : ContDiffOn ℝ ∞ (Function.uncurry u) (Icc a b ×ˢ U))
    (hA : ∀ i j, ContDiffOn ℝ ∞ (fun p : ℝ × E => A p.1 p.2 i j) (Icc a b ×ˢ U))
    (hB : ContDiffOn ℝ ∞ (Function.uncurry drift) (Icc a b ×ˢ U)) :
    ContDiffOn ℝ ∞ (fun p : ℝ × E => cylinderOperator a b e A drift u p.1 p.2)
      (Icc a b ×ˢ U) := by
  have hh := cylinderOperator_contDiffOn_closed_parameter hab hU
    (uniqueDiffOn_univ (𝕜 := ℝ) (E := ℝ)) e A drift (fun t (z : E × ℝ) => u t z.1)
    (hu.comp (contDiffOn_fst.prodMk contDiffOn_snd.fst) (fun _ hp => ⟨hp.1, hp.2.1⟩)) hA hB
  exact hh.comp (contDiffOn_fst.prodMk (contDiffOn_snd.prodMk (contDiffOn_const (c := (0 : ℝ)))))
    (fun _ hp => ⟨hp.1, hp.2, mem_univ _⟩)

/-- A genuine interior equation extends to both original time faces by
continuity of the actual within-time operator. No future extension is assumed. -/
theorem cylinderOperator_eq_zero_closed_of_interior
    {a b : ℝ} (hab : a < b) {U : Set E} (hU : IsOpen U)
    (e : ι → E) (A : ℝ → E → Matrix ι ι ℝ) (drift : ℝ → E → E)
    (u : ℝ → E → ℝ)
    (hu : ContDiffOn ℝ ∞ (Function.uncurry u) (Icc a b ×ˢ U))
    (hA : ∀ i j, ContDiffOn ℝ ∞ (fun p : ℝ × E => A p.1 p.2 i j) (Icc a b ×ˢ U))
    (hB : ContDiffOn ℝ ∞ (Function.uncurry drift) (Icc a b ×ˢ U))
    (heq : ∀ t ∈ Ioo a b, ∀ x ∈ U, cylinderOperator a b e A drift u t x = 0) :
    ∀ t ∈ Icc a b, ∀ x ∈ U, cylinderOperator a b e A drift u t x = 0 := by
  have hc := (cylinderOperator_contDiffOn hab hU e A drift u hu hA hB).continuousOn
  intro t ht x hx
  have hh : ContinuousOn (fun r => cylinderOperator a b e A drift u r x) (Icc a b) :=
    hc.comp (continuous_id.prodMk continuous_const).continuousOn
      (fun _ hr => ⟨hr, hx⟩)
  apply ((hh t ht).mono Ioo_subset_Icc_self).eq_const_of_mem_closure
    (by simpa only [closure_Ioo hab.ne] using ht)
  exact fun r hr => heq r hr x hx

end RicciFlow.Analysis.Parabolic.LocalCylinder
