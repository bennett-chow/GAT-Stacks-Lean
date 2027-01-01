/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Analysis.Calculus.MapConvergence.Composition
import DifferentialGeometry.Analysis.Calculus.MapConvergence.Derivative

/-! # Compositions of smooth limits with eventual coordinate control -/
noncomputable section
open Set Filter
open scoped ContDiff Topology
namespace DifferentialGeometry.CheegerGromovCompactness
variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- It suffices that the varying inner maps be smooth and have their images in
the outer coordinate domain eventually. -/
theorem MapCInfConvergenceOnCompacts.comp_fixed_eventually [ProperSpace F]
    {U : Set E} {V : Set F} (hU : IsOpen U) (hV : IsOpen V) {a : ℕ → E → F}
    {a₀ : E → F} (ha : MapCInfConvergenceOnCompacts U a a₀)
    (ha₀ : ContDiffOn ℝ ∞ a₀ U) (hm₀ : MapsTo a₀ U V)
    (he : ∀ᶠ n in atTop, ContDiffOn ℝ ∞ (a n) U ∧ MapsTo (a n) U V)
    (b : F → G) (hb : ContDiffOn ℝ ∞ b V) :
    MapCInfConvergenceOnCompacts U (fun n => b ∘ a n) (b ∘ a₀) := by
  classical
  obtain ⟨N, hN⟩ := eventually_atTop.mp he
  let A (n : ℕ) := if N ≤ n then a n else a₀
  have hEq : ∀ᶠ n in atTop, A n = a n :=
    (eventually_ge_atTop N).mono fun n hn => ite_eq_left hn
  have hA := ha.congr_eventually hU (hEq.mono fun n hn => fun x _ => congrFun hn x) (eqOn_refl _ _)
  have hAll (n : ℕ) : ContDiffOn ℝ ∞ (A n) U ∧ MapsTo (A n) U V := by
    by_cases hn : N ≤ n
    · simpa only [A, ite_eq_left hn] using hN n hn
    · simpa only [A, ite_eq_right hn] using And.intro ha₀ hm₀
  have hcomp := MapCInfConvergenceOnCompacts.comp hU hV hA (mapCInfConvergence_const b)
    (fun n => (hAll n).1) ha₀ (fun _ => hb) hb hm₀ (fun n => (hAll n).2)
  exact hcomp.congr_eventually hU (hEq.mono fun n hn x _ => congrArg b (congrFun hn.symm x))
    (eqOn_refl _ _)

/-- Pulling a converging family back by a fixed smooth map only requires
smoothness of the varying outer maps on the coordinate domain eventually. -/
theorem MapCInfConvergenceOnCompacts.precomp_fixed_eventually [ProperSpace F]
    {U : Set E} {V : Set F} (hU : IsOpen U) (hV : IsOpen V) {b : ℕ → F → G}
    {b₀ : F → G} (hb : MapCInfConvergenceOnCompacts V b b₀)
    (hb₀ : ContDiffOn ℝ ∞ b₀ V) (he : ∀ᶠ n in atTop, ContDiffOn ℝ ∞ (b n) V)
    {a : E → F} (ha : ContDiffOn ℝ ∞ a U) (hm : MapsTo a U V) :
    MapCInfConvergenceOnCompacts U (fun n => b n ∘ a) (b₀ ∘ a) := by
  classical
  obtain ⟨N, hN⟩ := eventually_atTop.mp he
  let B (n : ℕ) := if N ≤ n then b n else b₀
  have hEq : ∀ᶠ n in atTop, B n = b n :=
    (eventually_ge_atTop N).mono fun _ hn => ite_eq_left hn
  have hB := hb.congr_eventually hV (hEq.mono fun _ hn x _ => congrFun hn x) (eqOn_refl _ _)
  have hAll (n : ℕ) : ContDiffOn ℝ ∞ (B n) V := by
    by_cases hn : N ≤ n
    · simpa only [B, ite_eq_left hn] using hN n hn
    · simpa only [B, ite_eq_right hn] using hb₀
  have hc := MapCInfConvergenceOnCompacts.comp hU hV (mapCInfConvergence_const a)
    hB (fun _ => ha) ha hAll hb₀ hm (fun _ => hm)
  exact hc.congr_eventually hU (hEq.mono fun _ hn x _ => congrFun hn.symm (a x)) (eqOn_refl _ _)

end DifferentialGeometry.CheegerGromovCompactness
