/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import RicciFlow.Analysis.Elliptic.JetResolution

/-! # Keeping the approximate equations on the selected sequence

All three scalar or matrix inputs are indexed with the same map.
This yields a smooth, strictly positive regular metric before an
extension across the missing set is sought.
-/

open Filter Real Set
open scoped Topology ComplexOrder ContDiff

namespace MeasureTheory.RegularMassChart

variable {X Y I : Type*} {d : ℕ} {C : RegularMassChart X Y d}
  {V : ℕ → Y → ℝ} {u v : Y → ℝ} {h : ℝ} {F : X → ℝ}

/-- The local determinant equation in varying backgrounds.
No convergence of the derivatives of the potentials appears here. -/
def HasApproximateLaw (C : RegularMassChart X Y d) (V : ℕ → Y → ℝ)
    (h : ℝ) (v : Y → ℝ) (F : X → ℝ) : Prop :=
  ∀ x, ∃ (A : ℕ → Matrix (Fin d) (Fin d) ℂ) (a b : ℕ → ℝ),
    Tendsto A atTop (𝓝 (C.background x)) ∧
    Tendsto a atTop (𝓝 (v (C.inclusion x))) ∧ Tendsto b atTop (𝓝 (F x)) ∧
    ∀ᶠ j in atTop, (C.jetMatrix x (V j) (A j)).PosSemidef ∧
      (C.jetMatrix x (V j) (A j)).topCoefficient =
        exp (b j + (V j (C.inclusion x) - a j) / (2 * h))

/-- The equation is preserved on the common subsequence. -/
theorem HasApproximateLaw.subsequence (eq : C.HasApproximateLaw V h v F)
    {m : ℕ → ℕ} (sm : StrictMono m) : C.HasApproximateLaw (fun j => V (m j)) h v F := by
  intro x
  obtain ⟨A, a, b, bg, old, density, law⟩ := eq x
  have t := sm.tendsto_atTop
  exact ⟨A ∘ m, a ∘ m, b ∘ m, bg.comp t, old.comp t, density.comp t, t.eventually law⟩

variable [TopologicalSpace Y] {K : X → Set (Fin d → ℂ)}

/-- The positive determinant of the limit rules out zero eigenvalues.
Neither global continuity nor the global mass equation is used. -/
theorem HasApproximateLaw.regular (eq : C.HasApproximateLaw V h v F)
    (p : ∀ x, C.IsJetPatch x V u (K x)) (x : X) :
    (C.spatialMatrix (u ∘ C.inclusion) x).PosDef ∧
    (C.spatialMatrix (u ∘ C.inclusion) x).topCoefficient =
      exp (F x + (u (C.inclusion x) - v (C.inclusion x)) / (2 * h)) := by
  obtain ⟨A, a, b, bg, old, density, law⟩ := eq x
  exact Matrix.posDef_of_volume_limit ((p x).metric bg) (law.mono fun _ hj => hj.1)
    (density.add (((p x).center.sub old).div_const (2 * h))) (law.mono fun _ hj => hj.2)

/-- The same margin works on the chosen subsequence. The index for
an individual test is still allowed to depend on the test. -/
theorem HasPatchMargins.subsequence [MeasurableSpace Y] {D : I → LeviMean Y}
    (p : C.HasPatchMargins D K V) {m : ℕ → ℕ} (sm : StrictMono m) :
    C.HasPatchMargins D K (fun j => V (m j)) := by
  intro x
  obtain ⟨c, hc, tests⟩ := p x
  exact ⟨c, hc, fun i hi ε he => sm.tendsto_atTop.eventually (tests i hi ε he)⟩

end MeasureTheory.RegularMassChart
