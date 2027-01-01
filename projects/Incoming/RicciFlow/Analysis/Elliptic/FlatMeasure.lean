/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import RicciFlow.Analysis.Elliptic.BarrierComparison
import RicciFlow.Analysis.Elliptic.FlatChord

/-! # Normalization of the flat factor

The geometric product identity uses the top measure divided by
(n + 1) M, so the flat reference volume is independent of M.
-/

open Set Function AddCircle
open scoped ContDiff

namespace MeasureTheory

variable {p : ℝ}

/-- Smooth potentials on the square torus for which the new flat
form with coefficient M is strictly positive. -/
def flatPositive (p M : ℝ) : Set (AddCircle p × AddCircle p → ℝ) :=
  {b | ContDiff ℝ ∞ (b ∘ squareQuotient p) ∧ ∀ z, 0 < M + flatLevi b z}

/-- Flat volume after adding the potential and dividing by the initial
scale. This formula is used for positive M and admissible b. -/
noncomputable def normalizedFlatVolume (ν : Measure (AddCircle p × AddCircle p)) (M : ℝ)
    (b : AddCircle p × AddCircle p → ℝ) : Measure (AddCircle p × AddCircle p) :=
  ν.withDensity fun z => ENNReal.ofReal (1 + flatLevi b z / M)

variable [Fact (0 < p)] {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
  [OpensMeasurableSpace X] {P : Set (X → ℝ)} {m : (X → ℝ) → Measure X}
  {Q : Set (X × AddCircle p × AddCircle p → ℝ)}
  {n : (X × AddCircle p × AddCircle p → ℝ) → Measure (X × AddCircle p × AddCircle p)}
  {μ : Measure X} {ν : Measure (AddCircle p × AddCircle p)} [SFinite ν]
  [μ.IsOpenPosMeasure] [ν.IsOpenPosMeasure] {h M : ℝ}
  {V W w : X → AddCircle p × AddCircle p → ℝ}

/-- Comparison for the actual squared sine penalty. The normalized
product law and node equations refer to the same measures. -/
theorem IsProductMassOn.chordComparison
    (split : IsProductMassOn P (flatPositive p M) Q m (normalizedFlatVolume ν M) n)
    (locality : IsLocalFixedMass Q n) (hh : 0 < h) (hm : 0 < M)
    (input : Measurable (uncurry V))
    (spatial : ∀ z, SolvesExponentialStep P m μ h (fun x => V x z) (fun x => w x z))
    (hw : ∀ z, Measurable (fun x => w x z))
    (product : SolvesExponentialStep Q n (μ.prod ν) h (uncurry V) (uncurry W)) :
    Real.HasSeparatedComparison h M chordSq chordSqLevi V W w := by
  have cr (z : AddCircle p × AddCircle p) : Continuous (chordSq z) := by
    unfold chordSq
    fun_prop
  have ck (z : AddCircle p × AddCircle p) : Continuous (chordSqLevi z) := by
    unfold chordSqLevi
    fun_prop
  apply split.separatedComparison locality hh input spatial hw product
    (fun z => (cr z).measurable) (fun z => (ck z).measurable)
  intro z d t pos
  obtain ⟨smooth, formula⟩ := flatLevi_chordSq z d t
  refine ⟨⟨smooth, ?_⟩, ?_⟩
  · intro y
    rw [formula]
    have e : M + t * chordSqLevi z y = (1 + t * chordSqLevi z y / M) * M := by
      rw [add_mul, one_mul, div_mul_cancel₀ _ hm.ne']
    rw [e]
    exact mul_pos (pos y) hm
  · unfold normalizedFlatVolume
    simp only [formula]

end MeasureTheory
