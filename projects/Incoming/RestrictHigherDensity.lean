/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Codex-assisted restriction of the incoming volumes to the common open.
-/
import RicciFlow.Analysis.Elliptic.ResolutionRatio
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.Topology.Sets.Opens

/-! # Restricting the incoming volumes over a set of target labels

The reference measure on the target stays fixed. Restricting to the
inverse image of a measurable set of labels multiplies the density by
its indicator and preserves the exponent.
-/

noncomputable section
open Set MeasureTheory

namespace MMPCheck

variable {Y : Type*} [MeasurableSpace Y] {S : Set Y} {σ θ : Measure Y}

/-- Keep the specified density and exponent on the retained labels. -/
theorem restrict_density_moment (hS : MeasurableSet S) {r : Y → ℝ} {p : ℝ}
    (hp : 1 < p) (hi : Integrable (fun y => r y ^ p) θ)
    (he : σ = θ.withDensity (fun y => ENNReal.ofReal (r y))) :
    Integrable (fun y => (S.indicator r y) ^ p) θ ∧
      σ.restrict S = θ.withDensity (fun y => ENNReal.ofReal (S.indicator r y)) := by
  have hpow : S.indicator (fun y => r y ^ p) = fun y => (S.indicator r y) ^ p :=
    Set.indicator_comp_of_zero (s := S) (f := r) (g := fun x : ℝ => x ^ p)
      (Real.zero_rpow (zero_lt_one.trans hp).ne')
  have hreal : S.indicator (fun y => ENNReal.ofReal (r y)) =
      fun y => ENNReal.ofReal (S.indicator r y) :=
    Set.indicator_comp_of_zero (s := S) (f := r) (g := ENNReal.ofReal) ENNReal.ofReal_zero
  rw [← hpow, he, ← hreal, withDensity_indicator hS, restrict_withDensity hS]
  exact ⟨hi.indicator hS, rfl⟩

/-- No full-measure hypothesis on the retained set is needed. -/
theorem restrict_higher_density (hS : MeasurableSet S) (h : HasHigherDensity σ θ) :
    HasHigherDensity (σ.restrict S) θ := by
  obtain ⟨r, p, hr, pos, hp, hi, he⟩ := h
  obtain ⟨hint, hvol⟩ := restrict_density_moment hS hp hi he
  exact ⟨S.indicator r, p, hr.indicator hS, Set.indicator_nonneg (fun y _ => pos y),
    hp, hint, hvol⟩

variable {W : Type*} [TopologicalSpace W] [MeasurableSpace W] [BorelSpace W]
    {l : W → Y} {μ : Measure W}
private local instance (D : TopologicalSpace.Opens W) : MeasurableSpace D := borel D
private local instance (D : TopologicalSpace.Opens W) : BorelSpace D := ⟨rfl⟩

/-- The label map need not be injective. The open must retain the whole
inverse image of the chosen labels. -/
theorem restricted_pushforward (D : TopologicalSpace.Opens W) (hl : Measurable l)
    (hS : MeasurableSet S) (hD : ∀ x, x ∈ D ↔ l x ∈ S) (μ : Measure W) :
    (μ.comap (Subtype.val : D → W)).map (fun x : D => l x) = (μ.map l).restrict S := by
  have he : Topology.IsOpenEmbedding (Subtype.val : D → W) :=
    D.isOpen.isOpenEmbedding_subtypeVal
  have hj : MeasurableEmbedding (Subtype.val : D → W) := he.measurableEmbedding
  have hr : range (Subtype.val : D → W) = l ⁻¹' S := by
    rw [Subtype.range_val]
    exact Set.ext hD
  rw [Measure.restrict_map hl hS, ← hr, ← hj.map_comap]
  exact (Measure.map_map hl hj.measurable).symm

/-- Apply the higher density estimate on the original open to the
measure on the smaller open, with the same target reference volume. -/
theorem higher_density_on_open (D : TopologicalSpace.Opens W) (hl : Measurable l)
    (hS : MeasurableSet S) (hD : ∀ x, x ∈ D ↔ l x ∈ S) (h : HasHigherDensity (μ.map l) θ) :
    HasHigherDensity ((μ.comap (Subtype.val : D → W)).map (fun x : D => l x)) θ := by
  rw [restricted_pushforward D hl hS hD]
  exact restrict_higher_density hS h

end MMPCheck
end
