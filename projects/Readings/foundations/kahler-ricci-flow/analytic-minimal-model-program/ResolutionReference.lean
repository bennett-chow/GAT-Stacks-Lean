/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import RicciFlow.Analysis.Elliptic.NormalizedSmoothing
import RicciFlow.Analysis.Elliptic.ResolutionBarrier

/-! # A spatial reference for the two implicit equations -/

open Filter Real Set
open scoped Topology

namespace MeasureTheory

variable {X : Type*} [MeasurableSpace X]
  {P : ℕ → Set (X → ℝ)} {m : ℕ → (X → ℝ) → Measure X} {ν : ℕ → Measure X}

/-- The same comparison constants work for the whole sequence of
smoothings. The exponential equation has not yet been solved. -/
def HasBoundedReference (P : ℕ → Set (X → ℝ)) (m : ℕ → (X → ℝ) → Measure X)
    (ν : ℕ → Measure X) (W R : ℝ) : Prop :=
  ∀ j, ∃ (w : X → ℝ) (c : ℝ), w ∈ P j ∧
    m j w = (ν j).withDensity (fun _ => ENNReal.ofReal c) ∧
    0 < c ∧ |log c| ≤ R ∧ ∀ x, -W ≤ w x ∧ w x ≤ 0

variable [TopologicalSpace X]

/-- Log resolution data for the prescribed-volume problem. Energy
and exponential integrability are required only on the spatial
resolution. The class volumes have a positive limit. -/
def HasSpatialReference (P : ℕ → Set (X → ℝ)) (m : ℕ → (X → ℝ) → Measure X)
    (ν : ℕ → Measure X) : Prop :=
  ∃ (V : Measure X) (f : ℕ → X → ℝ) (g : X → ℝ) (D c : ℕ → ℝ)
    (d q S A a E : ℝ), IsFiniteMeasure V ∧ V ≠ 0 ∧
    HasKltSmoothing V f g ∧ Tendsto D atTop (𝓝 d) ∧ 0 < d ∧
    1 < q ∧ 1 ≤ S ∧ 0 ≤ A ∧ 0 < a ∧
    ∀ j, Continuous (f j) ∧ (∀ x, 0 < f j x) ∧
      ν j = V.withDensity (fun x => ENNReal.ofReal (f j x)) ∧
      0 < c j ∧ c j = D j / ∫ x, f j x ∂V ∧
      ∃ w Δ G : X → ℝ, w ∈ P j ∧ m j w = (ν j).withDensity (fun _ => ENNReal.ofReal (c j)) ∧
        HasScalarEnergy (m j w) (fun x => 1 - w x) Δ G q S ∧
        (∀ x, -A ≤ Δ x) ∧ (∫ x, exp (a * (1 - w x)) ∂V) ≤ E

/-- No power bound and no oscillation bound are required as input.
Both follow from the chart data and the spatial estimates. -/
theorem HasSpatialReference.bounded [CompactSpace X] [OpensMeasurableSpace X]
    [∀ j, (ν j).IsOpenPosMeasure] (data : HasSpatialReference P m ν)
    [∀ j, IsFiniteMeasure (ν j)] :
    ∃ W R, HasBoundedReference P m ν W R := by
  obtain ⟨V, f, g, D, c, d, q, S, A, a, E, fin, nz, snc, vol, hd, hq, hs, hA, ha, h⟩ := data
  obtain ⟨R, ε, L, he, bounds⟩ := snc.normalized nz (fun j => (h j).2.1)
    vol hd (c := c) (fun j => (h j).2.2.2.1) (fun j => (h j).2.2.2.2.1)
  refine ⟨exp (powerRemainder (S * (A + 1)) q 0) *
    √(2 / min (a / 2) (ε * (a / 2)) ^ 2 * (E + L)) - 1, R, ?_⟩
  intro j
  obtain ⟨cf, pos, ref, hc, _, w, Δ, G, hw, mass, energy, lap, alpha⟩ := h j
  have finite : IsFiniteMeasure (m j w) := by
    rw [mass, withDensity_const]
    exact ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top (ν j) _)⟩
  have full : (m j w).IsOpenPosMeasure := by
    rw [mass, withDensity_const]
    constructor
    intro U ho ne
    rw [Measure.smul_apply, smul_eq_mul]
    exact mul_ne_zero (ENNReal.ofReal_pos.mpr hc).ne' (ho.measure_pos (ν j) ne).ne'
  have density : m j w = V.withDensity (fun x => ENNReal.ofReal (c j * f j x)) := by
    rw [mass, ref, ← withDensity_mul _ cf.measurable.ennreal_ofReal measurable_const]
    congr 1
    funext x
    rw [Pi.mul_apply, mul_comm (c j), ENNReal.ofReal_mul (pos x).le]
  have bound := energy.prescribed_bound hs hq hA lap (continuous_const.mul cf)
    (fun x => mul_pos hc (pos x)) ha he density alpha (bounds j).2
  exact ⟨w, c j, hw, mass, hc, (bounds j).1, fun x =>
    ⟨(abs_le.mp (bound x)).1, by linarith [energy.lower x]⟩⟩

end MeasureTheory
