/-
Copyright (c) 2026 GenericTypeI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DGExt.Geometry.Flow.RicciFlow.Extension.Maximal.SingularityType
public import DGExt.Geometry.Flow.RicciFlow.Soliton.Bryant.Defs
public import DifferentialGeometry.Geometry.Neck.FiniteHornGeometry
public import DifferentialGeometry.Topology.Exhaustion
public import DifferentialGeometry.Topology.Manifold.PartialDiffeomorph

/-!
# Pointed smooth Bryant soliton blow-ups at a finite first singular time

This file defines `DifferentialGeometry.RicciFlow.HasBryantBlowUp` for a smooth Riemannian metric
`g0` on a closed smooth three-manifold `M`, formalizing `paper/generic-type-i.tex`, Section 1,
lines 97–108, and proves basic sanity lemmas (`HasBryantBlowUp.maximalTime_lt_top`,
`hasBryantBlowUp_scaleMetric_iff`, and `not_hasBryantBlowUp_of_isEmpty`).
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.RicciFlow

open Filter Set
open scoped _root_.Manifold ContDiff ENNReal _root_.Topology
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.Metric.Comparison
open DifferentialGeometry.RicciFlow.Soliton
open DifferentialGeometry.Topology.Manifold

universe u

/-- Pointed smooth Cheeger–Gromov blow-up to the three-dimensional Bryant steady gradient Ricci
soliton at a finite first singular time (`paper/generic-type-i.tex`, Section 1, lines 97–108).

Explicitly, `HasBryantBlowUp g0` asserts that:
1. `maximalTime g0 < ⊤` (finite first singular time `T = T(g0) < ∞`), and
2. there exist a Bryant steady soliton `(h, f)` (`IsBryantSoliton h f` on `BryantSpace = ℝ³`, with
   canonical steady Ricci flow `steadyFlow h f hB.1`), a basepoint `p : BryantSpace`, regular times
   `t : ℕ → ℝ` in `[0, T)` with `t i → T`, points `x : ℕ → M`, positive scales `Q : ℕ → ℝ` with
   `Q i → ∞`, and partial diffeomorphisms `φ i` from `BryantSpace` to `M` whose sources exhaust
   `BryantSpace` (`ExhaustsByOpen`) with `p ∈ (φ i).source` and `φ i p = x i`, such that for every
   compact `K ⊆ BryantSpace`, `A > 0`, derivative order `k : ℕ`, and tolerance `η > 0`, eventually
   `Icc (t i - A / Q i) (t i) ⊆ Ico 0 T`, `K ⊆ (φ i).source`, and there is a `MetricComparisonOn`
   witness of order `k` and tolerance `η` between `steadyFlow h f hB.1` and
   `s ↦ scaleMetric (Q i) _ (maximalFlowMetric g0 (t i + s / Q i))` along `φ i` on `K × [-A, 0]`.

### Why quantifying over `IsBryantSoliton h f` matches lines 107–108
Manuscript lines 107–108 specify `g_B` as "a fixed positive rescaling of the steady soliton
constructed by Robert Bryant". Once `BryantSolitonUniqueStatement` is proved, any two Bryant
solitons `(h, f)` and `(h', f')` are isometric up to a positive constant rescaling `c > 0`
(`Φ^* h' = c * h`), and adding a constant to `f` does not change `steadyFlow`. Because the scales
`Q i > 0` are unconstrained, replacing `(h, f)` by `(h', f')` is absorbed by rescaling `Q i` by `c`
and precomposing `φ i` with `Φ` (and adjusting `p`). Thus existential quantification over
`IsBryantSoliton h f` is equivalent to fixing one Bryant soliton (or any positive rescaling of it).
-/
def HasBryantBlowUp
    {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ M] [CompactSpace M] [T2Space M]
    (g0 : SmoothRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M) : Prop :=
  letI : IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 1 M :=
    IsManifold.of_le (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) (M := M) (n := (∞ : ℕ∞ω))
      (by decide : (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω))
  maximalTime g0 < ⊤ ∧
    ∃ (h : SmoothRiemannianMetric 𝓘(ℝ, BryantSpace) BryantSpace)
      (f : C^∞⟮𝓘(ℝ, BryantSpace), BryantSpace; ℝ⟯)
      (hB : IsBryantSoliton h f)
      (p : BryantSpace)
      (t : ℕ → ℝ) (x : ℕ → M) (Q : ℕ → ℝ) (hQ : ∀ i, 0 < Q i)
      (φ : ℕ → PartialDiffeomorph 𝓘(ℝ, BryantSpace) 𝓘(ℝ, BryantSpace) BryantSpace M ∞),
      (∀ i, 0 ≤ t i ∧ ENNReal.ofReal (t i) < maximalTime g0) ∧
      Tendsto t atTop (𝓝 (maximalTime g0).toReal) ∧
      Tendsto Q atTop atTop ∧
      ExhaustsByOpen (fun i => (φ i).source) ∧
      (∀ i, p ∈ (φ i).source ∧ φ i p = x i) ∧
      ∀ (K : Set BryantSpace), IsCompact K → ∀ A : ℝ, 0 < A →
        ∀ k : ℕ, ∀ η : ℝ, 0 < η → ∀ᶠ i in atTop,
          Icc (t i - A / Q i) (t i) ⊆ Ico 0 (maximalTime g0).toReal ∧
          K ⊆ (φ i).source ∧
          Nonempty (MetricComparisonOn
            (fun s => steadyFlow h f hB.1 s)
            (fun s => scaleMetric (Q i) (hQ i) (maximalFlowMetric g0 (t i + s / Q i)))
            (φ i) K (Icc (-A) 0) k η)

section Sanity

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ M] [CompactSpace M] [T2Space M]

/-- A Bryant blow-up requires a finite maximal existence time. -/
theorem HasBryantBlowUp.maximalTime_lt_top
    {g0 : SmoothRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M}
    (h : HasBryantBlowUp g0) :
    letI : IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 1 M :=
      IsManifold.of_le (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) (M := M) (n := (∞ : ℕ∞ω))
        (by decide : (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω))
    maximalTime g0 < ⊤ :=
  h.1

private lemma scaleMetric_maximalFlowMetric_eq
    (g0 : SmoothRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M)
    {c q : ℝ} (hc : 0 < c) (hq : 0 < q) (τ : ℝ) :
    letI : IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 1 M :=
      IsManifold.of_le (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) (M := M) (n := (∞ : ℕ∞ω))
        (by decide : (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω))
    scaleMetric (c⁻¹ * q) (mul_pos (inv_pos.mpr hc) hq)
        (maximalFlowMetric (scaleMetric c hc g0) (c * τ)) =
      scaleMetric q hq (maximalFlowMetric g0 τ) := by
  let : IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 1 M :=
    IsManifold.of_le (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) (M := M) (n := (∞ : ℕ∞ω))
      (by decide : (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω))
  by_cases hmem : 0 ≤ τ ∧ ENNReal.ofReal τ < maximalTime g0
  · rw [maximalFlowMetric_scaleMetric g0 c hc hmem.1 hmem.2]
    apply SmoothRiemannianMetric.ext_inner
    intro y v w
    simp only [scaleMetric_inner]
    field_simp [hc.ne']
  · have hmem' : ¬ (0 ≤ c * τ ∧ ENNReal.ofReal (c * τ) < maximalTime (scaleMetric c hc g0)) := by
      rintro ⟨hcτ, hlt⟩
      apply hmem
      refine ⟨nonneg_of_mul_nonneg_right hcτ hc, ?_⟩
      rw [maximalTime_scaleMetric g0 c hc, ENNReal.ofReal_mul hc.le] at hlt
      exact lt_of_mul_lt_mul_left hlt (by simp)
    unfold maximalFlowMetric
    rw [dite_eq_right (fun h => absurd h hmem),
      dite_eq_right (fun h => absurd h hmem')]
    apply SmoothRiemannianMetric.ext_inner
    intro y v w
    simp only [scaleMetric_inner]
    field_simp [hc.ne']

private lemma hasBryantBlowUp_of_scaleMetric
    {g0 : SmoothRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M}
    {c : ℝ} (hc : 0 < c) (hbu : HasBryantBlowUp g0) :
    HasBryantBlowUp (scaleMetric c hc g0) := by
  let : IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 1 M :=
    IsManifold.of_le (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) (M := M) (n := (∞ : ℕ∞ω))
      (by decide : (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω))
  rcases hbu with ⟨hfin, h, f, hB, p, t, x, Q, hQ, φ, ht, htLim, hQLim, hExh, hp, hConv⟩
  refine ⟨?_, h, f, hB, p, fun i => c * t i, x, fun i => c⁻¹ * Q i,
    fun i => mul_pos (inv_pos.mpr hc) (hQ i), φ, ?_, ?_, ?_, hExh, hp, ?_⟩
  · rw [maximalTime_scaleMetric g0 c hc]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfin
  · intro i
    refine ⟨mul_nonneg hc.le (ht i).1, ?_⟩
    have hTpos : 0 < (maximalTime g0).toReal :=
      ENNReal.toReal_pos (maximalTime_pos g0).ne' hfin.ne
    have hti : t i < (maximalTime g0).toReal := by
      have hlt := (ht i).2
      rw [← ENNReal.ofReal_toReal hfin.ne] at hlt
      exact (ENNReal.ofReal_lt_ofReal_iff hTpos).mp hlt
    have hfin' : maximalTime (scaleMetric c hc g0) < ⊤ := by
      rw [maximalTime_scaleMetric g0 c hc]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfin
    rw [← ENNReal.ofReal_toReal hfin'.ne, maximalTime_scaleMetric_toReal g0 c hc]
    exact (ENNReal.ofReal_lt_ofReal_iff (mul_pos hc hTpos)).mpr
      (mul_lt_mul_of_pos_left hti hc)
  · rw [maximalTime_scaleMetric_toReal g0 c hc]
    exact htLim.const_mul c
  · exact Filter.Tendsto.const_mul_atTop (inv_pos.mpr hc) hQLim
  · intro K hK A hA k η hη
    filter_upwards [hConv K hK A hA k η hη] with i ⟨hIcc, hKφ, hComp⟩
    refine ⟨?_, hKφ, ?_⟩
    · intro τ hτ
      have hτ' : c⁻¹ * τ ∈ Icc (t i - A / Q i) (t i) := by
        refine ⟨?_, ?_⟩
        · have h1 : c * t i - A / (c⁻¹ * Q i) ≤ τ := hτ.1
          have h2 : A / (c⁻¹ * Q i) = c * (A / Q i) := by
            field_simp [hc.ne', (hQ i).ne']
          rw [h2, ← mul_sub] at h1
          have h3 := mul_le_mul_of_nonneg_left h1 (inv_pos.mpr hc).le
          rwa [inv_mul_cancel_left₀ hc.ne'] at h3
        · have h1 := mul_le_mul_of_nonneg_left hτ.2 (inv_pos.mpr hc).le
          rwa [inv_mul_cancel_left₀ hc.ne'] at h1
      have hmem := hIcc hτ'
      rw [maximalTime_scaleMetric_toReal g0 c hc]
      refine ⟨?_, ?_⟩
      · have h0 := mul_le_mul_of_nonneg_left hmem.1 hc.le
        rwa [mul_zero, mul_inv_cancel_left₀ hc.ne'] at h0
      · have hT := mul_lt_mul_of_pos_left hmem.2 hc
        rwa [mul_inv_cancel_left₀ hc.ne'] at hT
    · have hmetric_eq :
          (fun s => scaleMetric (c⁻¹ * Q i) (mul_pos (inv_pos.mpr hc) (hQ i))
            (maximalFlowMetric (scaleMetric c hc g0) (c * t i + s / (c⁻¹ * Q i)))) =
          (fun s => scaleMetric (Q i) (hQ i)
            (maximalFlowMetric g0 (t i + s / Q i))) := by
        funext s
        have htime : c * t i + s / (c⁻¹ * Q i) = c * (t i + s / Q i) := by
          field_simp [hc.ne', (hQ i).ne']
        rw [htime]
        exact scaleMetric_maximalFlowMetric_eq g0 hc (hQ i) (t i + s / Q i)
      rw [hmetric_eq]
      exact hComp

/-- `HasBryantBlowUp` is invariant under constant positive rescaling of the initial metric
(rescaling `t i ↦ c * t i` and `Q i ↦ c⁻¹ * Q i` while keeping the same soliton and maps). -/
theorem hasBryantBlowUp_scaleMetric_iff
    {g0 : SmoothRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M}
    (c : ℝ) (hc : 0 < c) :
    HasBryantBlowUp (scaleMetric c hc g0) ↔ HasBryantBlowUp g0 := by
  constructor
  · intro hbu
    have hinv := hasBryantBlowUp_of_scaleMetric (inv_pos.mpr hc) hbu
    rwa [scaleMetric_inv_scaleMetric hc] at hinv
  · exact hasBryantBlowUp_of_scaleMetric hc

/-- On an empty closed three-manifold there are no points `x i : M`, so `HasBryantBlowUp`
cannot hold. -/
theorem not_hasBryantBlowUp_of_isEmpty [IsEmpty M]
    (g0 : SmoothRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M) :
    ¬ HasBryantBlowUp g0 := by
  rintro ⟨_, _, _, _, _, _, x, _⟩
  exact IsEmpty.false (x 0)

end Sanity

end DifferentialGeometry.RicciFlow
