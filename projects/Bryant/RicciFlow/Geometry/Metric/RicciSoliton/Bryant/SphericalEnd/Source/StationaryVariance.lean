/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Neck.StationaryOverlap
import RicciFlow.MeasureTheory.MetricVariance.Isometry
import Mathlib.MeasureTheory.Group.Prod

/-! # Time translation of stationary backward kernels and concentration

A stationary geometric presentation identifies kernel rows, including their
full measures, across slabs of the same duration. Hence concentration on a
conull nested family of times suffices for concentration at every time.
-/

noncomputable section
open Filter Set MeasureTheory ProbabilityTheory Bamler TopologicalSpace Function
open scoped Topology ENNReal
namespace BryantBlueprint.SphericalEnd

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
  {G : MetricFlow (Iio (0 : ℝ))} {e : SliceCoordinates X G}
  {d : X → X → ℝ≥0∞} {sm : (X → ℝ) → Prop} {L : (X → ℝ) → X → ℝ}

/-- Compactly supported cutoffs in stationary coordinates identify the full
backward probability at all pairs of times having the same separation. -/
theorem backwardProbabilityIn_eq_of_sub_eq [MetrizableSpace X] [SigmaCompactSpace X]
    (he : IsGeometricPresentation e (fun _ => d) sm (fun _ => L))
    (hcut : ∀ (K U : Set X), IsCompact K → IsOpen U → K ⊆ U →
      ∃ φ : X → ℝ, sm φ ∧ Continuous φ ∧ HasCompactSupport φ ∧
        EqOn φ 1 K ∧ support φ ⊆ U ∧ ∀ x, φ x ∈ Icc 0 1)
    (a b c t : Iio (0 : ℝ)) (hab : a < b) (hct : c < t)
    (h : (b : ℝ) - a = (t : ℝ) - c) (x : X) :
    backwardProbabilityIn e b x ⟨a, hab⟩ = backwardProbabilityIn e t x ⟨c, hct⟩ := by
  let μ := backwardProbabilityIn e b x ⟨a, hab⟩
  let ν := backwardProbabilityIn e t x ⟨c, hct⟩
  apply tendsto_nhds_unique (f := fun _ : ℕ => μ) (l := atTop) tendsto_const_nhds
  apply tendsto_probabilityMeasure_of_compact_cutoffs (test := fun φ => sm φ ∧ Continuous φ)
  · intro K U hK hU hKU
    obtain ⟨φ, hφ, hc, hsup⟩ := hcut K U hK hU hKU
    exact ⟨φ, ⟨hφ, hc⟩, hc, hsup⟩
  · intro φ hφ hK hp
    have slab (s t : Iio (0 : ℝ)) : Icc (s : ℝ) t ⊆ Iio (0 : ℝ) :=
      fun _ hy => hy.2.trans_lt t.property
    have hEq := he.kernelEvolution_eq_of_sub_eq a b c t hab hct (slab a b) (slab c t) h hφ.1 hK hp x
    simp only [μ, integral_backwardProbabilityIn _ _ _ _ hφ.2]
    rw [hEq]
    exact tendsto_const_nhds

/-- Variance is invariant under translating both times and retaining the same
spatial coordinates of both poles. -/
theorem kernelVariance_eq_of_stationary_rows
    (he : IsGeometricPresentation e (fun _ => d) sm (fun _ => L))
    (a b c t : Iio (0 : ℝ)) (hab : a < b) (hct : c < t)
    (hrows : ∀ x, backwardProbabilityIn e b x ⟨a, hab⟩ = backwardProbabilityIn e t x ⟨c, hct⟩)
    (x y : X) :
    metricVariance (G.kernel a b hab.le (e b x)) (G.kernel a b hab.le (e b y)) =
      metricVariance (G.kernel c t hct.le (e t x)) (G.kernel c t hct.le (e t y)) := by
  let F := (e a).symm.trans (e c)
  have hF : Isometry F := fun p q => by
    change edist (e c ((e a).symm p)) (e c ((e a).symm q)) = _
    rw [he.distance, ← he.distance a, (e a).apply_symm_apply, (e a).apply_symm_apply]
  have hmap (z : X) : (G.kernel a b hab.le (e b z)).map F = G.kernel c t hct.le (e t z) := by
    have hh := congrArg (fun μ : ProbabilityMeasure X => (μ : Measure X).map (e c)) (hrows z)
    change ((G.kernel a b hab.le (e b z)).map (e a).symm).map (e c) =
      ((G.kernel c t hct.le (e t z)).map (e c).symm).map (e c) at hh
    rw [Measure.map_map (e c).continuous.measurable (e a).symm.continuous.measurable,
      Measure.map_map (e c).continuous.measurable (e c).symm.continuous.measurable,
      (e c).self_comp_symm, Measure.map_id] at hh
    exact hh
  rw [← hmap x, ← hmap y, metricVariance_map_isometry _ _ hF]

/-- Simultaneously place two negative times in one retained set by a common
backward translation. The discarded sets may be nonmeasurable. -/
theorem exists_translate_mem_retained {E : ℕ → Set ℝ} (hE : Antitone E)
    (hnull : volume (⋂ k, E k) = 0) (a b : Iio (0 : ℝ)) :
    ∃ (k : ℕ) (r : ℝ), r < 0 ∧ (a : ℝ) + r ∈ Iio 0 \ E k ∧ (b : ℝ) + r ∈ Iio 0 \ E k := by
  have good : ∀ᵐ z : ℝ, z ∉ ⋂ k, E k := by
    simpa only [ae_iff, not_not, ofPred_mem_eq] using hnull
  have shift (s : ℝ) : ∀ᵐ r : ℝ, s + r ∉ ⋂ k, E k :=
    (quasiMeasurePreserving_add_left volume s).tendsto_ae good
  have both := (shift a).and (shift b)
  have hex : ∃ r ∈ Ioo (-1 : ℝ) 0, (a : ℝ) + r ∉ ⋂ k, E k ∧ (b : ℝ) + r ∉ ⋂ k, E k :=
    Measure.exists_mem_of_measure_ne_zero_of_ae (by simp) (ae_restrict_of_ae both)
  obtain ⟨r, hr, hra, hrb⟩ := hex
  simp only [mem_iInter, not_forall] at hra hrb
  obtain ⟨i, hi⟩ := hra
  obtain ⟨j, hj⟩ := hrb
  refine ⟨max i j, r, hr.2, ⟨?_, fun hx => hi (hE (le_max_left i j) hx)⟩,
    ⟨?_, fun hx => hj (hE (le_max_right i j) hx)⟩⟩
  · exact add_neg a.property hr.2
  · exact add_neg b.property hr.2

/-- Stationarity fills exceptional times in a nested family of concentration
estimates. A single translation works for both poles and both endpoint times. -/
theorem isHConcentrated_of_stationary_retained
    [MetrizableSpace X] [SigmaCompactSpace X]
    (he : IsGeometricPresentation e (fun _ => d) sm (fun _ => L))
    (hcut : ∀ (K U : Set X), IsCompact K → IsOpen U → K ⊆ U →
      ∃ φ : X → ℝ, sm φ ∧ Continuous φ ∧ HasCompactSupport φ ∧
        EqOn φ 1 K ∧ support φ ⊆ U ∧ ∀ x, φ x ∈ Icc 0 1)
    {E : ℕ → Set ℝ} (hE : Antitone E) (hnull : volume (⋂ k, E k) = 0) {H : NNReal}
    (hbound : ∀ (k : ℕ) (a b : Iio (0 : ℝ)), (a : ℝ) ∉ E k → (b : ℝ) ∉ E k →
      ∀ (hab : a ≤ b) (x y : G.Slice b),
        metricVariance (G.kernel a b hab x) (G.kernel a b hab y) ≤
          edist x y ^ 2 + ENNReal.ofReal ((H : ℝ) * ((b : ℝ) - a))) : G.IsHConcentrated H := by
  intro a b hab p q
  rcases lt_or_eq_of_le hab with hab | rfl
  · obtain ⟨k, r, _, hA, hB⟩ := exists_translate_mem_retained hE hnull a b
    let c : Iio (0 : ℝ) := ⟨(a : ℝ) + r, hA.1⟩
    let t : Iio (0 : ℝ) := ⟨(b : ℝ) + r, hB.1⟩
    have hct : c < t := add_lt_add_left (show (a : ℝ) < b from hab) _
    have hd : (b : ℝ) - a = (t : ℝ) - c := by dsimp [t, c]; ring
    let x := (e b).symm p
    let y := (e b).symm q
    have hv := kernelVariance_eq_of_stationary_rows he a b c t hab hct
      (backwardProbabilityIn_eq_of_sub_eq he hcut a b c t hab hct hd) x y
    have hb := hbound k c t hA.2 hB.2 hct.le (e t x) (e t y)
    rw [← hv, he.distance, ← he.distance b, ← hd] at hb
    simpa only [x, y, Homeomorph.apply_symm_apply] using hb
  · simp [G.kernel_refl, Kernel.id_apply]

end BryantBlueprint.SphericalEnd
