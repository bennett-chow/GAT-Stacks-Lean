/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.ContinuousEventualOriginalRadiusSublevelCover
import RicciFlow.Bamler.Structure.LowDimensionalOriginalRadius

/-! # The source covering exponent for every original limit radius -/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry Bamler
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open Bamler.SmoothFlow Bamler.MetricFlow Bamler.MetricFlow.Correspondence
open scoped Manifold ContDiff NNReal ENNReal Topology
universe u v
namespace RicciFlow.Bamler.Structure

private local instance {n : ℕ} [NeZero n] :
    NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) :=
  ⟨by rw [finrank_euclideanSpace_fin]; exact NeZero.ne n⟩


/-- Every original limit radius admits covers with the literal real source exponent. -/
theorem CanonicalSplittingRegularity.exists_continuous_eventual_originalRadius_source_sublevel_cover
    {n Δ : ℕ} [NeZero n] (h : CanonicalSplittingRegularity.{u} n Δ)
    (hΔ : Δ ∈ Icc 1 4) :
    ∃ r₀ C₀ : C((ℝ × Ioi (0 : ℝ)) × (ℝ≥0 × ℝ≥0) × Ioi (0 : ℝ), ℝ), ∀ q,
    let Y := q.1.1
    let τ₀ : ℝ := q.1.2
    let A : ℝ≥0 := q.2.1.1
    let Tm : ℝ≥0 := q.2.1.2
    let η : ℝ := q.2.2
    r₀ q ∈ Ioo (0 : ℝ) 1 ∧ 1 < C₀ q ∧
    ∀ (M : ℕ → Type u) [∀ i, TopologicalSpace (M i)]
      [∀ i, ChartedSpace (EuclideanSpace ℝ (Fin n)) (M i)]
      [∀ i, IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ (M i)]
      [∀ i, T2Space (M i)] [∀ i, CompactSpace (M i)] [∀ i, ConnectedSpace (M i)]
      (D : ℕ → RealTimeInterval)
      (S : ∀ i, SolutionOn (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin n))) (M := M i) (D i))
      (hi : ∀ i, OrdConnected (D i).carrier)
      (_hregular : ∀ i, interior (D i).carrier ⊆ (D i).regular)
      (hf : ∀ i, RicciFlow.Geometry.Flow.IsRicciFlowOn (S i).base.metric (D i).carrier)
      (K : ∀ i, KernelFunction (M i))
      (hK : ∀ i, IsEvolvingHeatKernelOn (S i).base.metric (D i).carrier (K i))
      (T : ℝ) (hT : ∀ i, IsGreatest (D i).carrier T) (pole : ∀ i, M i)
      (_hanchor : ∀ᶠ i in atTop, T - τ₀ ∈ (D i).carrier)
      (_hN : ∀ᶠ i in atTop, -Y ≤ pointedNashEntropy (S i).base.metric (K i) (T - τ₀) T (pole i))
      (Iinf : Set ℝ) (Finf : MetricFlow.{u} Iinf) (hTinf : IsGreatest Iinf T)
      (pinf : Finf.Slice ⟨T, hTinf.1⟩) (_hI : Iinf.OrdConnected)
      (_hHinf : Finf.IsHConcentrated (bamlerHn n))
      (_hν : ∀ t, ((Finf.conjugateHeatKernelOfGreatest hTinf pinf).probability t :
        Measure (Finf.Slice t)).support = univ),
    let F : ∀ i, MetricFlow.{u} (D i).carrier :=
      fun i => metricFlowOfRicciFlowOn (hi i) (hf i) (hK i)
    let μ : ∀ i, (F i).ConjugateHeatFlow :=
      fun i => (F i).conjugateHeatKernelOfGreatest (hT i) (pole i)
    let ν := Finf.conjugateHeatKernelOfGreatest hTinf pinf
    let domains : Option ℕ → Set ℝ := fun o => o.elim Iinf (fun i => (D i).carrier)
    let full : ∀ o, MetricFlow.{u} (domains o) := fun o => match o with
      | none => Finf | some i => F i
    ∀ C : Correspondence.{u, v} full Iinf,
      (∀ a b : ℝ, Icc a b ⊆ Iinf →
        (∀ᶠ i in atTop, Icc a b ⊆ (D i).carrier) ∧
        Tendsto (fun i => (C.restrictTime
          (inter_subset_left : Iinf ∩ Icc a b ⊆ Iinf)).fDistanceWithin
          (some i) none (μ i) ν ∅) atTop (𝓝 0)) →
      ∀ R : Finf.SpaceTime → ℝ≥0∞,
        (∀ z : Finf.SpaceTime, (z.time : ℝ) < T →
          ∀ (t : ∀ i, (D i).carrier) (x : ∀ i, M i),
            C.PointConvergesWithin
              (fun o => match o with | none => z.time | some i => t i)
              (fun o => match o with | none => z.point | some i => x i) ∅ →
            Tendsto (fun i => curvatureRadius (S i) (x i) (t i)) atTop (𝓝 (R z))) →
        T - (Tm : ℝ) - η ^ 2 ∈ Iinf →
        ∀ (r : ℝ≥0), (r : ℝ) ∈ Ioc (0 : ℝ) (r₀ q) →
        ∀ hbase : T - (Tm : ℝ) ∈ Iinf,
        let Q : Set Finf.SpaceTime :=
          {z | (z.time : ℝ) < T ∧ R z ≤ (r : ℝ≥0∞)} ∩
            Finf.parabolicNeighborhood ⟨⟨T, hTinf.1⟩, pinf⟩ A Tm 0 hbase
        ∃ c : Finset Finf.SpaceTime, (c : Set _) ⊆ Q ∧
          (c.card : ℝ) ≤ C₀ q * (r : ℝ) ^ (-(n : ℝ) - 2 + (Δ : ℝ) - η) ∧
          ∀ z ∈ Q, ∃ q ∈ c,
            ∃ hq : (q.time : ℝ) - (r ^ 2 : ℝ≥0) ∈ Iinf,
              z ∈ Finf.parabolicNeighborhood q r (r ^ 2) (r ^ 2) hq := by
  classical
  obtain ⟨r₀, C₀, hcover⟩ := h.exists_continuous_eventual_originalRadius_sublevel_cover
  refine ⟨r₀, C₀, ?_⟩
  intro q Y τ₀ A Tm η
  refine ⟨(hcover q).1, (hcover q).2.1, ?_⟩
  intro M _ _ _ _ _ _ D S hi hregular hf K hK T hT pole hanchor hN
    Iinf Finf hTinf pinf hI hHinf hν F μ ν domains full C hconv R hR hpast
    r hr hbase Q
  by_cases hdim : n ≤ 1
  · have htop := originalRadius_eq_top_of_dimension_le_one n hdim M D S hi hf K hK
      T hT pole Iinf Finf hTinf pinf hI hHinf hν C hconv R hR
    refine ⟨∅, by simp, ?_, ?_⟩
    · simpa only [Finset.card_empty, Nat.cast_zero] using
        mul_nonneg (le_trans zero_le_one (hcover q).2.1.le) (Real.rpow_nonneg r.coe_nonneg _)
    · intro z hz
      exact False.elim (not_le_of_gt ENNReal.coe_lt_top ((htop z hz.1.1) ▸ hz.1.2))
  · have hΔn : Δ ≤ n + 2 := by
      have hd : Δ ≤ 4 := hΔ.2
      omega
    let k : ℕ := n + 2 - Δ
    have hk : (k : ℤ) = (n : ℤ) + 2 - Δ := by dsimp only [k]; omega
    have hkr : (k : ℝ) = (n : ℝ) + 2 - Δ := by
      dsimp only [k]
      rw [Nat.cast_sub hΔn, Nat.cast_add, Nat.cast_ofNat]
    have he : -(k : ℝ) - η = -(n : ℝ) - 2 + (Δ : ℝ) - η := by
      rw [hkr]
      ring
    dsimp only [η] at he
    simpa only [he] using (hcover q).2.2 M D S hi hregular hf K hK T hT pole
      hanchor hN Iinf Finf hTinf pinf hI hHinf hν C hconv R hR hpast r hr k hk hbase

end RicciFlow.Bamler.Structure
