/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.SelectedRadiusSublevelCover

/-! # Uniform original-radius sublevel covers -/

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

/-- Uniform constants for the original non-strict radius sublevel, at any positive exponent. -/
theorem CanonicalSplittingRegularity.exists_originalRadius_sublevel_cover
    {n Δ : ℕ} [NeZero n] (h : CanonicalSplittingRegularity.{u} n Δ)
    (Y τ₀ η : ℝ) (A Tm : ℝ≥0) (hτ₀ : 0 < τ₀) (hη : 0 < η) :
    ∃ r₀ C₀ : ℝ, r₀ ∈ Ioo (0 : ℝ) 1 ∧ 1 < C₀ ∧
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
      (_hanchor : ∀ i, T - τ₀ ∈ (D i).carrier)
      (_hN : ∀ i, -Y ≤ pointedNashEntropy (S i).base.metric (K i) (T - τ₀) T (pole i))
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
        ∀ (r : ℝ≥0), (r : ℝ) ∈ Ioc (0 : ℝ) r₀ →
        ∀ (k : ℕ), (k : ℤ) = (n : ℤ) + 2 - Δ →
        ∀ hbase : T - (Tm : ℝ) ∈ Iinf,
        let Q : Set Finf.SpaceTime :=
          {z | (z.time : ℝ) < T ∧ R z ≤ (r : ℝ≥0∞)} ∩
            Finf.parabolicNeighborhood ⟨⟨T, hTinf.1⟩, pinf⟩ A Tm 0 hbase
        ∃ c : Finset Finf.SpaceTime, (c : Set _) ⊆ Q ∧
          (c.card : ℝ) ≤ C₀ * (r : ℝ) ^ (-(k : ℝ) - η) ∧
          ∀ z ∈ Q, ∃ q ∈ c,
            ∃ hq : (q.time : ℝ) - (r ^ 2 : ℝ≥0) ∈ Iinf,
              z ∈ Finf.parabolicNeighborhood q r (r ^ 2) (r ^ 2) hq := by
  obtain ⟨δ, hdη, hcover⟩ := h.exists_selectedRadius_sublevel_cover_scale Y τ₀ η A Tm hτ₀ hη
  let r₀ : ℝ := (δ : ℝ) ^ 2 / 4
  let C₀ : ℝ := continuousRefinedStrongLimitCoverConstant n
    (((Y, ⟨τ₀, hτ₀⟩), (A, Tm), ⟨δ, δ.property.1⟩),
      ⟨(δ : ℝ) / 2, half_pos δ.property.1⟩)
  have hr₀ : r₀ ∈ Ioo (0 : ℝ) 1 := by
    have hsq : (δ : ℝ) ^ 2 < (δ : ℝ) := by
      simpa only [pow_two, one_mul] using mul_lt_mul_of_pos_right δ.property.2 δ.property.1
    exact ⟨div_pos (sq_pos_of_pos δ.property.1) (by norm_num),
      by dsimp only [r₀]; linarith only [hsq, δ.property.2]⟩
  have hC₀ : 1 < C₀ := one_lt_continuousRefinedStrongLimitCoverConstant n Y
    ⟨τ₀, hτ₀⟩ ⟨δ, δ.property.1⟩ ⟨(δ : ℝ) / 2, half_pos δ.property.1⟩ A Tm
  refine ⟨r₀, C₀, hr₀, hC₀, ?_⟩
  intro M _ _ _ _ _ _ D S hi hregular hf K hK T hT pole hanchor hN
    Iinf Finf hTinf pinf hI hHinf hν F μ ν domains full C hconv R hR hpast r hr k hk
    hbase Q
  have hrsmall : (r : ℝ) ∈ Ioc (0 : ℝ) ((δ : ℝ) * (δ : ℝ) / 4) := by
    simpa only [r₀, pow_two] using hr
  obtain ⟨c, hcQ, hcN, hc⟩ := hcover M D S hi hregular hf K hK T hT pole hanchor hN
    Iinf Finf hTinf pinf hI hHinf hν C hconv R hR hpast δ ⟨δ.property.1, le_rfl⟩
    r hrsmall k hk hbase
  refine ⟨c, hcQ, ?_, hc⟩
  have hdη' : (δ : ℝ) ≤ η := by linarith only [hdη, hη]
  exact hcN.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_ge hr.1 (hr.2.trans hr₀.2.le)
      (by linarith only [hdη'] : -(k : ℝ) - η ≤ -(k : ℝ) - (δ : ℝ)))
      (zero_lt_one.trans hC₀).le)

end RicciFlow.Bamler.Structure
