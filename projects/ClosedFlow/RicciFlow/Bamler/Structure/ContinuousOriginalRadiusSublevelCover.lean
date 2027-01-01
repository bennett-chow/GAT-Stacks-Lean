/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.ContinuousSelectedRadiusStrongStratum
import RicciFlow.Bamler.Structure.RefinedStrongQuantitativeLimitCover

/-! # Continuous original-radius sublevel covers -/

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

/-- Jointly continuous constants cover the same non-strict original-radius
sublevels with centers in the sublevel and any positive loss exponent. -/
theorem CanonicalSplittingRegularity.exists_continuous_originalRadius_sublevel_cover
    {n Δ : ℕ} [NeZero n] (h : CanonicalSplittingRegularity.{u} n Δ) :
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
        ∀ (r : ℝ≥0), (r : ℝ) ∈ Ioc (0 : ℝ) (r₀ q) →
        ∀ (k : ℕ), (k : ℤ) = (n : ℤ) + 2 - Δ →
        ∀ hbase : T - (Tm : ℝ) ∈ Iinf,
        let Q : Set Finf.SpaceTime :=
          {z | (z.time : ℝ) < T ∧ R z ≤ (r : ℝ≥0∞)} ∩
            Finf.parabolicNeighborhood ⟨⟨T, hTinf.1⟩, pinf⟩ A Tm 0 hbase
        ∃ c : Finset Finf.SpaceTime, (c : Set _) ⊆ Q ∧
          (c.card : ℝ) ≤ C₀ q * (r : ℝ) ^ (-(k : ℝ) - η) ∧
          ∀ z ∈ Q, ∃ q ∈ c,
            ∃ hq : (q.time : ℝ) - (r ^ 2 : ℝ≥0) ∈ Iinf,
              z ∈ Finf.parabolicNeighborhood q r (r ^ 2) (r ^ 2) hq := by
  classical
  let X := (ℝ × Ioi (0 : ℝ)) × (ℝ≥0 × ℝ≥0) × Ioi (0 : ℝ)
  obtain ⟨d, hd⟩ := h.exists_continuous_selectedRadius_stratum_scale
  let P : X → ((ℝ × Ioi (0 : ℝ)) × (ℝ≥0 × ℝ≥0) × Ioi (0 : ℝ)) × Ioi (0 : ℝ) :=
    fun q => ((q.1, q.2.1, ⟨d q, (hd q).1.1⟩), ⟨d q / 2, half_pos (hd q).1.1⟩)
  have hde : Continuous (fun q : X => (⟨d q, (hd q).1.1⟩ : Ioi (0 : ℝ))) :=
    d.continuous.subtype_mk _
  have hdr : Continuous (fun q : X =>
      (⟨d q / 2, half_pos (hd q).1.1⟩ : Ioi (0 : ℝ))) :=
    (d.continuous.div_const 2).subtype_mk _
  have hP : Continuous P :=
    (continuous_fst.prodMk ((continuous_fst.comp continuous_snd).prodMk hde)).prodMk hdr
  let r₀ : C(X, ℝ) := ⟨fun q => (d q) ^ 2 / 4, (d.continuous.pow 2).div_const 4⟩
  let C₀ : C(X, ℝ) := ⟨fun q => continuousRefinedStrongLimitCoverConstant n (P q),
    (continuousRefinedStrongLimitCoverConstant n).continuous.comp hP⟩
  refine ⟨r₀, C₀, ?_⟩
  intro q Y τ₀ A Tm η
  let δ : ℝ := d q
  have hδ : δ ∈ Ioo (0 : ℝ) 1 := (hd q).1
  have hdη : δ ≤ η / 4 := (hd q).2.1
  have hstratum := (hd q).2.2
  have hτ₀ : 0 < τ₀ := q.1.2.property
  have hη : 0 < η := q.2.2.property
  have hr₀ : r₀ q ∈ Ioo (0 : ℝ) 1 := by
    change δ ^ 2 / 4 ∈ Ioo (0 : ℝ) 1
    have hsq : δ ^ 2 < δ := by
      simpa only [pow_two, one_mul] using mul_lt_mul_of_pos_right hδ.2 hδ.1
    exact ⟨div_pos (sq_pos_of_pos hδ.1) (by norm_num), by linarith only [hsq, hδ.2]⟩
  have hC₀ : 1 < C₀ q := one_lt_continuousRefinedStrongLimitCoverConstant n Y
    q.1.2 ⟨δ, hδ.1⟩ ⟨δ / 2, half_pos hδ.1⟩ A Tm
  refine ⟨hr₀, hC₀, ?_⟩
  intro M _ _ _ _ _ _ D S hi hregular hf K hK T hT pole hanchor hN
    Iinf Finf hTinf pinf hI hHinf hν F μ ν domains full C hconv R hR hpast
    r hr k hk hbase Q
  have hrupper : (r : ℝ) ≤ r₀ q := hr.2
  let ε : ℝ := δ
  have hε : ε ∈ Ioc (0 : ℝ) δ := ⟨hδ.1, le_rfl⟩
  change (r : ℝ) ∈ Ioc (0 : ℝ) (δ ^ 2 / 4) at hr
  rw [pow_two] at hr
  let σ : ℝ≥0 := ⟨2 * (r : ℝ) / δ, div_nonneg (mul_nonneg (by norm_num) r.coe_nonneg) hδ.1.le⟩
  let ρ : ℝ≥0 := ⟨δ / 2, (half_pos hδ.1).le⟩
  have hσpos : 0 < (σ : ℝ) := div_pos (mul_pos (by norm_num) hr.1) hδ.1
  have hσlt : (σ : ℝ) < ε := by
    change 2 * (r : ℝ) / δ < ε
    apply (div_lt_iff₀ hδ.1).mpr
    nlinarith only [hr.2, mul_pos hδ.1 hε.1]
  have hρ : (ρ : ℝ) ∈ Ioc (0 : ℝ) 1 :=
    ⟨half_pos hδ.1, by change δ / 2 ≤ 1; linarith only [hδ.2]⟩
  have hscale : ρ * σ = r := by
    apply NNReal.eq
    change δ / 2 * (2 * (r : ℝ) / δ) = r
    field_simp [hδ.1.ne']
  have hdσ : δ * (σ : ℝ) = 2 * (r : ℝ) := by
    change δ * (2 * (r : ℝ) / δ) = 2 * (r : ℝ)
    field_simp [hδ.1.ne']
  have hrσ : (r : ℝ) ≤ (σ : ℝ) := by
    change (r : ℝ) ≤ 2 * (r : ℝ) / δ
    apply (le_div_iff₀ hδ.1).mpr
    nlinarith only [mul_le_mul_of_nonneg_right hδ.2.le r.coe_nonneg, r.coe_nonneg]
  have hεone : ε ∈ Ioo (0 : ℝ) 1 := ⟨hε.1, hε.2.trans_lt hδ.2⟩
  have hεη : ε ≤ η := by linarith only [hε.2, hdη, hη]
  have hpastε : T - (Tm : ℝ) - ε ^ 2 ∈ Iinf := by
    apply hI.out hpast hTinf.1
    constructor <;> nlinarith only [hεη, hε.1, hη, Tm.coe_nonneg, sq_nonneg ε]
  have hQ : Q ⊆ strongQuantitativeLimitStratum S hi hf K hK Finf C ε σ k ∩
      Finf.parabolicNeighborhood ⟨⟨T, hTinf.1⟩, pinf⟩ A Tm 0 hbase := by
    intro z hz
    have hsmall : R z < ENNReal.ofReal (δ * (σ : ℝ)) := by
      have htwice : (r : ℝ≥0∞) < ENNReal.ofReal (δ * (σ : ℝ)) := by
        rw [hdσ]
        simpa only [ENNReal.ofReal_coe_nnreal] using
          (ENNReal.ofReal_lt_ofReal_iff (by linarith only [hr.1] : 0 < 2 * (r : ℝ))).mpr
            (by linarith only [hr.1] : (r : ℝ) < 2 * (r : ℝ))
      exact hz.1.2.trans_lt htwice
    refine ⟨?_, hz.2⟩
    exact hstratum M D S hi hregular hf K hK T hT pole hanchor hN
      Iinf Finf hTinf pinf hI C hconv R hR hpast ε σ hε ⟨hσpos, hσlt⟩ k hk
      hbase z hz.2 hz.1.1 hsmall
  have hH : Finf.IsHConcentrated (bamlerHn (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)))) :=
    by simpa only [finrank_euclideanSpace_fin] using hHinf
  obtain ⟨c, hcQ, hcN, hcov⟩ :=
    exists_finset_refined_strongQuantitativeLimitStratum_subset_cover
      S hi hregular hf K hK hT pole hτ₀ hanchor hN Finf hTinf pinf hI hH hν
      C hconv k A Tm σ ρ hεone ⟨hσpos, hσlt⟩ hρ hpastε Q hQ
  let B := continuousRefinedStrongLimitCoverConstant n
    (((Y, ⟨τ₀, hτ₀⟩), (A, Tm), ⟨ε, hε.1⟩), ⟨δ / 2, half_pos hδ.1⟩)
  have hB : 0 < B := zero_lt_one.trans
    (one_lt_continuousRefinedStrongLimitCoverConstant n Y ⟨τ₀, hτ₀⟩ ⟨ε, hε.1⟩
      ⟨δ / 2, half_pos hδ.1⟩ A Tm)
  have hcard : (c.card : ℝ) ≤ B * (σ : ℝ) ^ (-(k : ℝ) - ε) := by
    have hparam : (⟨(ρ : ℝ), hρ.1⟩ : Ioi (0 : ℝ)) =
        ⟨δ / 2, half_pos hδ.1⟩ := Subtype.ext rfl
    simp only [finrank_euclideanSpace_fin] at hcN
    rw [hparam] at hcN
    exact hcN
  have hcardr : (c.card : ℝ) ≤ B * (r : ℝ) ^ (-(k : ℝ) - ε) :=
    hcard.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos hr.1 hrσ (by have := Nat.cast_nonneg (α := ℝ) k; linarith))
        hB.le)
  refine ⟨c, hcQ, ?_, ?_⟩
  · have hrone : (r : ℝ) ≤ 1 := hrupper.trans hr₀.2.le
    exact hcardr.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_ge hr.1 hrone
        (by linarith only [hεη] : -(k : ℝ) - η ≤ -(k : ℝ) - ε)) hB.le)
  · rw [hscale] at hcov
    exact hcov

end RicciFlow.Bamler.Structure
