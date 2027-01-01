/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.ContinuousOriginalStrongStratumCover
import RicciFlow.Bamler.Structure.StrongQuantitativeLimitStratum
import RicciFlow.Bamler.MetricFlow.OriginalPointApproximation
import RicciFlow.Bamler.MetricFlow.TerminalKernelLimitCover
import RicciFlow.Bamler.MetricFlow.RicciFlowConcentration

/-! # Strong quantitative limit covers from original Ricci flows -/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.RicciFlow RicciFlow.Analysis.Heat.Evolving
open RicciFlow.Bamler.Structure RicciFlow.Bamler.Entropy
open Bamler.MetricFlow Bamler.MetricFlow.Correspondence
open scoped Manifold ContDiff NNReal ENNReal Topology
namespace Bamler.SmoothFlow
universe u v

/-- Jointly continuous large limit-cover coefficient, independent of source geometry. -/
def continuousStrongQuantitativeLimitCoverConstant (n : ℕ) :
    C((ℝ × Ioi (0 : ℝ)) × (ℝ≥0 × ℝ≥0) × Ioi (0 : ℝ), ℝ) :=
  ⟨fun p =>
    let ε : ℝ := p.2.2
    let pad : ℝ≥0 := ⟨ε ^ 2 / 2, by positivity⟩
    continuousBufferedStrongStratificationCoverConstant n
      (p.1, (p.2.1.1 + 1, p.2.1.2 + pad, 0), p.2.2), by
    let X := (ℝ × Ioi (0 : ℝ)) × (ℝ≥0 × ℝ≥0) × Ioi (0 : ℝ)
    let ε : X → ℝ := fun p => p.2.2
    have hε : Continuous ε :=
      continuous_subtype_val.comp (continuous_snd.comp continuous_snd)
    have hA : Continuous (fun p : X => p.2.1.1) :=
      continuous_fst.comp (continuous_fst.comp continuous_snd)
    have hTm : Continuous (fun p : X => p.2.1.2) :=
      continuous_snd.comp (continuous_fst.comp continuous_snd)
    have hpad : Continuous (fun p : X =>
        (⟨ε p ^ 2 / 2, by positivity⟩ : ℝ≥0)) :=
      ((hε.pow 2).div_const 2).subtype_mk _
    exact (continuousBufferedStrongStratificationCoverConstant n).continuous.comp
      (continuous_fst.prodMk (((hA.add continuous_const).prodMk
        ((hTm.add hpad).prodMk continuous_const)).prodMk
          (continuous_snd.comp continuous_snd)))⟩

/-- The limit coefficient is greater than one on its natural domain. -/
theorem one_lt_continuousStrongQuantitativeLimitCoverConstant
    (n : ℕ) (Y : ℝ) (τ₀ ε : Ioi (0 : ℝ)) (A Tm : ℝ≥0) :
    1 < continuousStrongQuantitativeLimitCoverConstant n ((Y, τ₀), (A, Tm), ε) := by
  let pad : ℝ≥0 := ⟨(ε : ℝ) ^ 2 / 2, by positivity⟩
  change 1 < continuousBufferedStrongStratificationCoverConstant n
    ((Y, τ₀), (A + 1, Tm + pad, 0), ε)
  exact one_lt_continuousBufferedStrongStratificationCoverConstant n Y τ₀ ε
    (A + 1) (Tm + pad) 0

variable {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : ℕ → Type u} [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace H (M i)]
  [∀ i, IsManifold I ∞ (M i)] [∀ i, T2Space (M i)]
  [∀ i, CompactSpace (M i)] [∀ i, ConnectedSpace (M i)]

/-- Cover the same actual strong limit stratum with a jointly continuous coefficient. -/
theorem exists_finset_strongQuantitativeLimitStratum_cover_with_continuous_bound
    {D : ℕ → RealTimeInterval} (S : ∀ i, SolutionOn (I := I) (M := M i) (D i))
    (hi : ∀ i, OrdConnected (D i).carrier)
    (hregular : ∀ i, interior (D i).carrier ⊆ (D i).regular)
    (hf : ∀ i, RicciFlow.Geometry.Flow.IsRicciFlowOn (S i).base.metric (D i).carrier)
    (K : ∀ i, KernelFunction (M i))
    (hK : ∀ i, IsEvolvingHeatKernelOn (S i).base.metric (D i).carrier (K i))
    {T Y τ₀ ε : ℝ} (hT : ∀ i, IsGreatest (D i).carrier T) (pole : ∀ i, M i)
    (hτ₀ : 0 < τ₀) (hanchor : ∀ i, T - τ₀ ∈ (D i).carrier)
    (hN : ∀ i, -Y ≤ pointedNashEntropy (S i).base.metric (K i) (T - τ₀) T (pole i))
    {Iinf : Set ℝ} (Finf : MetricFlow.{u} Iinf) (hTinf : IsGreatest Iinf T)
    (pinf : Finf.Slice ⟨T, hTinf.1⟩) (hI : Iinf.OrdConnected)
    (hHinf : Finf.IsHConcentrated (bamlerHn (Module.finrank ℝ E)))
    (hν : ∀ t, ((Finf.conjugateHeatKernelOfGreatest hTinf pinf).probability t :
      Measure (Finf.Slice t)).support = univ) :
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
      ∀ (k : ℕ) (A Tm σ : ℝ≥0),
        ∀ (hε : ε ∈ Ioo (0 : ℝ) 1) (_ : (σ : ℝ) ∈ Ioo (0 : ℝ) ε),
        ∀ hpast : T - (Tm : ℝ) - ε ^ 2 ∈ Iinf,
        let o : Finf.SpaceTime := ⟨⟨T, hTinf.1⟩, pinf⟩
        let hbase : T - (Tm : ℝ) ∈ Iinf :=
          hI.out hpast hTinf.1
            ⟨by nlinarith only [sq_nonneg ε], sub_le_self _ Tm.coe_nonneg⟩
        let Q := strongQuantitativeLimitStratum S hi hf K hK Finf C ε σ k ∩
          Finf.parabolicNeighborhood o A Tm 0 hbase
        ∃ c : Finset Finf.SpaceTime, (c : Set _) ⊆ Q ∧
          (c.card : ℝ) ≤ continuousStrongQuantitativeLimitCoverConstant
            (Module.finrank ℝ E) ((Y, ⟨τ₀, hτ₀⟩), (A, Tm), ⟨ε, hε.1⟩) *
            (σ : ℝ) ^ (-(k : ℝ) - ε) ∧
          ∀ z ∈ Q, ∃ q ∈ c,
            ∃ hq : (q.time : ℝ) - (σ ^ 2 : ℝ≥0) ∈ Iinf,
              z ∈ Finf.parabolicNeighborhood q σ (σ ^ 2) (σ ^ 2) hq := by
  classical
  intro F μ ν domains full C hconv k A Tm σ hε hσ hpast o hbase Q
  let m1 : ℝ≥0 := Tm + ⟨ε ^ 2 / 2, by positivity⟩
  let N := continuousStrongQuantitativeLimitCoverConstant (Module.finrank ℝ E)
    ((Y, ⟨τ₀, hτ₀⟩), (A, Tm), ⟨ε, hε.1⟩) *
    (σ : ℝ) ^ (-(k : ℝ) - ε)
  let W : ∀ j, Set (full j).SpaceTime := fun j => match j with
    | none => strongQuantitativeLimitStratum S hi hf K hK Finf C ε σ k
    | some i => {z | (z.point, (z.time : ℝ)) ∈
        scaleNormalizedStrongQuantitativeStratum (S i) (K i) ε k σ (ENNReal.ofReal ε)}
  have hslab : Icc (T - (Tm : ℝ) - ε ^ 2) T ⊆ Iinf := hI.out hpast hTinf.1
  have hm : Tm < m1 := by
    change Tm < Tm + ⟨ε ^ 2 / 2, by positivity⟩
    apply lt_add_of_pos_right
    exact_mod_cast half_pos (sq_pos_of_pos hε.1)
  have hbase1 : T - (m1 : ℝ) ∈ Iinf := by
    apply hslab
    change T - (Tm : ℝ) - ε ^ 2 ≤ T - ((Tm : ℝ) + ε ^ 2 / 2) ∧
      T - ((Tm : ℝ) + ε ^ 2 / 2) ≤ T
    constructor <;> nlinarith only [sq_nonneg ε, Tm.coe_nonneg]
  have hdeep : T - (Tm : ℝ) - (σ ^ 2 : ℝ≥0) ∈ Iinf := by
    apply hslab
    have hsq : (σ : ℝ) ^ 2 ≤ ε ^ 2 := by nlinarith [hσ.1, hσ.2]
    change T - (Tm : ℝ) - ε ^ 2 ≤ T - (Tm : ℝ) - (σ : ℝ) ^ 2 ∧
      T - (Tm : ℝ) - (σ : ℝ) ^ 2 ≤ T
    constructor <;> nlinarith only [hsq, sq_nonneg (σ : ℝ), Tm.coe_nonneg]
  have hc : ∀ a b : ℝ, Icc a b ⊆ Iinf →
      volume (Icc a b \ Iinf) = 0 ∧
      (∀ᶠ i in atTop, Icc a b ⊆ (D i).carrier) ∧
      Tendsto (fun i => (C.restrictTime
        (inter_subset_left : Iinf ∩ Icc a b ⊆ Iinf)).fDistanceWithin
        (some i) none (μ i) ν (∅ ∩ Icc a b)) atTop (𝓝 0) := by
    intro a b hab
    refine ⟨?_, (hconv a b hab).1, ?_⟩
    · rw [sdiff_eq_empty.mpr hab, measure_empty]
    · simpa only [empty_inter] using (hconv a b hab).2
  have happrox : ∀ z ∈ W none, ∃ y : ∀ j, (full j).SpaceTime,
      y none = z ∧ C.PointConvergesWithin (fun j => (y j).time)
        (fun j => (y j).point) ∅ ∧ ∀ᶠ i in atTop, y (some i) ∈ W (some i) := by
    intro z hz
    obtain ⟨y, hy0, hy, _⟩ :=
      exists_pointConvergesWithin_of_compact_kernel_convergence Finf F ν hν μ hI
        (fun i => ⟨T, (hT i).1⟩) hHinf
        (fun i => isHConcentrated_metricFlowOfRicciFlowOn (hi i) (hf i) (hK i)) C hc z
    exact ⟨y, hy0, hy, hz y hy0 hy⟩
  have hcover : ∀ᶠ i in atTop, ∃ c : Finset (F i).SpaceTime,
      (c.card : ℝ) ≤ N ∧ ∀ z ∈ W (some i),
        ∀ hb : T - (m1 : ℝ) ∈ (D i).carrier,
          z ∈ (F i).parabolicNeighborhood ⟨⟨T, (hT i).1⟩, pole i⟩ (A + 1) m1 0 hb →
            ∃ p ∈ c, ∃ hp : (p.time : ℝ) - ((σ / 8) ^ 2 : ℝ≥0) ∈ (D i).carrier,
              z ∈ (F i).parabolicNeighborhood p (σ / 8)
                ((σ / 8) ^ 2) ((σ / 8) ^ 2) hp := by
    filter_upwards [(hconv (T - (Tm : ℝ) - ε ^ 2) T hslab).1] with i hadmit
    let a := min (T - τ₀) (T - (Tm : ℝ) - ε ^ 2)
    have ha : a ∈ (D i).carrier := by
      by_cases h : T - τ₀ ≤ T - (Tm : ℝ) - ε ^ 2
      · simpa only [a, min_eq_left h] using hanchor i
      · simpa only [a, min_eq_right (le_of_not_ge h)] using
          hadmit ⟨le_rfl, by nlinarith only [Tm.coe_nonneg, sq_nonneg ε]⟩
    have haanchor : a ≤ T - τ₀ := min_le_left _ _
    have hapast : a ≤ T - (m1 : ℝ) - ε ^ 2 / 4 := by
      have ham : a ≤ T - (Tm : ℝ) - ε ^ 2 := min_le_right _ _
      change a ≤ T - ((Tm : ℝ) + ε ^ 2 / 2) - ε ^ 2 / 4
      nlinarith only [ham, sq_nonneg ε]
    obtain ⟨c, _, hcN, hcov⟩ :=
      exists_finset_strong_stratum_cover_of_ricciFlowOn_with_continuous_bound
        (S i) (hi i) (hregular i) (hf i) (hK i) (hT i) ha (pole i) k (A + 1) m1 σ
        hε hσ hτ₀ (hN i) haanchor hapast
    refine ⟨c, hcN, ?_⟩
    intro z hz hb hzN
    exact hcov z ⟨hz, hzN⟩
  let htop : ∀ j, IsGreatest (domains j) T := fun j => match j with
    | none => hTinf | some i => hT i
  let poles : ∀ j, (full j).Slice ⟨T, (htop j).1⟩ := fun j => match j with
    | none => pinf | some i => pole i
  exact C.exists_finset_localized_cover_of_terminal_kernel_convergence htop poles hI
    (fun a b hab => (hconv a b hab).1) (fun a b hab => (hconv a b hab).2)
    (lt_add_one A) hm (by exact_mod_cast hσ.1) hbase hbase1 hdeep W N happrox hcover

end Bamler.SmoothFlow
