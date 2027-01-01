/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.ContinuousStrongQuantitativeLimitCover
import RicciFlow.Bamler.Structure.RefinedOriginalStrongStratumCover

/-! # Refined covers of prescribed strong-limit subsets -/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.RicciFlow RicciFlow.Analysis.Heat.Evolving
open RicciFlow.Bamler.Structure RicciFlow.Bamler.Entropy RicciFlow.Bamler.Volume
open Bamler.MetricFlow Bamler.MetricFlow.Correspondence
open scoped Manifold ContDiff NNReal ENNReal Topology
namespace Bamler.SmoothFlow
universe u v

/-- Jointly continuous large coefficient for refined limit covers. -/
def continuousRefinedStrongLimitCoverConstant (n : ℕ) :
    C(((ℝ × Ioi (0 : ℝ)) × (ℝ≥0 × ℝ≥0) × Ioi (0 : ℝ)) × Ioi (0 : ℝ), ℝ) :=
  ⟨fun p => 1 + transportCoveringConstant n 1 1 1 1 / (p.2 : ℝ) ^ (n + 2) *
    continuousStrongQuantitativeLimitCoverConstant n p.1, by
    let X := ((ℝ × Ioi (0 : ℝ)) × (ℝ≥0 × ℝ≥0) × Ioi (0 : ℝ)) × Ioi (0 : ℝ)
    have hρ : Continuous (fun p : X => (p.2 : ℝ)) :=
      continuous_subtype_val.comp continuous_snd
    exact continuous_const.add
      ((continuous_const.div (hρ.pow (n + 2))
        (fun p => pow_ne_zero _ p.2.property.ne')).mul
          ((continuousStrongQuantitativeLimitCoverConstant n).continuous.comp
            continuous_fst))⟩

/-- The refined limit coefficient exceeds one for every positive ratio. -/
theorem one_lt_continuousRefinedStrongLimitCoverConstant
    (n : ℕ) (Y : ℝ) (τ₀ ε ρ : Ioi (0 : ℝ)) (A Tm : ℝ≥0) :
    1 < continuousRefinedStrongLimitCoverConstant n
      (((Y, τ₀), (A, Tm), ε), ρ) := by
  have hC : 0 < transportCoveringConstant n 1 1 1 1 :=
    zero_lt_one.trans (one_lt_transportCoveringConstant _ _ _ _ (by norm_num) (by norm_num))
  have hB : 0 < continuousStrongQuantitativeLimitCoverConstant n
      ((Y, τ₀), (A, Tm), ε) :=
    zero_lt_one.trans
      (one_lt_continuousStrongQuantitativeLimitCoverConstant n Y τ₀ ε A Tm)
  exact lt_add_of_pos_right _ (mul_pos (div_pos hC (pow_pos ρ.property _)) hB)

variable {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : ℕ → Type u} [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace H (M i)]
  [∀ i, IsManifold I ∞ (M i)] [∀ i, T2Space (M i)]
  [∀ i, CompactSpace (M i)] [∀ i, ConnectedSpace (M i)]

/-- Refine covers of any prescribed subset of the same actual strong limit stratum. -/
theorem exists_finset_refined_strongQuantitativeLimitStratum_subset_cover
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
      ∀ (k : ℕ) (A Tm σ ρ : ℝ≥0),
        ∀ (hε : ε ∈ Ioo (0 : ℝ) 1) (_ : (σ : ℝ) ∈ Ioo (0 : ℝ) ε)
          (hρ : (ρ : ℝ) ∈ Ioc (0 : ℝ) 1),
        ∀ hpast : T - (Tm : ℝ) - ε ^ 2 ∈ Iinf,
        let o : Finf.SpaceTime := ⟨⟨T, hTinf.1⟩, pinf⟩
        let hbase : T - (Tm : ℝ) ∈ Iinf :=
          hI.out hpast hTinf.1
            ⟨by nlinarith only [sq_nonneg ε], sub_le_self _ Tm.coe_nonneg⟩
        ∀ Q : Set Finf.SpaceTime,
          Q ⊆ strongQuantitativeLimitStratum S hi hf K hK Finf C ε σ k ∩
            Finf.parabolicNeighborhood o A Tm 0 hbase →
        ∃ c : Finset Finf.SpaceTime, (c : Set _) ⊆ Q ∧
          (c.card : ℝ) ≤ continuousRefinedStrongLimitCoverConstant
            (Module.finrank ℝ E) (((Y, ⟨τ₀, hτ₀⟩), (A, Tm), ⟨ε, hε.1⟩), ⟨ρ, hρ.1⟩) *
            (σ : ℝ) ^ (-(k : ℝ) - ε) ∧
          ∀ z ∈ Q, ∃ q ∈ c,
            ∃ hq : (q.time : ℝ) - ((ρ * σ) ^ 2 : ℝ≥0) ∈ Iinf,
              z ∈ Finf.parabolicNeighborhood q (ρ * σ) ((ρ * σ) ^ 2) ((ρ * σ) ^ 2) hq := by
  classical
  intro F μ ν domains full C hconv k A Tm σ ρ hε hσ hρ hpast o hbase Q hQ
  let m1 : ℝ≥0 := Tm + ⟨ε ^ 2 / 2, by positivity⟩
  let N := continuousRefinedStrongLimitCoverConstant (Module.finrank ℝ E)
    (((Y, ⟨τ₀, hτ₀⟩), (A, Tm), ⟨ε, hε.1⟩), ⟨ρ, hρ.1⟩) *
    (σ : ℝ) ^ (-(k : ℝ) - ε)
  let W : ∀ j, Set (full j).SpaceTime := fun j => match j with
    | none => Q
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
  have hrs : (ρ * σ : ℝ≥0) ≤ σ := by
    exact mul_le_of_le_one_left zero_le (by exact_mod_cast hρ.2)
  have hr : 0 < ρ * σ := mul_pos (by exact_mod_cast hρ.1) (by exact_mod_cast hσ.1)
  have hdeep : T - (Tm : ℝ) - ((ρ * σ) ^ 2 : ℝ≥0) ∈ Iinf := by
    apply hslab
    have hsmall : ((ρ * σ : ℝ≥0) : ℝ) < ε :=
      (NNReal.coe_le_coe.mpr hrs).trans_lt hσ.2
    have hsq : ((ρ * σ : ℝ≥0) : ℝ) ^ 2 ≤ ε ^ 2 := by
      nlinarith only [hsmall, (ρ * σ).coe_nonneg, hε.1]
    change T - (Tm : ℝ) - ε ^ 2 ≤ T - (Tm : ℝ) - ((ρ * σ : ℝ≥0) : ℝ) ^ 2 ∧
      T - (Tm : ℝ) - ((ρ * σ : ℝ≥0) : ℝ) ^ 2 ≤ T
    constructor <;> nlinarith only [hsq, sq_nonneg ((ρ * σ : ℝ≥0) : ℝ), Tm.coe_nonneg]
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
    exact ⟨y, hy0, hy, (hQ hz).1 y hy0 hy⟩
  have hcover : ∀ᶠ i in atTop, ∃ c : Finset (F i).SpaceTime,
      (c.card : ℝ) ≤ N ∧ ∀ z ∈ W (some i),
        ∀ hb : T - (m1 : ℝ) ∈ (D i).carrier,
          z ∈ (F i).parabolicNeighborhood ⟨⟨T, (hT i).1⟩, pole i⟩ (A + 1) m1 0 hb →
            ∃ p ∈ c, ∃ hp : (p.time : ℝ) - (((ρ * σ) / 8) ^ 2 : ℝ≥0) ∈ (D i).carrier,
              z ∈ (F i).parabolicNeighborhood p ((ρ * σ) / 8)
                (((ρ * σ) / 8) ^ 2) (((ρ * σ) / 8) ^ 2) hp := by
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
      exists_finset_refined_strong_cover_of_ricciFlowOn
        (S i) (hi i) (hregular i) (hf i) (hK i) (hT i) ha (pole i) k (A + 1) m1 σ ρ
        hε hσ hρ hτ₀ (hN i) haanchor hapast
    refine ⟨c, hcN, ?_⟩
    intro z hz hb hzN
    rw [mul_div_assoc]
    exact hcov z ⟨hz, hzN⟩
  let htop : ∀ j, IsGreatest (domains j) T := fun j => match j with
    | none => hTinf | some i => hT i
  let poles : ∀ j, (full j).Slice ⟨T, (htop j).1⟩ := fun j => match j with
    | none => pinf | some i => pole i
  obtain ⟨c, hcQ, hcN, hc⟩ :=
    C.exists_finset_localized_cover_of_terminal_kernel_convergence htop poles hI
    (fun a b hab => (hconv a b hab).1) (fun a b hab => (hconv a b hab).2)
    (lt_add_one A) hm hr hbase hbase1 hdeep W N happrox hcover
  exact ⟨c, fun _ hz => (hcQ hz).1, hcN, fun z hz => hc z ⟨hz, (hQ hz).2⟩⟩

end Bamler.SmoothFlow
