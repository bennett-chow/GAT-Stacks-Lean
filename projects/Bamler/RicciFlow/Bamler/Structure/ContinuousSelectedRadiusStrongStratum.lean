/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.ContinuousOriginalNeighborhoodSplittingRegularity
import RicciFlow.Bamler.Structure.StrongQuantitativeLimitStratum
import RicciFlow.Bamler.MetricFlow.TerminalPointConvergence
import RicciFlow.Bamler.MetricFlow.PointConvergenceNeighborhood

/-! # Continuous selected-radius scales for original strong limit strata -/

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

/-- One jointly continuous scale places strict selected-radius sublevels in the same
original strong limit strata, retaining the original point-limit identity. -/
theorem CanonicalSplittingRegularity.exists_continuous_selectedRadius_stratum_scale
    {n Δ : ℕ} [NeZero n] (h : CanonicalSplittingRegularity.{u} n Δ) :
    ∃ δ : C((ℝ × Ioi (0 : ℝ)) × (ℝ≥0 × ℝ≥0) × Ioi (0 : ℝ), ℝ), ∀ q,
    let Y := q.1.1
    let τ₀ : ℝ := q.1.2
    let A : ℝ≥0 := q.2.1.1
    let Tm : ℝ≥0 := q.2.1.2
    let η : ℝ := q.2.2
    δ q ∈ Ioo (0 : ℝ) 1 ∧ δ q ≤ η / 4 ∧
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
      (pinf : Finf.Slice ⟨T, hTinf.1⟩) (_hI : Iinf.OrdConnected),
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
        ∀ (ε σ : ℝ), ε ∈ Ioc (0 : ℝ) (δ q) → σ ∈ Ioo (0 : ℝ) ε →
        ∀ (k : ℕ), (k : ℤ) = (n : ℤ) + 2 - Δ →
        ∀ hbase : T - (Tm : ℝ) ∈ Iinf,
        ∀ z ∈ Finf.parabolicNeighborhood ⟨⟨T, hTinf.1⟩, pinf⟩ A Tm 0 hbase,
          (z.time : ℝ) < T → R z < ENNReal.ofReal (δ q * σ) →
          z ∈ strongQuantitativeLimitStratum S hi hf K hK Finf C ε σ k := by
  classical
  let X := (ℝ × Ioi (0 : ℝ)) × (ℝ≥0 × ℝ≥0) × Ioi (0 : ℝ)
  obtain ⟨cf, hcf⟩ := h.exists_continuous_original_neighborhood_curvature_scale
  let P : X → X := fun q => (q.1,
    ((q.2.1.1 + 1, q.2.1.2 + ⟨(q.2.2 : ℝ) ^ 2 / 2, by positivity⟩),
      ⟨(q.2.2 : ℝ) / 2, by
        change (0 : ℝ) < (q.2.2 : ℝ) / 2
        exact half_pos q.2.2.property⟩))
  have hP : Continuous P := by fun_prop
  have hηcont : Continuous (fun q : X => (q.2.2 : ℝ) / 4) := by fun_prop
  let δf : C(X, ℝ) := ⟨fun q => min (cf (P q)) ((q.2.2 : ℝ) / 4),
    (cf.continuous.comp hP).min hηcont⟩
  refine ⟨δf, ?_⟩
  intro q Y τ₀ A Tm η
  have hη : 0 < η := q.2.2.property
  let m1 : ℝ≥0 := Tm + ⟨η ^ 2 / 2, by positivity⟩
  let c := cf (P q)
  have hc : c ∈ Ioo (0 : ℝ) 1 := (hcf (P q)).1
  have hreg := (hcf (P q)).2
  let δ := min c (η / 4)
  have hδ : 0 < δ := lt_min hc.1 (by positivity)
  refine ⟨⟨hδ, (min_le_left _ _).trans_lt hc.2⟩, min_le_right _ _, ?_⟩
  intro M _ _ _ _ _ _ D S hi hregular hf K hK T hT pole hanchor hN
    Iinf Finf hTinf pinf hI F μ ν domains full C hconv R hR hpast ε σ hε hσ k hk
    hbase z hz hzt hzR
  change ε ∈ Ioc (0 : ℝ) δ at hε
  by_contra hnot
  obtain ⟨x, t, r, hy, hr, hfreq⟩ :=
    (not_mem_strongQuantitativeLimitStratum_iff S hi hf K hK Finf C hσ.1 hσ.2 k z).mp hnot
  have hslab : Icc (T - (Tm : ℝ) - η ^ 2) T ⊆ Iinf := hI.out hpast hTinf.1
  have hm : Tm < m1 := by
    change Tm < Tm + ⟨η ^ 2 / 2, by positivity⟩
    apply lt_add_of_pos_right
    exact_mod_cast half_pos (sq_pos_of_pos hη)
  have hbase1 : T - (m1 : ℝ) ∈ Iinf := by
    apply hslab
    change T - (Tm : ℝ) - η ^ 2 ≤ T - ((Tm : ℝ) + η ^ 2 / 2) ∧
      T - ((Tm : ℝ) + η ^ 2 / 2) ≤ T
    constructor <;> nlinarith only [sq_nonneg η, Tm.coe_nonneg]
  let htop : ∀ o, IsGreatest (domains o) T := fun o => match o with
    | none => hTinf | some i => hT i
  let poles : ∀ o, (full o).Slice ⟨T, (htop o).1⟩ := fun o => match o with
    | none => pinf | some i => pole i
  let centers : ∀ o, (full o).SpaceTime := fun o => ⟨⟨T, (htop o).1⟩, poles o⟩
  let y : ∀ o, (full o).SpaceTime := fun o => match o with
    | none => z | some i => ⟨t i, x i⟩
  have hconj : ConjugateFlowConvergesWithinOnCompacts C domains (fun _ => subset_rfl)
      (fullConjugate fun o => (full o).conjugateHeatKernelOfGreatest (htop o) (poles o)) ∅ := by
    intro a b hab
    rw [empty_inter]
    exact conjugateFlowConvergesWithin_of_tendsto
      (C.restrictTime (inter_subset_left : Iinf ∩ Icc a b ⊆ Iinf))
      (fun o => (full o).conjugateHeatKernelOfGreatest (htop o) (poles o)) (hconv a b hab).2
  have hcenters : C.PointConvergesWithin (fun o => (centers o).time)
      (fun o => (centers o).point) ∅ :=
    C.pointConvergesWithin_of_terminalKernel_converges htop poles hconj
  have hy' : C.PointConvergesWithin (fun o => (y o).time) (fun o => (y o).point) ∅ := hy
  have hadmit := (hconv (T - (Tm : ℝ) - η ^ 2) T hslab).1
  have hsourceBase : ∀ᶠ i in atTop, T - (m1 : ℝ) ∈ (D i).carrier := by
    apply hadmit.mono
    intro i hadm
    apply hadm
    change T - (Tm : ℝ) - η ^ 2 ≤ T - ((Tm : ℝ) + η ^ 2 / 2) ∧
      T - ((Tm : ℝ) + η ^ 2 / 2) ≤ T
    constructor <;> nlinarith only [sq_nonneg η, Tm.coe_nonneg]
  have hupper : ∀ᶠ i in atTop,
      ((y (some i)).time : ℝ) ≤ (centers (some i)).time + (0 : ℝ≥0) :=
    Eventually.of_forall fun i => by
      change (t i : ℝ) ≤ T + 0
      simpa only [add_zero] using (hT i).2 (t i).property
  have hmem := C.eventually_mem_parabolicNeighborhood_of_pointConverges_of_eventually_time_le
    (fun a b hab => by
      have hsub : Icc a b ⊆ Iinf := hab
      rw [sdiff_eq_empty.mpr hsub, measure_empty]) hI centers y
    hcenters hy' (lt_add_one A) hm hbase hbase1 hsourceBase hupper hz
  have hk1 : (k : ℤ) + 1 = (n : ℤ) + 3 - Δ := by omega
  have hkm : (k : ℤ) - 1 = (n : ℤ) + 1 - Δ := by omega
  have hbound : ∃ᶠ i in atTop,
      ENNReal.ofReal (δ * σ) ≤ curvatureRadius (S i) (x i) (t i) := by
    apply (hfreq.and_eventually (hadmit.and hmem)).mono
    rintro i ⟨hgood, hadm, hb, hzi⟩
    let a := min (T - τ₀) (T - (Tm : ℝ) - η ^ 2)
    have ha : a ∈ (D i).carrier := by
      by_cases hh : T - τ₀ ≤ T - (Tm : ℝ) - η ^ 2
      · simpa only [a, min_eq_left hh] using hanchor i
      · simpa only [a, min_eq_right (le_of_not_ge hh)] using
          hadm ⟨le_rfl, by nlinarith only [Tm.coe_nonneg, sq_nonneg η]⟩
    have hapast : a ≤ T - (m1 : ℝ) - (η / 2) ^ 2 := by
      have hh : a ≤ T - (Tm : ℝ) - η ^ 2 := min_le_right _ _
      change a ≤ T - ((Tm : ℝ) + η ^ 2 / 2) - (η / 2) ^ 2
      nlinarith only [hh, sq_nonneg η]
    have hri : r i ∈ Ioc (0 : ℝ) ((η / 2) / 2) := by
      refine ⟨hσ.1.trans (hr i).1, ?_⟩
      have hdη : δ ≤ η / 4 := min_le_right _ _
      linarith only [(hr i).2, hε.2, hdη]
    have hwindow : Icc (splittingStart (t i) ε (r i)) (t i) ⊆ (D i).carrier :=
      hgood.elim (fun hh => hh.1.time_domain) (fun hh => hh.1.time_domain)
    have hcases :
        IsStronglySplit (S i).base.metric (K i) (t i) ε (r i) (x i) ((n : ℤ) + 3 - Δ) ∨
        (IsScaleNormalizedAlmostStatic (S i) (K i) (t i) ε (r i) (x i) ∧
          IsStronglySplit (S i).base.metric (K i) (t i) ε (r i) (x i) ((n : ℤ) + 1 - Δ)) := by
      rcases hgood with ⟨_, hs⟩ | ⟨_, hs, hsplit⟩
      · exact Or.inl (by simpa only [hk1] using hs)
      · exact Or.inr ⟨hs, by simpa only [hkm] using hsplit⟩
    have hcurv := hreg (M i) (D i) (S i) (hi i) (hregular i) (hf i) (K i) (hK i)
      a T (hT i) ha (pole i) (min_le_left _ _) hapast (hN i) hb ⟨t i, x i⟩ hzi
      ε (r i) ⟨hε.1, hε.2.trans (min_le_left _ _)⟩ hri hwindow hcases
    apply le_trans (ENNReal.ofReal_le_ofReal ?_) hcurv
    exact mul_le_mul (min_le_left _ _) (hr i).1.le hσ.1.le hc.1.le
  exact (not_le_of_gt hzR) (ge_of_tendsto_of_frequently (hR z hzt t x hy) hbound)

end RicciFlow.Bamler.Structure
