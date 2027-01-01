/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.SolitonTranslatedWeakMarking
import RicciFlow.Bamler.MetricFlow.CorrespondenceMassCompactness
import RicciFlow.MeasureTheory.GromovWassersteinOne.SequenceEmbedding
import RicciFlow.MeasureTheory.GromovWassersteinOne.Basic

/-! # Isometric realization of visible physical labels across different slice times -/
noncomputable section
open Set Filter Metric MeasureTheory ProbabilityMeasure TopologicalSpace
open scoped Topology ENNReal
universe u v
namespace BryantBlueprint.SteadyTranslation

/-- Vanishing measured ambient costs and mass in all small balls distinguish the
physical labels, even when the slices occur at different times and no single
correspondence ambient was prescribed. The limiting isometry is chosen for the
entire separable model at once. -/
theorem isometric_marking_of_vanishing_cost {P : Type v} [MetricSpace P] [SeparableSpace P]
    {Y : Type u} [MetricSpace Y] [CompleteSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    (X : ℕ → Type u) [∀ n, MetricSpace (X n)] [∀ n, MeasurableSpace (X n)]
    [∀ n, BorelSpace (X n)] (ν : ProbabilityMeasure Y) (μ : ∀ n, ProbabilityMeasure (X n))
    (e : ∀ n, CommonEmbedding (X n) Y)
    (hcost : Tendsto (fun n => (e n).cost (μ n) ν) atTop (𝓝 0))
    (z : ∀ n, P → X n)
    (hm : ∀ p, ∀ r : ℝ, 0 < r → r ≤ 1 → ∃ m : ℝ≥0∞, 0 < m ∧
      ∀ᶠ n in atTop, m ≤ (μ n).toMeasure (ball (z n p) r))
    (hd : ∀ p q, Tendsto (fun n => dist (z n p) (z n q)) atTop (𝓝 (dist p q))) :
    ∃ j : P → Y, Isometry j := by
  obtain ⟨Z,mZ,cZ,sZ,i,hi,hcomm⟩ := exists_complete_separable_sequential_amalgam
    (fun n => (e n).Space) (fun _ => Y) (fun n => (e n).right) (fun n => (e (n+1)).right)
    (fun n => (e n).isometry_right) (fun n => (e (n+1)).isometry_right)
  let : MeasurableSpace Z := borel Z
  let : BorelSpace Z := ⟨rfl⟩
  let A : Y → Z := i 0 ∘ (e 0).right
  let B := fun n => i n ∘ (e n).left
  have hA : Isometry A := (hi 0).comp (e 0).isometry_right
  have hB (n : ℕ) : Isometry (B n) := (hi n).comp (e n).isometry_left
  have hright (n : ℕ) : i n ∘ (e n).right = A := by
    induction n with
    | zero => rfl
    | succ n ih => exact (hcomm n).symm.trans ih
  have hc : Tendsto (fun n => wassersteinOnePrimal ((μ n).map (B n)) (ν.map A)) atTop (𝓝 0) := by
    apply hcost.congr
    intro n
    have hb := ProbabilityMeasure.map_map (μ n) (hi n).continuous.measurable
      (e n).isometry_left.continuous.measurable
    have ha := ProbabilityMeasure.map_map ν (hi n).continuous.measurable
      (e n).isometry_right.continuous.measurable
    rw [hright n] at ha
    change _ = wassersteinOnePrimal ((μ n).map (i n ∘ (e n).left)) (ν.map A)
    rw [← hb,← ha,wassersteinOnePrimal_map_eq _ _ (hi n)]
    rfl
  have hcar : ((ν.map A : ProbabilityMeasure Z) : Measure Z) (range A)ᶜ = 0 := by
    rw [map_apply' _ hA.continuous.measurable.aemeasurable
      hA.isClosedEmbedding.isClosed_range.measurableSet.compl,preimage_compl,preimage_range,
      compl_univ,measure_empty]
  let F := fun n p => B n (z n p)
  have hsub (p : P) (κ : ℕ → ℕ) (hκ : StrictMono κ) :
      ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∃ y, Tendsto (fun n => F (κ (σ n)) p) atTop (𝓝 (A y)) := by
    obtain ⟨σ,hσ,y,⟨q,rfl⟩,hy⟩ := exists_subseq_tendsto_of_measure_ball_of_isComplete
      (hc.comp hκ.tendsto_atTop) (z := fun n => F (κ n) p) (r₀ := 1) one_pos (fun r hr hr₁ => by
        obtain ⟨m,hmp,hmass⟩ := hm p r hr hr₁
        refine ⟨m,hmp,?_⟩
        filter_upwards [hκ.tendsto_atTop.eventually hmass] with n hn
        change m ≤ ((μ (κ n)).map (B (κ n))).toMeasure (ball (B (κ n) (z (κ n) p)) r)
        rw [ProbabilityMeasure.toMeasure_map, Measure.map_apply (hB _).continuous.measurable
          measurableSet_ball, (hB _).preimage_ball]
        exact hn) hA.isUniformInducing.isComplete_range hcar
    exact ⟨σ,hσ,q,hy⟩
  have hd' (p q : P) : Tendsto (fun n => dist (F n p) (F n q)) atTop (𝓝 (dist p q)) := by
    simpa only [F,(hB _).dist_eq] using hd p q
  obtain ⟨σ,hσ,j,hj,_,_⟩ := exists_locally_isometric_weak_marking A hA F hsub
    (fun p => ⟨1,one_pos,fun a _ b _ => hd' a b⟩)
  refine ⟨j,Isometry.of_dist_eq fun p q => ?_⟩
  exact (hA.dist_eq _ _).symm.trans
    (tendsto_nhds_unique ((hj p).dist (hj q)) ((hd' p q).comp hσ.tendsto_atTop))

end BryantBlueprint.SteadyTranslation
