/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedOriginalMovingPoleHeatSeed
import RicciFlow.VolumeDichotomy.ClosedOriginalAncientFixedSubsequenceCharts
import RicciFlow.VolumeDichotomy.ClosedLineCompactHeatSeed
import RicciFlow.VolumeDichotomy.ClosedPresentationSmoothBalls

/-! # One physical tail for the heat of finitely many whole-chart tests -/
noncomputable section
open Set Filter Function TopologicalSpace MeasureTheory DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Integral.Measure
open Bamler Bamler.MetricFlow Bamler.MetricFlowPair Bamler.MetricFlow.SmoothConvergence
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.SmoothKernel
open scoped Manifold ContDiff Topology ENNReal
universe u
namespace RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
attribute [local instance] borelOf
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]
  {h L : ℝ} {hh : 0 ≤ h} {Q : MetricFlowPair.{u} (Iic h)}
  (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) hh L Q)

private theorem extend_comp_surjective {A B Z : Type*} (u : A → B) (v : B → Z)
    (g : B → ℝ) (onto : Surjective u) (hu : Injective u) (hv : Injective v) :
    (v ∘ u).extend (g ∘ u) 0 = v.extend g 0 := by
  funext z
  by_cases hit : z ∈ range v
  · obtain ⟨y,rfl⟩ := hit
    obtain ⟨x,rfl⟩ := onto y
    exact ((hv.comp hu).extend_apply (g ∘ u) 0 x).trans (hv.extend_apply g 0 (u x)).symm
  · have miss : z ∉ range (v ∘ u) := fun ⟨x,hx⟩ => hit ⟨u x,hx⟩
    simp only [extend_apply' _ (0 : Z → ℝ) _ miss,extend_apply' _ (0 : Z → ℝ) _ hit]

/-- Fix finitely many original slice charts. A common tail works for every smooth
compact seed in each chart and all convergent sequences of later poles. The smooth
source tests are the zero extensions through the physical maps at the given time. -/
theorem original_heat_of_finite_whole_chart_seeds_on_one_tail (full : Q.times = Iic h)
    (conc : Q.flow.IsHConcentrated (Bamler.SmoothFlow.bamlerHn (Module.finrank ℝ E)))
    (σ : ℕ → ℕ) (hσ : StrictMono σ) {J : Type*} [Finite J]
    (K : J → ConvergenceChart (fun o => P.originalOpenPairs (o.map σ))
      (P.originalOpenComparison.reindex (Option.map σ)) ∅) :
    let R (o : Option ℕ) := P.originalOpenPairs (o.map σ)
    let C := P.originalOpenComparison.reindex (Option.map σ)
    ∃ off : ℕ, ∀ (θ : ℕ → ℕ), StrictMono θ →
      let row i := θ (i + off)
      ∀ j s (hs : s ∈ interior (K j).lim.times) (_ : Nonempty (K j).lim.Carrier)
        (g : (K j).lim.Carrier → ℝ), ContMDiff (𝓡 (K j).lim.dim) 𝓘(ℝ) ∞ g → HasCompactSupport g →
        let τ : (R none).times := ⟨s,(K j).lim.times_subset (interior_subset hs)⟩
        ∃ ψ : ℕ → N → ℝ, (∀ i, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ (ψ i)) ∧
          (∀ i, ∃ hi : s ∈ ((K j).chart (row i)).times,
            let b (y : (K j).lim.Carrier) :=
              (((K j).chart (row i)).slice ⟨s,hi⟩ ((K j).toCarrier (row i) y)).val
            ψ i = b.extend g 0) ∧
          ∀ (x : (R none).flow.SpaceTime) (xs : ∀ i, (R (some i)).flow.SpaceTime) (S : Set ℝ),
            C.PointConvergesWithin (fun o => (extend x xs o).time)
              (fun o => (extend x xs o).point) S → ∀ bt : s < (x.time : ℝ),
              Tendsto (fun i => ∫ z, ψ i z ∂conjugateKernelMeasure (P.metric (σ (row i)))
                (P.originalKernel (σ (row i))) (xs (row i)).time (xs (row i)).point.val s) atTop
                (𝓝 (∫ z, ((K j).lim.slice ⟨s,interior_subset hs⟩).extend g 0 z
                  ∂(R none).flow.kernel τ x.time bt.le x.point)) := by
  classical
  intro R C
  obtain ⟨off,compare⟩ := P.original_strict_past_comparisons_on_fixed_subsequence full conc σ hσ K
  refine ⟨off,?_⟩
  intro θ hθ row j s hs ne g sm compact τ
  let p : (⊤ : Opens (K j).lim.Carrier) := ⟨ne.some,trivial⟩
  obtain ⟨c,whole,seq,maps⟩ := compare θ hθ j s hs ⊤ p
  let u := (Subtype.val : c.domain → (K j).lim.Carrier)
  have all (z : (K j).lim.Carrier) : z ∈ c.domain := by rw [whole]; trivial
  have onto : Surjective u := fun y => ⟨⟨y,all y⟩,rfl⟩
  have closed : IsClosed (c.domain : Set (K j).lim.Carrier) := by rw [whole]; exact isClosed_univ
  have sg : ContMDiff (𝓡 (K j).lim.dim) 𝓘(ℝ) ∞ (g ∘ u) := sm.comp contMDiff_subtype_val
  have cg : HasCompactSupport (g ∘ u) := compact.comp_isClosedEmbedding
    closed.isClosedEmbedding_subtypeVal
  let ψ (i : ℕ) := (c.embed i).extend (g ∘ u) 0
  refine ⟨ψ,fun i => closedLine_compact_chart_seed_smooth _ (c.localDiffeo i) (c.injective i) sg cg,
    ?_,?_⟩
  · intro i
    obtain ⟨hi,map⟩ := maps i
    refine ⟨hi,?_⟩
    intro b
    have eqn : c.embed i = b ∘ u := funext map
    have inj : Injective b := by
      intro x y hit
      obtain ⟨a,rfl⟩ := onto x
      obtain ⟨a',rfl⟩ := onto y
      exact congrArg u (c.injective i ((map a).trans (hit.trans (map a').symm)))
    change (c.embed i).extend (g ∘ u) 0 = b.extend g 0
    rw [eqn]
    exact extend_comp_surjective u b g onto Subtype.val_injective inj
  · intro x xs S conv bt
    have strict : StrictMono row := hθ.comp fun _ _ lt => Nat.add_lt_add_right lt off
    have hseq : c.seq = σ ∘ row := seq
    have lim := P.original_strict_past_heat_of_compact_seed_on_prescribed_comparison
      full conc σ hσ (K j) row strict s hs p.val c hseq maps x xs S conv bt (g ∘ u) sg.continuous cg
    let v := (K j).lim.slice ⟨s,interior_subset hs⟩
    have ext := extend_comp_surjective u v g onto Subtype.val_injective
      ((K j).lim.injective_slice _)
    change Tendsto (fun i => ∫ z, ψ i z ∂conjugateKernelMeasure (P.metric (c.seq i))
      (P.originalKernel (c.seq i)) (xs (row i)).time (xs (row i)).point.val s) atTop
      (𝓝 (∫ z, (v ∘ u).extend (g ∘ u) 0 z ∂(R none).flow.kernel τ x.time bt.le x.point)) at lim
    rw [ext] at lim
    apply lim.congr'
    exact Filter.Eventually.of_forall fun i => congrArg
      (fun k => ∫ z, ψ i z ∂conjugateKernelMeasure (P.metric k) (P.originalKernel k)
        (xs (row i)).time (xs (row i)).point.val s) (congrFun hseq i)

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
