/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedOriginalGaussianAtComparedPoint

/-! # Gaussian height marginals on the original atlas without a supplied spatial comparison -/
noncomputable section
open Set Filter Function TopologicalSpace MeasureTheory DifferentialGeometry
open Bamler Bamler.MetricFlow Bamler.MetricFlowPair Bamler.MetricFlow.SmoothConvergence
open Bamler.SmoothFlow DifferentialGeometry.PDE.RicciFlow RicciFlow.Bamler.Structure
open RicciFlow.Bamler.Entropy RicciFlow.Geometry
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.SmoothKernel
open scoped Manifold ContDiff Topology ENNReal
universe u
namespace RicciFlow.VolumeDichotomy
attribute [local instance] borelOf
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]

private theorem locally_uniform_on_selected_rows {A : Type*} [TopologicalSpace A]
    {f : ℕ → A → ℝ} {v : A → ℝ} (h : TendstoLocallyUniformly f v atTop)
    {κ : ℕ → ℕ} (late : Tendsto κ atTop atTop) :
    TendstoLocallyUniformly (fun i => f (κ i)) v atTop := by
  intro u hu x
  obtain ⟨W,hW,hf⟩ := h u hu x
  exact ⟨W,hW,late.eventually hf⟩

/-- The smooth regular charts themselves give the comparison needed to
identify the actual earlier height law. Both times retain the original
extraction and the same signed splitting coordinates. -/
theorem closedStrongLine_gaussian_law_on_original_charts
    {h L : ℝ} (hh : 0 ≤ h) (g : ℕ → ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) N)
    (hg : ∀ n, IsRicciFlowOn (g n) (closedPoleSlab n h hh).carrier) (p : ℕ → N)
    {δ : ℕ → ℝ} (hlim : Tendsto δ atTop (𝓝 0)) (y : ℕ → Fin 1 → ℝ → N → ℝ) :
    let H n := heatKernelOverOfLocallySmooth (g n) ordConnected_Icc (hg n).locallySmooth
    (∀ᶠ n in atTop, IsStrongSplittingMap (g n) (H n) h
      (closedStrongLineAdmissibleDefect δ n) 1 (p n) (y n)) →
    ∀ hN : ∀ᶠ n in atTop, L ≤ pointedNashEntropy (g n) (H n) (h-1) h (p n),
    ∀ X : AncientPoleLimit hh (bamlerHn (Module.finrank ℝ E))
      (fun n => closedPoleHeatPair hh n (g n) (hg n) (p n)),
    let P := X.closedNoncollapsedPresentation hh g hg p L hN
    ∀ (σ : ℕ → ℕ) (_ : StrictMono σ),
    let S o := P.originalOpenPairs (Option.map σ o)
    let maps := P.originalOpenComparison.reindex (Option.map σ)
    ∀ {ι : Type*} (K : ι → ConvergenceChart S maps ∅) (B : ConvergenceChart S maps ∅)
      (s : (S none).times) (hs : ∀ j, s.val ∈ interior (K j).lim.times)
      (t : B.lim.times) (_ht : t.val ∈ interior B.lim.times) (hst : s.val < t.val)
      (q : B.lim.Carrier),
    let Q := S none
    let e j := (K j).lim.slice ⟨s.val,interior_subset (hs j)⟩
    let b := B.lim.toSpaceTime (q,t)
    let μ := Q.flow.kernel s b.time hst.le b.point
    μ (⋃ j, range (e j)) = 1 →
    ∀ (w : Q.flow.Slice s → ℝ) (v : B.lim.Carrier → ℝ)
      (row : ∀ j, ℕ → (K j).lim.Carrier → N) (laterMap : ℕ → B.lim.Carrier → N),
      (∀ j, ∀ᶠ i in atTop, ∃ h : s.val ∈ ((K j).chart i).times, ∀ z,
        row j i z = (((K j).chart i).slice ⟨s.val,h⟩ ((K j).toCarrier i z)).val) →
      (∀ j, Continuous (w ∘ e j)) →
      (∀ j, TendstoLocallyUniformly (fun i => y (X.seq (σ i)) 0 s.val ∘ row j i)
        (w ∘ e j) atTop) → Continuous v →
      (∀ᶠ i in atTop, ∃ h : t.val ∈ (B.chart i).times, ∀ z,
        laterMap i z = ((B.chart i).slice ⟨t.val,h⟩ (B.toCarrier i z)).val) →
      TendstoLocallyUniformly (fun i => y (X.seq (σ i)) 0 t.val ∘ laterMap i) v atTop →
      μ.map w = ProbabilityTheory.gaussianReal (v q) (2 * Real.toNNReal (t.val-s.val)) := by
  classical
  intro H split hN X P σ hσ S maps ι K B s hs t ht hst q Q e b μ cover w v row laterMap
    actual cw earlier cv lateActual later
  have conc := (X.bounds _ Subset.rfl).concentrated
  obtain ⟨o,compare⟩ := P.original_strict_past_comparisons_on_fixed_subsequence X.allTimes
    conc σ hσ (fun _ : Unit => B)
  obtain ⟨c,_,seq,emb⟩ := compare id strictMono_id () t.val ht ⊤ ⟨q,mem_univ _⟩
  let κ (i : ℕ) := i+o
  have strict : StrictMono κ := strictMono_id.add_const o
  let K' j := ((K j).comp strict).ofMapMap (P := P.originalOpenPairs)
    (C := P.originalOpenComparison) (σ := σ) (ns := κ)
  let B' := (B.comp strict).ofMapMap (P := P.originalOpenPairs)
    (C := P.originalOpenComparison) (σ := σ) (ns := κ)
  apply closedStrongLine_gaussian_law_at_compared_regular_point hh g hg p hlim y split hN X
    (σ ∘ κ) (hσ.comp strict) K' B' s hs t ht hst q cover w v (fun j i => row j (κ i))
    (fun j => strict.tendsto_atTop.eventually (actual j)) cw
    (fun j => locally_uniform_on_selected_rows (earlier j) strict.tendsto_atTop)
    cv c seq emb
  have h := (locally_uniform_on_selected_rows later strict.tendsto_atTop).comp
    (Subtype.val : c.domain → B.lim.Carrier) continuous_subtype_val
  intro u hu z
  obtain ⟨V,hV,good⟩ := h u hu z
  refine ⟨V,hV,?_⟩
  filter_upwards [good, strict.tendsto_atTop.eventually lateActual] with i hi hm a ha
  obtain ⟨_,hm⟩ := hm
  obtain ⟨_,he⟩ := emb i
  have same : c.embed i a = laterMap (κ i) a.val := (he a).trans (hm a.val).symm
  change (v a.val,y (X.seq (σ (κ i))) 0 t.val (c.embed i a)) ∈ u
  rw [same]
  exact hi a ha

end RicciFlow.VolumeDichotomy
