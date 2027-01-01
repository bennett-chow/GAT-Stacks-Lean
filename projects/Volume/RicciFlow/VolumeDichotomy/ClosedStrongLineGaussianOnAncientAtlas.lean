/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedOriginalGaussianOnGivenCharts
import RicciFlow.VolumeDichotomy.ClosedStrongLineAncientCaloricField
import RicciFlow.VolumeDichotomy.ClosedOriginalAllPoleAtlasMass

/-! # A single signed height with the Gaussian transition law on the original atlas -/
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

/-- Value convergence of one physical signed coordinate on the prescribed bands
determines its transition law at every covered earlier slice and regular later pole. -/
theorem closedStrongLine_gaussian_for_convergent_signed_height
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
    ∀ (σ : ℕ → ℕ) (_ : StrictMono σ) (ι : Type*) [Countable ι],
    let S o := P.originalOpenPairs (Option.map σ o)
    ∀ K : ι → ConvergenceChart S (P.originalOpenComparison.reindex (Option.map σ)) ∅,
    let Q := S none
    let A := (i : ι) × OriginalChartTimeWindow (K i).lim h
    let D (k : A) := Ioo (k.2.left : ℝ) (k.2.right : ℝ) ×ˢ (univ : Set (K k.1).lim.Carrier)
    ∀ (τ : ℕ → ℕ) (_ : StrictMono τ) (u : Q.flow.SpaceTime → ℝ)
      (v : ∀ k : A, ℝ × (K k.1).lim.Carrier → ℝ),
      (∀ k, ContinuousOn (v k) (D k) ∧
        TendstoLocallyUniformlyOn (fun i => pullFun ((K k.1).chart (τ i))
          ((K k.1).toCarrier (τ i)) (fun z => y (X.seq (σ (τ i))) 0 z.time z.point.val))
          (v k) atTop (D k) ∧
        ∀ p : (K k.1).lim.Carrier × (K k.1).lim.times, ((p.2 : ℝ),p.1) ∈ D k →
          u ((K k.1).lim.toSpaceTime p) = v k (p.2,p.1)) →
      ∀ b : ι, ∀ (t : (K b).lim.times),
      t.val ∈ interior (K b).lim.times → ∀ (p₀ : (K b).lim.Carrier) (s : Q.times)
        (hst : s.val < t.val), let z := (K b).lim.toSpaceTime (p₀,t)
      let μ := Q.flow.kernel s z.time hst.le z.point
      let U := ⋃ j : {i // s.val ∈ interior (K i).lim.times},
        range ((K j.val).lim.slice ⟨s.val,interior_subset j.property⟩)
      μ U = 1 → μ.map (fun a => u ⟨s,a⟩) = ProbabilityTheory.gaussianReal (u z)
        (2 * Real.toNNReal (t.val-s.val)) := by
  classical
  intro H split hN X P σ hσ ι _ S K Q A D τ hτ u v bands
  let B j := ((K j).comp hτ).ofMapMap (P := P.originalOpenPairs)
    (C := P.originalOpenComparison) (σ := σ) (ns := τ)
  let row (j : ι) (r : ℝ) (i : ℕ) (a : (K j).lim.Carrier) :=
    if hr : r ∈ ((K j).chart (τ i)).times then
      (((K j).chart (τ i)).slice ⟨r,hr⟩ ((K j).toCarrier (τ i) a)).val else p (X.seq (σ (τ i)))
  have actual (j : ι) {r : ℝ} (hr : r ∈ (K j).lim.times) :
      ∀ᶠ i in atTop, ∃ h : r ∈ ((K j).chart (τ i)).times, ∀ a,
        row j r i a = (((K j).chart (τ i)).slice ⟨r,h⟩ ((K j).toCarrier (τ i) a)).val := by
    filter_upwards [hτ.tendsto_atTop.eventually (K j).eventually_embedding] with i hi
    exact ⟨hi.1 hr,fun _ => dite_eq_left (hi.1 hr)⟩
  have values (j : ι) (r : ℝ) (hr : r ∈ interior (K j).lim.times) :
      let w (x : (K j).lim.Carrier) := u ((K j).lim.toSpaceTime (x,⟨r,interior_subset hr⟩))
      Continuous w ∧ TendstoLocallyUniformly (fun i => y (X.seq (σ (τ i))) 0 r ∘ row j r i)
        w atTop := by
    intro w
    cases isEmpty_or_nonempty (K j).lim.Carrier with
    | inl empty =>
      let : IsEmpty (K j).lim.Carrier := empty
      exact ⟨continuous_of_const (fun x => isEmptyElim x),fun _ _ x => isEmptyElim x⟩
    | inr occupied =>
      obtain ⟨band,inside⟩ := exists_originalChartTimeWindow (K j).lim occupied.some hr
        ((K j).lim.times_subset (interior_subset hr)).1
      let k : (l : ι) × OriginalChartTimeWindow (K l).lim h := ⟨j,band⟩
      have eqn : w = fun z => v k (r,z) := funext fun z =>
        (bands k).2.2 (z,⟨r,interior_subset hr⟩) ⟨inside,mem_univ _⟩
      rw [eqn]
      let take (z : (K j).lim.Carrier) := (r,z)
      have hc : Continuous take := continuous_const.prodMk continuous_id
      have within : MapsTo take univ
          (Ioo (band.left : ℝ) (band.right : ℝ) ×ˢ (univ : Set (K j).lim.Carrier)) :=
        fun _ _ => ⟨inside,mem_univ _⟩
      refine ⟨continuousOn_univ.mp ((bands k).1.comp hc.continuousOn within),?_⟩
      have conv := tendstoLocallyUniformlyOn_univ.mp
        ((bands k).2.1.comp take within hc.continuousOn)
      intro V hV z
      obtain ⟨W,hW,hw⟩ := conv V hV z
      refine ⟨W,hW,?_⟩
      filter_upwards [hw,actual j (interior_subset hr)] with i hi hit z' hz'
      obtain ⟨mem,hm⟩ := hit
      simpa only [take,k,SmoothConvergence.pullFun,Function.comp_apply,dite_eq_left mem,
        RegularChart.toSpaceTime_time,RegularChart.toSpaceTime_point,hm] using hi z' hz'
  intro b t ht p₀ s hst z μ U cover
  let I := {i : ι // s.val ∈ interior (K i).lim.times}
  exact closedStrongLine_gaussian_law_on_original_charts hh g hg p hlim y split hN X
    (σ ∘ τ) (hσ.comp hτ) (fun i : I => B i.val) (B b) s (fun i => i.property) t ht hst p₀
    cover (fun a => u ⟨s,a⟩) (fun a => u ((K b).lim.toSpaceTime (a,t)))
    (fun i => row i.val s.val) (row b t.val) (fun i => actual _ (interior_subset i.property))
    (fun i => (values i.val _ i.property).1) (fun i => (values i.val _ i.property).2)
    (values b _ ht).1 (actual b t.property) (values b _ ht).2

/-- For any prescribed strong splitting coordinates and any countable ancient
chart atlas, a single height works at all chart poles and all earlier times
covered up to null sets for the specified transition row. -/
theorem closedStrongLine_gaussian_height_on_ancient_atlas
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
    ∀ (σ : ℕ → ℕ) (_ : StrictMono σ) (ι : Type*) [Countable ι],
    let S o := P.originalOpenPairs (Option.map σ o)
    ∀ K : ι → ConvergenceChart S (P.originalOpenComparison.reindex (Option.map σ)) ∅,
    let Q := S none
    ∃ u : Q.flow.SpaceTime → ℝ, ∀ b : ι, ∀ (t : (K b).lim.times),
      t.val ∈ interior (K b).lim.times → ∀ (p₀ : (K b).lim.Carrier) (s : Q.times)
        (hst : s.val < t.val), let z := (K b).lim.toSpaceTime (p₀,t)
      let μ := Q.flow.kernel s z.time hst.le z.point
      let U := ⋃ j : {i // s.val ∈ interior (K i).lim.times},
        range ((K j.val).lim.slice ⟨s.val,interior_subset j.property⟩)
      μ U = 1 → μ.map (fun a => u ⟨s,a⟩) = ProbabilityTheory.gaussianReal (u z)
        (2 * Real.toNNReal (t.val-s.val)) := by
  classical
  intro H split hN X P σ hσ ι _ S K Q
  obtain ⟨τ,u,v,hτ,_,bands⟩ := closedStrongLine_common_caloric_on_original_ancient_atlas
    hh g hg p hlim y split hN X σ hσ ι K
  exact ⟨u,closedStrongLine_gaussian_for_convergent_signed_height hh g hg p hlim y split hN
    X σ hσ ι K τ hτ u v (fun k => ⟨(bands k).1.continuousOn,(bands k).2.1,
      (bands k).2.2.2.1⟩)⟩

end RicciFlow.VolumeDichotomy
