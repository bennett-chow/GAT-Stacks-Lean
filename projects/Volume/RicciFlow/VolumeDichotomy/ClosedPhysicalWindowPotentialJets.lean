/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedTangentScalarSelfsimilarityPhysical
import RicciFlow.VolumeDichotomy.ClosedPresentationSmoothBalls
import RicciFlow.VolumeDichotomy.ClosedOriginalWindowCompactMass
import RicciFlow.VolumeDichotomy.ClosedOriginalWindowPositiveSmoothDensity
import RicciFlow.VolumeDichotomy.ClosedRegularDensitySliceJets

/-! # The metric and log-density jets on one family of prescribed physical maps -/
noncomputable section
open Set Filter Function TopologicalSpace DifferentialGeometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.PDE.RicciFlow.Entropy
open Bamler Bamler.MetricFlow Bamler.MetricFlowPair Bamler.MetricFlow.SmoothConvergence
open RicciFlow.Analysis.Heat.SmoothKernel RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open DifferentialGeometry.Tensor.Coordinates DifferentialGeometry.Geometry.Operator
open scoped Manifold ContDiff Topology
universe u
namespace RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]
  {L : ℝ} {Q : MetricFlowPair.{u} (Iic (0 : ℝ))}
  (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) (le_refl 0) L Q)

open Classical in
/-- After one shift of the prescribed rows, the actual physical slice maps pull
back the metric and the kernel potential with convergence of all spatial jets.
The shift precedes the choice of the seed and of the coordinate center. -/
theorem original_window_slice_metric_and_potential_jets {a b : ℝ} (hb : b ≤ 0)
    (htimes : ∀ o, (restrictFamily P.poleRows (Ioo a b) o).times = Ioo a b)
    (σ : ℕ → ℕ) (hσ : StrictMono σ)
    (K : ConvergenceChart (fun o => restrictFamily P.poleRows (Ioo a b) (o.map σ))
      ((restrictCorrespondence (P := P.poleRows) P.comparison (Ioo a b)).reindex
        (Option.map σ)) ∅)
    (V : Opens K.lim.Carrier) [SigmaCompactSpace V] [Nonempty V] {t : ℝ}
    (ht : t ∈ interior K.lim.times) :
    let R := restrictFamily P.poleRows (Ioo a b) none
    let hI : R.times.OrdConnected := (htimes none).symm ▸ ordConnected_Ioo
    let v := pullFun K.lim id (nonterminalDensity hI R.conjugate)
    let m := (K.lim.metric t).restrictOpen V
    let c := (Module.finrank ℝ E : ℝ)/2 * Real.log (4*Real.pi*(0-t))
    let f (y : V) := -Real.log (v (t,y.val)) - c
    ∃ o : ℕ, ∃ admit : ∀ i : ℕ, t ∈ (K.chart (i+o)).times,
      let e (i : ℕ) (y : V) : N :=
        ((K.chart (i+o)).slice ⟨t,admit i⟩ (K.toCarrier (i+o) y.val)).val
      let F i := kernelPotential (P.metric (σ (i+o))) (P.originalKernel (σ (i+o)))
        t 0 (P.pole (σ (i+o)))
      ∃ hd : ∀ i, IsLocalDiffeomorph (𝓡 K.lim.dim) 𝓘(ℝ, E) ∞ (e i),
        (∀ i, Injective (e i)) ∧
        MetricCInfConvergenceOnCompacts
          (fun i => localPullMetric (P.metric (σ (i+o)) t) (e i) (hd i)) m m ∧
        ContMDiff (𝓡 K.lim.dim) 𝓘(ℝ) ∞ f ∧
        (∀ᶠ i in atTop, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ (F i)) ∧
        ∀ x : V, MapCInfConvergenceOnCompacts (extChartAt (𝓡 K.lim.dim) x).target
          (fun i => scalarOnE (I := 𝓡 K.lim.dim) x (F i ∘ e i))
          (scalarOnE (I := 𝓡 K.lim.dim) x f) := by
  intro R hI v m c f
  have positive := P.original_window_actual_density_positive_smooth hb htimes σ hσ K
  have jets := P.original_window_actual_density_smooth_converges hb htimes σ hσ K
  let k (i : ℕ) (z : ℝ × K.lim.Carrier) :=
    if ht : z.1 ∈ (K.chart i).times then P.sliceKernelDensity z.1 (σ i)
      (((K.chart i).slice ⟨z.1, ht⟩ (K.toCarrier i z.2)).val) else 0
  obtain ⟨o, ho⟩ := eventually_atTop.mp (P.original_window_physical_pullback_metric
    hb htimes σ hσ K)
  let s (i : ℕ) := i + o
  have hs : StrictMono s := fun _ _ hh => Nat.add_lt_add_right hh o
  let row (i : ℕ) := (ho (s i) (Nat.le_add_left o i)).choose_spec t (interior_subset ht)
  let e (i : ℕ) (y : V) : N :=
    ((K.chart (s i)).slice ⟨t, (row i).choose⟩ (K.toCarrier (s i) y.val)).val
  let hd (i : ℕ) := ((row i).choose_spec V).choose
  have metric : MetricCInfConvergenceOnCompacts
      (fun i => localPullMetric (P.metric (σ (s i)) t) (e i) (hd i)) m m := by
    intro C hC j η hη
    apply eventually_atTop.mp
    have ht' : Icc t t ⊆ K.lim.times := by
      simpa only [Icc_self, singleton_subset_iff] using interior_subset ht
    have bnd := K.metric_tendsto (Subtype.val '' C) (hC.image continuous_subtype_val) t t ht' j η hη
    filter_upwards [hs.tendsto_atTop.eventually bnd] with i hi
    rw [((row i).choose_spec V).choose_spec.2, metricDerivNormSupOn_restrictOpen]
    obtain ⟨_, hsmall⟩ := hi
    exact hsmall t ⟨le_rfl, le_rfl⟩
  have hgap := ((htimes none).le (K.lim.times_subset (interior_subset ht))).2.trans_le hb
  have hsmooth : ContMDiff (𝓡 K.lim.dim) 𝓘(ℝ) ∞ (fun y : V => v (t,y.val)) :=
    contMDiffOn_univ.mp (positive.1.1.comp
      (contMDiff_const.prodMk contMDiff_subtype_val).contMDiffOn (fun _ _ => ht))
  have hval (i : ℕ) :
      (fun y : V => k (s i) (t,y.val)) = P.sliceKernelDensity t (σ (s i)) ∘ e i := by
    funext y
    exact dite_eq_left (row i).choose
  refine ⟨o,fun i => (row i).choose,hd,fun i => ((row i).choose_spec V).choose_spec.1,
    metric,(fun y => (((Real.contDiffAt_log.mpr (positive.1.2 (t,y.val) ht).ne').comp_contMDiffAt
      (f := fun z : V => v (t,z.val)) (x := y) (hsmooth y)).neg.sub contMDiffAt_const)),?_,?_⟩
  · have deep := (tendsto_natCast_atTop_atTop (R := ℝ)).comp
      (P.depth_tendsto.comp (hσ.comp hs).tendsto_atTop)
    filter_upwards [deep.eventually_ge_atTop (-t)] with i hi
    apply kernelPotential_contMDiff (P.originalKernel_on_slab _) _ hgap le_rfl
    change -t ≤ (P.depth (σ (s i)) : ℝ) at hi
    linarith only [hi]
  · intro x
    let I := 𝓡 K.lim.dim
    let U := (extChartAt I x).target
    let a i := scalarOnE (I := I) x (fun y : V => k (s i) (t,y.val))
    let b := scalarOnE (I := I) x (fun y : V => v (t,y.val))
    have slice := closedRegular_density_slice_jets V isOpen_interior k v jets
      (positive.2.mono fun _ hi => hi.1) positive.1.1 ht x
    have reg : ∀ᶠ i in atTop, ContDiffOn ℝ ∞ (a i) U ∧ MapsTo (a i) U (Ioi 0) := by
      filter_upwards [hs.tendsto_atTop.eventually positive.2] with i hi
      have hk : ContMDiff I 𝓘(ℝ) ∞ (fun y : V => k (s i) (t,y.val)) :=
        hi.1.comp_contMDiff (f := fun y : V => (t,y.val))
          (contMDiff_const.prodMk contMDiff_subtype_val) (fun _ => ht)
      exact ⟨scalarOnE_contDiffOn x hk,fun y _ => hi.2 _ ht⟩
    have pot := closedKernelPotential_slice_coordinate_jets (isOpen_extChartAt_target x)
      (slice.comp_subseq hs) reg (scalarOnE_contDiffOn x hsmooth)
      (fun y _ => positive.1.2 _ ht) c
    change MapCInfConvergenceOnCompacts U (fun i y =>
      -Real.log (scalarOnE (I := I) x (P.sliceKernelDensity t (σ (s i)) ∘ e i) y) - c)
      (fun y => -Real.log (b y) - c)
    simpa only [hval] using pot

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
