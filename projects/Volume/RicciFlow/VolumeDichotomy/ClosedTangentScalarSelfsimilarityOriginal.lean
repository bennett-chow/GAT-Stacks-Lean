/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedTangentScalarSelfsimilarityPhysical
import RicciFlow.VolumeDichotomy.ClosedOriginalWindowCompactMass
import RicciFlow.VolumeDichotomy.ClosedOriginalWindowPositiveSmoothDensity
import RicciFlow.VolumeDichotomy.ClosedRegularDensitySliceJets

/-! # Actual scalar-bracket convergence on the original comparison atlas

The density and metric jets and the pullback maps come from one specified
original member. No new chart, kernel, measure comparison or scalar bracket
convergence assumption is introduced.
-/
noncomputable section
open Set Filter Function TopologicalSpace DifferentialGeometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.PDE.RicciFlow.Entropy
open Bamler Bamler.MetricFlow Bamler.MetricFlowPair Bamler.MetricFlow.SmoothConvergence
open RicciFlow.Analysis.Heat.SmoothKernel RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open DifferentialGeometry.Geometry.Operator
open scoped Manifold ContDiff Topology
universe u
namespace RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]
  {L : ℝ} {Q : MetricFlowPair.{u} (Iic (0 : ℝ))}
  (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) (le_refl 0) L Q)

open Classical in
/-- The actual Perelman scalar brackets converge on the prescribed original
chart to the bracket of that chart's metric and distinguished density.
The dimension normalization remains the original source dimension. -/
theorem original_window_scalar_bracket_tendsto {a b : ℝ} (hb : b ≤ 0)
    (htimes : ∀ o, (restrictFamily P.poleRows (Ioo a b) o).times = Ioo a b)
    (σ : ℕ → ℕ) (hσ : StrictMono σ)
    (K : ConvergenceChart (fun o => restrictFamily P.poleRows (Ioo a b) (o.map σ))
      ((restrictCorrespondence (P := P.poleRows) P.comparison (Ioo a b)).reindex
        (Option.map σ)) ∅)
    (V : Opens K.lim.Carrier) [SigmaCompactSpace V] {t : ℝ}
    (ht : t ∈ interior K.lim.times) (x : V) :
    let R := restrictFamily P.poleRows (Ioo a b) none
    let hI : R.times.OrdConnected := (htimes none).symm ▸ ordConnected_Ioo
    let v := pullFun K.lim id (nonterminalDensity hI R.conjugate)
    let H i := heatKernelOverOfLocallySmooth (P.metric i) ordConnected_Icc
      (P.ricciFlow i).locallySmooth
    let m := (K.lim.metric t).restrictOpen V
    let f (y : V) := -Real.log (v (t,y.val)) -
      (Module.finrank ℝ E : ℝ) / 2 * Real.log (4*Real.pi*(0-t))
    Tendsto (fun i => pullFun (K.chart i) (K.toCarrier i)
      (fun z => perelmanDifferentialBracket (P.metric (σ i) z.time) (0-z.time)
        (kernelPotential (P.metric (σ i)) (H (σ i)) z.time 0 (P.pole (σ i)))
        z.point.val) (t,x.val)) atTop (𝓝 (perelmanDifferentialBracket m (0-t) f x)) := by
  classical
  intro R hI v H m f
  let : Nonempty V := ⟨x⟩
  have positive := P.original_window_actual_density_positive_smooth hb htimes σ hσ K
  have jets := P.original_window_actual_density_smooth_converges hb htimes σ hσ K
  let k (i : ℕ) (z : ℝ × K.lim.Carrier) :=
    if ht : z.1 ∈ (K.chart i).times then P.sliceKernelDensity z.1 (σ i)
      (((K.chart i).slice ⟨z.1, ht⟩ (K.toCarrier i z.2)).val) else 0
  have slice := closedRegular_density_slice_jets V isOpen_interior k v jets
    (positive.2.mono fun _ hi => hi.1) positive.1.1 ht x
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
  have h := P.actual_kernel_scalar_bracket_on_comparison hgap (σ ∘ s) (hσ.comp hs) m e hd
    metric (fun y : V => v (t,y.val)) hsmooth (fun y => positive.1.2 _ ht) x (by
      simpa only [Function.comp_apply, hval] using slice.comp_subseq hs)
  apply (tendsto_add_atTop_iff_nat o).mp
  apply h.congr'
  exact Eventually.of_forall fun i => by
    have hi : t ∈ (K.chart (i+o)).times := (row i).choose
    simp only [SmoothConvergence.pullFun, dite_eq_left hi]
    rfl

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
