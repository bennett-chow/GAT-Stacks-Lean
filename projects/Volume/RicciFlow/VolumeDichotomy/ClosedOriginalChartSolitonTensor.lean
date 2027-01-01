/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedOriginalKernelSolitonTensor
import RicciFlow.VolumeDichotomy.ClosedOriginalWindowCompactMass
import RicciFlow.VolumeDichotomy.ClosedOriginalWindowPositiveSmoothDensity
import RicciFlow.VolumeDichotomy.ClosedRegularDensitySliceJets
import RicciFlow.Bamler.Entropy.PointedSolitonDefect

/-! # Convergence of the original soliton tensors on the actual limiting chart -/
noncomputable section
open Set Filter Function TopologicalSpace DifferentialGeometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Tensor.Coordinates DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.CheegerGromovCompactness
open Bamler Bamler.MetricFlow Bamler.MetricFlowPair Bamler.MetricFlow.SmoothConvergence
open RicciFlow.Analysis.Heat.SmoothKernel RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open DifferentialGeometry.Geometry.Operator
open scoped Manifold ContDiff Topology
universe u
namespace RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]
  {h L : ℝ} {hh : 0 ≤ h} {Q : MetricFlowPair.{u} (Iic h)}
  (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) hh L Q)

open Classical in
/-- At every interior point, the norm of the actual closed soliton defect
tends to that computed from the limiting metric and its distinguished
kernel density. All comparison maps are those of the specified member. -/
theorem original_window_soliton_tensor_tendsto {a b : ℝ} (hbh : b ≤ h)
    (htimes : ∀ o, (restrictFamily P.poleRows (Ioo a b) o).times = Ioo a b)
    (σ : ℕ → ℕ) (hσ : StrictMono σ)
    (K : ConvergenceChart (fun o => restrictFamily P.poleRows (Ioo a b) (o.map σ))
      ((restrictCorrespondence (P := P.poleRows) P.comparison (Ioo a b)).reindex
        (Option.map σ)) ∅)
    (W : Opens K.lim.Carrier) [SigmaCompactSpace W] {t : ℝ}
    (ht : t ∈ interior K.lim.times) (x : W) :
    let R := restrictFamily P.poleRows (Ioo a b) none
    let hI : R.times.OrdConnected := (htimes none).symm ▸ ordConnected_Ioo
    let v := pullFun K.lim id (nonterminalDensity hI R.conjugate)
    let H i := heatKernelOverOfLocallySmooth (P.metric i) ordConnected_Icc
      (P.ricciFlow i).locallySmooth
    let m := (K.lim.metric t).restrictOpen W
    let f (y : W) := -Real.log (v (t,y.val)) -
      (Module.finrank ℝ E : ℝ) / 2 * Real.log (4*Real.pi*(h-t))
    Tendsto (fun i => pullFun (K.chart i) (K.toCarrier i)
      (fun z => kernelSolitonDefectSq (P.metric (σ i)) (H (σ i)) z.time h (P.pole (σ i))
        z.point.val) (t,x.val)) atTop (𝓝 (normSq0S m x 2 (metricRicciAt m x +
          hessTensorAt m f x - (1/(2*(h-t))) • metricTensor0S m x))) := by
  classical
  intro R hI v H m f
  let : Nonempty W := ⟨x⟩
  have positive := P.original_window_actual_density_positive_smooth hbh htimes σ hσ K
  have jets := P.original_window_actual_density_smooth_converges hbh htimes σ hσ K
  let k (i : ℕ) (z : ℝ × K.lim.Carrier) :=
    if ht : z.1 ∈ (K.chart i).times then P.sliceKernelDensity z.1 (σ i)
      (((K.chart i).slice ⟨z.1, ht⟩ (K.toCarrier i z.2)).val) else 0
  have slice := closedRegular_density_slice_jets W isOpen_interior k v jets
    (positive.2.mono fun _ hi => hi.1) positive.1.1 ht x
  obtain ⟨o, ho⟩ := eventually_atTop.mp (P.original_window_physical_pullback_metric
    hbh htimes σ hσ K)
  let s (i : ℕ) := i + o
  have hs : StrictMono s := fun _ _ hh => Nat.add_lt_add_right hh o
  let row (i : ℕ) := (ho (s i) (Nat.le_add_left o i)).choose_spec t (interior_subset ht)
  let e (i : ℕ) (y : W) : N :=
    ((K.chart (s i)).slice ⟨t, (row i).choose⟩ (K.toCarrier (s i) y.val)).val
  let hd (i : ℕ) := ((row i).choose_spec W).choose
  have metric : MetricCInfConvergenceOnCompacts
      (fun i => localPullMetric (P.metric (σ (s i)) t) (e i) (hd i)) m m := by
    intro C hC j η hη
    apply eventually_atTop.mp
    have ht' : Icc t t ⊆ K.lim.times := by
      simpa only [Icc_self, singleton_subset_iff] using interior_subset ht
    have bnd := K.metric_tendsto (Subtype.val '' C) (hC.image continuous_subtype_val) t t ht' j η hη
    filter_upwards [hs.tendsto_atTop.eventually bnd] with i hi
    rw [((row i).choose_spec W).choose_spec.2, metricDerivNormSupOn_restrictOpen]
    obtain ⟨_, hsmall⟩ := hi
    exact hsmall t ⟨le_rfl, le_rfl⟩
  have hgap := ((htimes none).le (K.lim.times_subset (interior_subset ht))).2.trans_le hbh
  have hsmooth : ContMDiff (𝓡 K.lim.dim) 𝓘(ℝ) ∞ (fun y : W => v (t,y.val)) :=
    contMDiffOn_univ.mp (positive.1.1.comp
      (contMDiff_const.prodMk contMDiff_subtype_val).contMDiffOn (fun _ _ => ht))
  have hval (i : ℕ) :
      (fun y : W => k (s i) (t,y.val)) = P.sliceKernelDensity t (σ (s i)) ∘ e i := by
    funext y
    exact dite_eq_left (row i).choose
  have h := P.actual_kernel_soliton_tensor_on_comparison hgap (σ ∘ s) (hσ.comp hs) m e hd
    metric (fun y : W => v (t,y.val)) hsmooth (fun y => positive.1.2 _ ht) x (by
      simpa only [Function.comp_apply, hval] using slice.comp_subseq hs)
  apply (tendsto_add_atTop_iff_nat o).mp
  apply h.congr'
  exact Eventually.of_forall fun i => by
    have hi : t ∈ (K.chart (i+o)).times := (row i).choose
    simp only [SmoothConvergence.pullFun, dite_eq_left hi]
    rfl

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
