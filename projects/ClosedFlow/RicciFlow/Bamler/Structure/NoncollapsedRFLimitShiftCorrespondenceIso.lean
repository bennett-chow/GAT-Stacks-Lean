/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.NoncollapsedRFLimitShiftCorrespondenceTools
import RicciFlow.Bamler.Structure.NoncollapsedRFLimitShiftLimit

/-! # The slice identifications of the shifted correspondence

Bamler III, arXiv:2009.03243v2, `subsec_setup_limit` (l.4471–4480).

* `ShiftCorr.conjugateKernelMeasure_shift`: the conjugate kernel measures of a shifted row are
  those of the original row at the shifted times.
* `ShiftCorr.coreIso`: the metric flow of a shifted row is the parabolic rescaling at scale `1`
  and shift `-t₀` of the original row flow, restricted to the shifted times (identity maps).
* `ShiftCorr.support_eq_univ`: the conjugate heat flows of any `SmoothSeq` have full support.
* `ShiftCorr.rowIso`: the support pair of a shifted row is flow isometric to the restricted
  rescaling of the support pair of the original row.
* `ShiftCorr.limitIso`: the shifted pair of the past is flow isometric to the restricted
  rescaling of the limit flow.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open RicciFlow.Analysis.Heat.Evolving
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair Bamler.MetricFlow
open Bamler.MetricFlow.Correspondence Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff NNReal ENNReal Topology

namespace RicciFlow.Bamler.Structure.ShiftCorr

open SmoothSeq

variable {n : ℕ} [NeZero n] {S : SmoothSeq n}

/-- The rescaled preimage time at scale `1` and shift `-t₀` is `t₀ + s`. -/
theorem preTime_one (t₀ s : ℝ) : (s - -t₀) / ((1 : ℝ≥0) : ℝ) ^ 2 = t₀ + s := by
  rw [NNReal.coe_one, one_pow, div_one, sub_neg_eq_add, add_comm]

/-- **The conjugate kernel measures of a shifted row** are those of the original row at the
shifted times. -/
theorem conjugateKernelMeasure_shift (r : S.ShiftRow) (t s : ℝ) (x : S.M r.j) :
    conjugateKernelMeasure r.metric r.kernel t x s =
      conjugateKernelMeasure (S.g r.j) (S.K r.j) (r.t₀ + t) x (r.t₀ + s) := by
  unfold conjugateKernelMeasure
  simp only [add_right_inj]
  split_ifs
  · rfl
  · have hv : sliceVolume r.metric s = sliceVolume (S.g r.j) (r.t₀ + s) := by
      unfold sliceVolume
      rw [r.metric_apply]
    rw [hv]
    congr 1
    funext y
    simp [Pseudolocality.rescaledKernel, ShiftRow.kernel]

/-- The shifted times lie in the rescaled original times. -/
theorem limitTimes_subset_parabolic (r : S.ShiftRow) :
    limitTimes r.T ⊆ parabolicTimes (limitTimes (S.T r.j)) 1 (-r.t₀) := fun s hs => by
  change (s - -r.t₀) / ((1 : ℝ≥0) : ℝ) ^ 2 ∈ limitTimes (S.T r.j)
  rw [preTime_one]
  exact ((r.mem_limitTimes_iff s).1 hs).1

/-- **The shifted row flow is the restricted rescaling of the original row flow**, through the
identity maps of `M`. -/
def coreIso (r : S.ShiftRow)
    (h : limitTimes r.T ⊆ parabolicTimes (limitTimes (S.T r.j)) 1 (-r.t₀)) :
    FlowIsometry r.flow (((S.rowFlow r.j).parabolicRescale 1 (-r.t₀)).restrict h) where
  slice s :=
    { toFun := fun x => ScaledMetric.mk x
      invFun := fun y => y.val
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      isometry_toFun := fun x y => by
        change ((1 : ℝ≥0) : ℝ≥0∞) *
            riemannianEDistOf (S.g r.j (((s : ℝ) - -r.t₀) / ((1 : ℝ≥0) : ℝ) ^ 2)) x y =
          riemannianEDistOf (r.metric s) x y
        rw [ENNReal.coe_one, one_mul, preTime_one, r.metric_apply] }
  map_kernel s t hst x := by
    have h1 := (S.rowFlow r.j).parabolicRescale_kernel_apply 1 (-r.t₀)
      (s' := ⟨s, h s.2⟩) (t' := ⟨t, h t.2⟩) hst x
    have h2 := metricFlowOfRicciFlowOn_kernel (limitTimes_ordConnected r.T) r.isRicciFlowOn
      r.isKernel hst x
    have h3 := metricFlowOfRicciFlowOn_kernel (limitTimes_ordConnected (S.T r.j))
      (S.isRicciFlowOn r.j) (S.isKernel r.j) (s := parabolicPreTime ⟨s, h s.2⟩)
      (t := parabolicPreTime ⟨t, h t.2⟩) (parabolicPreTime_le_iff.mpr hst) x
    change _ = ((S.rowFlow r.j).parabolicRescale 1 (-r.t₀)).kernel ⟨s, h s.2⟩ ⟨t, h t.2⟩ hst
      ((S.rowFlow r.j).parabolicRescaleEquiv 1 (-r.t₀) ⟨t, h t.2⟩ x)
    have key : conjugateKernelMeasure (S.g r.j) (S.K r.j)
        (((t : ℝ) - -r.t₀) / ((1 : ℝ≥0) : ℝ) ^ 2) x (((s : ℝ) - -r.t₀) / ((1 : ℝ≥0) : ℝ) ^ 2) =
        conjugateKernelMeasure r.metric r.kernel t x s := by
      rw [preTime_one, preTime_one]
      exact (conjugateKernelMeasure_shift r t s x).symm
    rw [h1, h3]
    erw [key, ← h2]
    rfl

@[simp] theorem coreIso_slice_val (r : S.ShiftRow)
    (h : limitTimes r.T ⊆ parabolicTimes (limitTimes (S.T r.j)) 1 (-r.t₀)) (s : limitTimes r.T)
    (x : r.flow.Slice s) : ((coreIso r h).slice s x).val = x :=
  rfl

/-- **The conjugate heat flows of a `SmoothSeq` have full support.** -/
theorem support_eq_univ (S : SmoothSeq n) (i : ℕ) (t : limitTimes (S.T i)) :
    ((S.μ i).probability t : Measure ((S.rowFlow i).Slice t)).support = univ := by
  obtain ⟨s, hs, hlt⟩ := limitTimes_exists_gt t.2
  rw [ConjugateHeatFlow.support_eq_sliceSupport _ (S.μ i) t ⟨s, hs⟩ hlt]
  exact sliceSupport_evolvingMetricFlowOfSuperRicciFlowOn_eq_univ _ _ _ _
    (show t < (⟨s, hs⟩ : limitTimes (S.T i)) from hlt)

/-- The pole kernel of a shifted row has full support. -/
theorem shiftRow_support_eq_univ (r : S.ShiftRow) (t : limitTimes r.T) :
    (r.μ.probability t : Measure (r.flow.Slice t)).support = univ :=
  support_eq_univ (S.shiftRows fun _ => r) 0 t

/-- **The support pair of a shifted row is flow isometric to the restricted rescaling of the
support pair of the original row**: all supports are the whole manifold. -/
def rowIso (r : S.ShiftRow)
    (h : limitTimes r.T ⊆ parabolicTimes (limitTimes (S.T r.j)) 1 (-r.t₀)) :
    FlowIsometry (ofConjugateHeatFlowSupport r.μ).flow
      (((S.pair r.j).flow.parabolicRescale 1 (-r.t₀)).restrict h) :=
  ((supportIso r.μ (shiftRow_support_eq_univ r)).trans (coreIso r h)).trans
    ((rescaleIso (supportIso (S.μ r.j) (support_eq_univ S r.j)).symm 1 (-r.t₀)).restrict h)

/-- The first two identifications of `rowIso` keep the points of `M`. -/
theorem rowIso_aux₁ (r : S.ShiftRow)
    (h : limitTimes r.T ⊆ parabolicTimes (limitTimes (S.T r.j)) 1 (-r.t₀)) (s : limitTimes r.T)
    (x : (ofConjugateHeatFlowSupport r.μ).flow.Slice s) :
    ((coreIso r h).slice s ((supportIso r.μ (shiftRow_support_eq_univ r)).slice s x)).val =
      x.val := rfl

/-- The last identification of `rowIso` keeps the points of `M`. -/
theorem rowIso_aux₂ (r : S.ShiftRow)
    (h : limitTimes r.T ⊆ parabolicTimes (limitTimes (S.T r.j)) 1 (-r.t₀)) (s : limitTimes r.T)
    (y : ScaledMetric 1 ((S.rowFlow r.j).Slice (parabolicPreTime ⟨s, h s.2⟩))) :
    (((rescaleIso (supportIso (S.μ r.j) (support_eq_univ S r.j)).symm 1 (-r.t₀)).restrict
      h).slice s y).val.val = y.val := rfl

/-- `rowIso` is the composite of its three identifications. -/
theorem rowIso_slice_eq (r : S.ShiftRow)
    (h : limitTimes r.T ⊆ parabolicTimes (limitTimes (S.T r.j)) 1 (-r.t₀)) (s : limitTimes r.T)
    (x : (ofConjugateHeatFlowSupport r.μ).flow.Slice s) :
    (rowIso r h).slice s x =
      ((rescaleIso (supportIso (S.μ r.j) (support_eq_univ S r.j)).symm 1 (-r.t₀)).restrict
        h).slice s ((coreIso r h).slice s
          ((supportIso r.μ (shiftRow_support_eq_univ r)).slice s x)) :=
  rfl

/-- **`rowIso` keeps the points of `M`.** -/
theorem rowIso_slice_val_val (r : S.ShiftRow)
    (h : limitTimes r.T ⊆ parabolicTimes (limitTimes (S.T r.j)) 1 (-r.t₀)) (s : limitTimes r.T)
    (x : (ofConjugateHeatFlowSupport r.μ).flow.Slice s) :
    ((rowIso r h).slice s x).val.val = x.val := by
  rw [rowIso_slice_eq]
  exact (rowIso_aux₂ r h s _).trans (rowIso_aux₁ r h s x)

/-- The pole kernel of a shifted row at a shifted time is the conjugate kernel measure of the
original row from the pole at the shifted times. -/
theorem shiftRow_mu_eq (r : S.ShiftRow) (t : limitTimes r.T) :
    (r.μ.probability t : Measure (r.flow.Slice t)) =
      conjugateKernelMeasure (S.g r.j) (S.K r.j) r.t₀ r.y (r.t₀ + t) := by
  have h := metricFlowOfRicciFlowOn_kernel r.window_ordConnected r.isRicciFlowOn_window
    r.isKernel_window (s := ⟨t, r.limitTimes_subset_window t.2⟩) (t := ⟨0, r.zero_mem_window⟩)
    t.2.1.le r.y
  have h2 := conjugateKernelMeasure_shift r 0 t r.y
  rw [add_zero] at h2
  exact h.trans h2

/-- The identification of a shifted slice with the original slice, read on `M`. -/
def coreVal (r : S.ShiftRow)
    (h : limitTimes r.T ⊆ parabolicTimes (limitTimes (S.T r.j)) 1 (-r.t₀)) (s : limitTimes r.T)
    (x : r.flow.Slice s) : (S.rowFlow r.j).Slice (parabolicPreTime ⟨s, h s.2⟩) :=
  ((coreIso r h).slice s x).val

theorem measurable_coreVal (r : S.ShiftRow)
    (h : limitTimes r.T ⊆ parabolicTimes (limitTimes (S.T r.j)) 1 (-r.t₀)) (s : limitTimes r.T) :
    Measurable (coreVal r h s) :=
  (ScaledMetric.continuous_val.comp ((coreIso r h).slice s).continuous).measurable

/-- Reading a point of the rescaled support slice on `M`. -/
def rowVal (r : S.ShiftRow)
    (h : limitTimes r.T ⊆ parabolicTimes (limitTimes (S.T r.j)) 1 (-r.t₀)) (s : limitTimes r.T)
    (z : (((S.pair r.j).flow.parabolicRescale 1 (-r.t₀)).restrict h).Slice s) :
    (S.rowFlow r.j).Slice (parabolicPreTime ⟨s, h s.2⟩) :=
  z.val.val

theorem measurable_rowVal (r : S.ShiftRow)
    (h : limitTimes r.T ⊆ parabolicTimes (limitTimes (S.T r.j)) 1 (-r.t₀)) (s : limitTimes r.T) :
    Measurable (rowVal r h s) :=
  (continuous_subtype_val.comp ScaledMetric.continuous_val).measurable

theorem rowVal_comp (r : S.ShiftRow)
    (h : limitTimes r.T ⊆ parabolicTimes (limitTimes (S.T r.j)) 1 (-r.t₀)) (s : limitTimes r.T) :
    rowVal r h s ∘ ⇑((rowIso r h).slice s) = coreVal r h s ∘ Subtype.val := by
  funext x
  change rowVal r h s ((rowIso r h).slice s x) = coreVal r h s x.val
  rw [rowIso_slice_eq]
  rfl

theorem rowIso_map_conjugate₁ (r : S.ShiftRow)
    (h : limitTimes r.T ⊆ parabolicTimes (limitTimes (S.T r.j)) 1 (-r.t₀)) (s : limitTimes r.T) :
    Measure.map (rowVal r h s)
      (((rowIso r h).mapConjugateHeatFlow
        (ofConjugateHeatFlowSupport r.μ).conjugate).probability s).toMeasure =
      Measure.map (rowVal r h s ∘ ⇑((rowIso r h).slice s))
        ((ofConjugateHeatFlowSupport r.μ).conjugate.probability s).toMeasure := by
  rw [FlowIsometry.mapConjugateHeatFlow_probability]
  exact Measure.map_map (measurable_rowVal r h s) ((rowIso r h).measurable_slice s)

theorem rowIso_map_conjugate₂ (r : S.ShiftRow)
    (h : limitTimes r.T ⊆ parabolicTimes (limitTimes (S.T r.j)) 1 (-r.t₀)) (s : limitTimes r.T) :
    Measure.map (coreVal r h s ∘ Subtype.val)
        ((ofConjugateHeatFlowSupport r.μ).conjugate.probability s).toMeasure =
      Measure.map (coreVal r h s) (r.μ.probability s).toMeasure := by
  exact (Measure.map_map (measurable_coreVal r h s) measurable_subtype_coe).symm.trans
    (congrArg _ (ofConjugateHeatFlowSupport_map_probability r.μ s))

/-- **`rowIso` carries the pole kernel of a shifted row to the pole kernel**, read on `M`. -/
theorem rowIso_map_conjugate (r : S.ShiftRow)
    (h : limitTimes r.T ⊆ parabolicTimes (limitTimes (S.T r.j)) 1 (-r.t₀)) (s : limitTimes r.T) :
    Measure.map (rowVal r h s)
      (((rowIso r h).mapConjugateHeatFlow
        (ofConjugateHeatFlowSupport r.μ).conjugate).probability s).toMeasure =
      Measure.map (coreVal r h s) (r.μ.probability s).toMeasure := by
  refine (rowIso_map_conjugate₁ r h s).trans ?_
  rw [rowVal_comp]
  exact rowIso_map_conjugate₂ r h s

/-- **`coreVal` carries the pole kernel of a shifted row to the backward kernel of the pole in
the original row.** -/
theorem coreVal_map_mu (r : S.ShiftRow)
    (h : limitTimes r.T ⊆ parabolicTimes (limitTimes (S.T r.j)) 1 (-r.t₀)) (s : limitTimes r.T)
    (hle : parabolicPreTime ⟨s, h s.2⟩ ≤ (⟨r.t₀, r.t₀_mem⟩ : limitTimes (S.T r.j))) :
    Measure.map (coreVal r h s) (r.μ.probability s).toMeasure =
      (S.rowFlow r.j).kernel (parabolicPreTime ⟨s, h s.2⟩) ⟨r.t₀, r.t₀_mem⟩ hle r.y := by
  have key : conjugateKernelMeasure (S.g r.j) (S.K r.j)
      ((⟨r.t₀, r.t₀_mem⟩ : limitTimes (S.T r.j)) : ℝ) r.y
      ((parabolicPreTime (⟨s, h s.2⟩ : parabolicTimes (limitTimes (S.T r.j)) 1 (-r.t₀)) : ℝ)) =
      conjugateKernelMeasure (S.g r.j) (S.K r.j) r.t₀ r.y (r.t₀ + s) := by
    rw [coe_parabolicPreTime]
    change conjugateKernelMeasure _ _ _ _ (((s : ℝ) - -r.t₀) / ((1 : ℝ≥0) : ℝ) ^ 2) = _
    rw [preTime_one]
  ext A hA
  rw [Measure.map_apply (measurable_coreVal r h s) hA, metricFlowOfRicciFlowOn_kernel]
  rw [key, shiftRow_mu_eq r s]
  rfl

end RicciFlow.Bamler.Structure.ShiftCorr

namespace RicciFlow.Bamler.Structure.NoncollapsedRFLimit

open ShiftCorr

variable {n : ℕ} [NeZero n] {Y₀ τ₀ : ℝ} {Tinf : ℝ≥0∞} (L : NoncollapsedRFLimit n Y₀ τ₀ Tinf)

/-- The shifted times lie in the rescaled limit times. -/
theorem shiftPastPair_times_subset (T : ℝ) (t₀ : L.limit.times) (ht₀ : (t₀ : ℝ) = T)
    (x₁ : L.flow.Slice t₀) :
    (L.shiftPastPair T t₀ ht₀ x₁).times ⊆ parabolicTimes L.limit.times 1 (-T) :=
  fun _ hs => parabolicTimes_mono inter_subset_left hs.2

/-- **The shifted pair of the past is flow isometric to the restricted rescaling of the limit
flow**: the support inclusions are onto, since the slices of the limit are their supports. -/
def shiftLimitIso (T : ℝ) (t₀ : L.limit.times) (ht₀ : (t₀ : ℝ) = T) (x₁ : L.flow.Slice t₀) :
    FlowIsometry (L.shiftPastPair T t₀ ht₀ x₁).flow
      ((L.limit.flow.parabolicRescale 1 (-T)).restrict
        (L.shiftPastPair_times_subset T t₀ ht₀ x₁)) :=
  ((rescaleIso ((supportFlowIsometry L.flow L.limit_sliceSupport_eq_univ).restrict
      (inter_subset_left : L.limit.times ∩ Iio (t₀ : ℝ) ⊆ L.limit.times)) 1 (-T)).restrict
      (inter_subset_right :
        (L.shiftPastPair T t₀ ht₀ x₁).times ⊆ parabolicTimes (L.limit.times ∩ Iio (t₀ : ℝ)) 1
          (-T))).trans
    (rescaleRestrictIso L.flow 1 (-T) inter_subset_left inter_subset_right
      (L.shiftPastPair_times_subset T t₀ ht₀ x₁))

@[simp] theorem shiftLimitIso_slice_val (T : ℝ) (t₀ : L.limit.times) (ht₀ : (t₀ : ℝ) = T)
    (x₁ : L.flow.Slice t₀) (s : (L.shiftPastPair T t₀ ht₀ x₁).times)
    (x : (L.shiftPastPair T t₀ ht₀ x₁).flow.Slice s) :
    ((L.shiftLimitIso T t₀ ht₀ x₁).slice s x).val = x.val.val :=
  rfl

end RicciFlow.Bamler.Structure.NoncollapsedRFLimit
