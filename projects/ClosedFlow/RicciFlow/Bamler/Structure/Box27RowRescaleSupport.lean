/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Box27RowClose
import RicciFlow.Analysis.Heat.Evolving.KernelMeasureScaling
import RicciFlow.Bamler.MetricFlow.SuperRicciFlowCompactnessClass
import RicciFlow.MeasureTheory.Measure.SupportClosedEmbedding

/-! # Supports, kernels and slices of the rescaled row and of the rescaled pair of the past

Ingredients of `box27RowRescaleIdent` (`Box27RowRescaleIdent.lean`):
* the heat kernel of a closed Ricci flow is positive, so the supports of the conjugate heat flow
  `μ_j`, of the support pair of a row, and of the kernel flow of a rescaled row are the whole
  slices (`SmoothSeq.support_μ_eq_univ`, `SmoothSeq.pair_sliceSupport_eq_univ`,
  `RowChoice.support_μ_eq_univ`);
* the kernels and distinguished measures of the rescaled row and of the rescaled pair of the past,
  read in `M_j`, are the original kernel measures `K_j(x, t; ·, s) dg_{j, s}` at corresponding
  times (`conjugateKernelMeasure_rescaled`);
* the identity of `M_j` multiplies `d_{g_{j, t₀ + s/λ²}}` by `λ = √(λ²)` (`edistOf_scale`).
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.Evolving.Pseudolocality
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair Bamler.MetricFlow
open scoped Topology ENNReal NNReal Manifold ContDiff

namespace RicciFlow.Bamler.Structure

/-- Half of a time of `(-T, 0)` is a later time of `(-T, 0)`. -/
theorem half_mem_limitTimes {T : ℝ≥0∞} {t : ℝ} (ht : t ∈ limitTimes T) :
    t / 2 ∈ limitTimes T ∧ t < t / 2 :=
  ⟨⟨by linarith [ht.1], (ENNReal.ofReal_le_ofReal (by linarith [ht.1])).trans_lt ht.2⟩,
    by linarith [ht.1]⟩

namespace SmoothSeq

variable {n : ℕ} [NeZero n] (S : SmoothSeq n)

/-- The intrinsic supports of a row are the whole slices (positivity of the heat kernel). -/
theorem rowFlow_sliceSupport_eq_univ (i : ℕ) (s : limitTimes (S.T i)) :
    (S.rowFlow i).sliceSupport s = univ := by
  obtain ⟨hmem, hlt⟩ := half_mem_limitTimes s.2
  have h : s < (⟨(s : ℝ) / 2, hmem⟩ : limitTimes (S.T i)) := hlt
  unfold rowFlow metricFlowOfRicciFlowOn
  exact sliceSupport_evolvingMetricFlowOfSuperRicciFlowOn_eq_univ _ _ _ _ h

/-- The conjugate heat flow of a row has full support. -/
theorem support_μ_eq_univ (i : ℕ) (s : limitTimes (S.T i)) :
    ((S.μ i).probability s : Measure ((S.rowFlow i).Slice s)).support = univ := by
  obtain ⟨hmem, hlt⟩ := half_mem_limitTimes s.2
  rw [ConjugateHeatFlow.support_eq_sliceSupport _ _ s ⟨(s : ℝ) / 2, hmem⟩ hlt]
  exact S.rowFlow_sliceSupport_eq_univ i s

/-- The intrinsic supports of the support pair of a row are its whole slices. -/
theorem pair_sliceSupport_eq_univ (i : ℕ) (s : limitTimes (S.T i)) :
    (S.pair i).flow.sliceSupport s = univ := by
  obtain ⟨hmem, hlt⟩ := half_mem_limitTimes s.2
  have h : s < (⟨(s : ℝ) / 2, hmem⟩ : limitTimes (S.T i)) := hlt
  obtain ⟨z⟩ := (S.pair i).nonempty_slice ⟨(s : ℝ) / 2, hmem⟩
  rw [sliceSupport_eq_kernel_support _ s _ h z]
  have hemb : Topology.IsClosedEmbedding
      (Subtype.val : (S.pair i).flow.Slice s → (S.rowFlow i).Slice s) :=
    Measure.isClosed_support.isClosedEmbedding_subtypeVal
  have h1 : (((S.pair i).flow.kernel s _ h.le z).map Subtype.val :
      Measure ((S.rowFlow i).Slice s)).support =
        Subtype.val '' ((S.pair i).flow.kernel s _ h.le z).support :=
    Measure.support_map_of_isClosedEmbedding (X := (S.pair i).flow.Slice s) _ hemb
  have h2 : (((S.pair i).flow.kernel s _ h.le z).map Subtype.val :
      Measure ((S.rowFlow i).Slice s)) = (S.rowFlow i).kernel s _ h.le z.val :=
    ofConjugateHeatFlowSupport_map_kernel (S.μ i) s _ h.le z
  rw [h2, ← sliceSupport_eq_kernel_support _ s _ h, S.rowFlow_sliceSupport_eq_univ] at h1
  refine eq_univ_of_forall fun w => ?_
  have hw : w.val ∈ Subtype.val '' ((S.pair i).flow.kernel s _ h.le z).support :=
    h1 ▸ mem_univ w.val
  obtain ⟨v, hv, hvw⟩ := hw
  exact Subtype.ext hvw ▸ hv

namespace RowChoice

variable {S} (r : S.RowChoice)

/-- A point of a slice of row `j`, read as a point of `M_j`. -/
abbrev toM (x : S.M r.j) : S.M r.j :=
  x

/-- The kernel flow of a rescaled row has full support. -/
theorem support_μ_eq_univ (s : limitTimes r.T) :
    (r.μ.probability s : Measure (r.flow.Slice s)).support = univ := by
  have hmem : (s : ℝ) ∈ r.window := r.limitTimes_subset_window s.2
  have h : (⟨s, hmem⟩ : r.window) < ⟨0, r.zero_mem_window⟩ := s.2.1
  have h1 : r.closedFlow.sliceSupport ⟨s, hmem⟩ = univ := by
    unfold closedFlow metricFlowOfRicciFlowOn
    exact sliceSupport_evolvingMetricFlowOfSuperRicciFlowOn_eq_univ _ _ _ _ h
  rw [sliceSupport_eq_kernel_support _ _ _ h r.y] at h1
  exact h1

end RowChoice

end SmoothSeq

attribute [local instance] RicciFlow.Analysis.Heat.SmoothKernel.borelOf

namespace SmoothSeq

variable {n : ℕ} [NeZero n] (S : SmoothSeq n)

namespace RowChoice

variable {S} (r : S.RowChoice)

/-- The kernels of the row, read in `M_j`, are the original kernels at the original times. -/
theorem pair_map_kernel (s t : limitTimes r.T) (hst : s ≤ t) (x : r.pair.flow.Slice t) :
    (r.pair.flow.kernel s t hst x).map (fun y => r.toM y.val) =
      conjugateKernelMeasure (S.g r.j) (S.K r.j) (r.t₀ + t / r.c)
        (r.toM x.val) (r.t₀ + s / r.c) := by
  have key : ∀ p : S.M r.j, conjugateKernelMeasure r.metric r.kernel t p s =
      conjugateKernelMeasure (S.g r.j) (S.K r.j) (r.t₀ + t / r.c) p (r.t₀ + s / r.c) := by
    intro p
    have h := conjugateKernelMeasure_rescaled (S.g r.j) (S.K r.j) r.c_pos r.t₀ (r.t₀ + t / r.c)
      (r.t₀ + s / r.c) p
    have e : ∀ u : ℝ, r.c * (r.t₀ + u / r.c - r.t₀) = u := fun u => by
      field_simp [r.c_pos.ne']
      ring
    rw [finrank_euclideanSpace_fin, e, e] at h
    exact h
  refine (ofConjugateHeatFlowSupport_map_kernel r.μ s t hst x).trans ?_
  refine (metricFlowOfRicciFlowOn_kernel (limitTimes_ordConnected r.T) r.isRicciFlowOn r.isKernel
    hst _).trans ?_
  exact key _

/-- The distinguished measures of the row, read in `M_j`, are the original kernel measures of
`(y, t₀)`. -/
theorem pair_map_probability (s : limitTimes r.T) :
    ((r.pair.conjugate.probability s : Measure (r.pair.flow.Slice s))).map
        (fun y => r.toM y.val) =
      conjugateKernelMeasure (S.g r.j) (S.K r.j) r.t₀ r.y (r.t₀ + s / r.c) := by
  have hmem : (s : ℝ) ∈ r.window := r.limitTimes_subset_window s.2
  have key : ∀ p : S.M r.j, conjugateKernelMeasure r.metric r.kernel 0 p s =
      conjugateKernelMeasure (S.g r.j) (S.K r.j) r.t₀ p (r.t₀ + s / r.c) := by
    intro p
    have h := conjugateKernelMeasure_rescaled (S.g r.j) (S.K r.j) r.c_pos r.t₀ r.t₀
      (r.t₀ + s / r.c) p
    have e : r.c * (r.t₀ + s / r.c - r.t₀) = s := by
      field_simp [r.c_pos.ne']
      ring
    rw [finrank_euclideanSpace_fin, e, sub_self, mul_zero] at h
    exact h
  refine (ofConjugateHeatFlowSupport_map_probability r.μ s).trans ?_
  refine (metricFlowOfRicciFlowOn_kernel ordConnected_Ioc r.isRicciFlowOn_window r.isKernel_window
    (s := ⟨s, hmem⟩) (t := ⟨0, r.zero_mem_window⟩) s.2.1.le r.y).trans ?_
  exact key r.y

variable (c : ℝ≥0) [NeZero c] (x₀ : (S.pair r.j).flow.Slice ⟨r.t₀, r.t₀_mem⟩)

/-- The flow of the pair of the past of `x₀ ∈ 𝒳^j_{t₀}`. -/
abbrev pastFlow : MetricFlow.{0} ((S.pair r.j).times ∩ Iio r.t₀) :=
  ((S.pair r.j).pointedPast ⟨r.t₀, r.t₀_mem⟩ x₀).flow

/-- The `λ`-rescaling about `t₀` of the pair of the past of `x₀ ∈ 𝒳^j_{t₀}`. -/
abbrev pastPair : MetricFlowPair.{0} (parabolicTimes (limitTimes (S.T r.j) ∩ Iic r.t₀) c
    (-((c : ℝ) ^ 2 * r.t₀))) :=
  ((S.pair r.j).pointedPast ⟨r.t₀, r.t₀_mem⟩ x₀).shiftRescale r.t₀ c

/-- The point of `M_j` under a point of the pair of the past. -/
def pastVal' (u : ((S.pair r.j).times ∩ Iio r.t₀ : Set ℝ)) (y : (r.pastFlow x₀).Slice u) :
    S.M r.j :=
  r.toM y.val.val

theorem pastVal'_measurableEmbedding (u : ((S.pair r.j).times ∩ Iio r.t₀ : Set ℝ)) :
    MeasurableEmbedding (r.pastVal' x₀ u) := by
  have h : r.pastVal' x₀ u = Subtype.val ∘ Subtype.val := rfl
  rw [h]
  exact ((S.μ r.j).restrictSupport_measurableEmbedding ⟨u, u.2.1⟩).comp
    ((S.pair r.j).flow.supportFlow_measurableEmbedding ⟨u, u.2.1⟩)

/-- The kernels of the pair of the past, read in `M_j`. -/
theorem pastFlow_map_kernel (u v : ((S.pair r.j).times ∩ Iio r.t₀ : Set ℝ)) (huv : u ≤ v)
    (z : (r.pastFlow x₀).Slice v) :
    ((r.pastFlow x₀).kernel u v huv z).map (r.pastVal' x₀ u) =
      conjugateKernelMeasure (S.g r.j) (S.K r.j) v
        (r.toM z.val.val) u := by
  have h2 := (S.pair r.j).flow.supportFlow_map_kernel ⟨u, u.2.1⟩ ⟨v, v.2.1⟩ huv z
  have h3 := ofConjugateHeatFlowSupport_map_kernel (S.μ r.j) ⟨u, u.2.1⟩ ⟨v, v.2.1⟩ huv z.val
  have h4 := metricFlowOfRicciFlowOn_kernel (limitTimes_ordConnected (S.T r.j))
    (S.isRicciFlowOn r.j) (S.isKernel r.j) (s := ⟨u, u.2.1⟩) (t := ⟨v, v.2.1⟩) huv z.val.val
  refine (Measure.map_map ((S.μ r.j).restrictSupport_measurableEmbedding ⟨u, u.2.1⟩).measurable
    ((S.pair r.j).flow.supportFlow_measurableEmbedding ⟨u, u.2.1⟩).measurable).symm.trans ?_
  exact (congrArg (Measure.map Subtype.val) h2).trans (h3.trans h4)

/-- The distinguished measures of the pair of the past, read in `M_j`. -/
theorem pastFlow_map_probability (u : ((S.pair r.j).times ∩ Iio r.t₀ : Set ℝ)) :
    (((S.pair r.j).pointedPast ⟨r.t₀, r.t₀_mem⟩ x₀).conjugate.probability u :
        Measure ((r.pastFlow x₀).Slice u)).map (r.pastVal' x₀ u) =
      conjugateKernelMeasure (S.g r.j) (S.K r.j) r.t₀
        (r.toM x₀.val) u := by
  have h2 := map_pointedPast_probability (S.pair r.j) ⟨r.t₀, r.t₀_mem⟩ x₀ u
  have h3 := ofConjugateHeatFlowSupport_map_kernel (S.μ r.j) ⟨u, u.2.1⟩ ⟨r.t₀, r.t₀_mem⟩
    (le_of_lt u.2.2) x₀
  have h4 := metricFlowOfRicciFlowOn_kernel (limitTimes_ordConnected (S.T r.j))
    (S.isRicciFlowOn r.j) (S.isKernel r.j) (s := ⟨u, u.2.1⟩) (t := ⟨r.t₀, r.t₀_mem⟩)
    (le_of_lt u.2.2) x₀.val
  refine (Measure.map_map ((S.μ r.j).restrictSupport_measurableEmbedding ⟨u, u.2.1⟩).measurable
    ((S.pair r.j).flow.supportFlow_measurableEmbedding ⟨u, u.2.1⟩).measurable).symm.trans ?_
  exact (congrArg (Measure.map Subtype.val) h2).trans (h3.trans h4)

/-- The point of `M_j` under a point of the rescaled pair of the past. -/
def pastVal (s : (r.pastPair c x₀).times) (y : (r.pastPair c x₀).flow.Slice s) : S.M r.j :=
  r.pastVal' x₀ (parabolicPreTime s) (ScaledMetric.val y)

theorem pastVal_measurableEmbedding (s : (r.pastPair c x₀).times) :
    MeasurableEmbedding (r.pastVal c x₀ s) :=
  (r.pastVal'_measurableEmbedding x₀ (parabolicPreTime s)).comp
    (ScaledMetric.measurableEquiv c
      ((r.pastFlow x₀).Slice (parabolicPreTime s))).symm.measurableEmbedding

/-- The kernels of the rescaled pair of the past, read in `M_j`. -/
theorem pastPair_map_kernel (s t : (r.pastPair c x₀).times) (hst : s ≤ t)
    (z : (r.pastFlow x₀).Slice (parabolicPreTime t)) :
    ((r.pastPair c x₀).flow.kernel s t hst (ScaledMetric.mk z)).map (r.pastVal c x₀ s) =
      conjugateKernelMeasure (S.g r.j) (S.K r.j) (parabolicPreTime t)
        (r.toM z.val.val) (parabolicPreTime s) := by
  have h1 := parabolicRescale_kernel_apply (r.pastFlow x₀) c (-((c : ℝ) ^ 2 * r.t₀)) hst z
  refine (congrArg (Measure.map (r.pastVal c x₀ s)) h1).trans ?_
  refine (Measure.map_map (r.pastVal_measurableEmbedding c x₀ s).measurable
    (MeasurableEquiv.measurable _)).trans ?_
  exact r.pastFlow_map_kernel x₀ _ _ (parabolicPreTime_le_iff.mpr hst) z

/-- The distinguished measures of the rescaled pair of the past, read in `M_j`. -/
theorem pastPair_map_probability (s : (r.pastPair c x₀).times) :
    ((r.pastPair c x₀).conjugate.probability s : Measure ((r.pastPair c x₀).flow.Slice s)).map
        (r.pastVal c x₀ s) =
      conjugateKernelMeasure (S.g r.j) (S.K r.j) r.t₀
        (r.toM x₀.val) (parabolicPreTime s) := by
  refine (Measure.map_map (r.pastVal_measurableEmbedding c x₀ s).measurable
    (MeasurableEquiv.measurable _)).trans ?_
  exact r.pastFlow_map_probability x₀ (parabolicPreTime s)

variable {c}

omit [NeZero c] in
/-- The original time of a rescaled time. -/
theorem preTime_eq (hc : (c : ℝ) ^ 2 = r.c) (s : ℝ) :
    (s - -((c : ℝ) ^ 2 * r.t₀)) / (c : ℝ) ^ 2 = r.t₀ + s / r.c := by
  rw [hc]
  field_simp [r.c_pos.ne']
  ring

/-- The original time of a time of the rescaled pair. -/
theorem coe_preTime_mk (hc : (c : ℝ) ^ 2 = r.c) {u : ℝ} (hu : u ∈ (r.pastPair c x₀).times) :
    ((parabolicPreTime (⟨u, hu⟩ : (r.pastPair c x₀).times) : ℝ)) = r.t₀ + u / r.c :=
  r.preTime_eq hc u

/-- The times of the row in the rescaled past window are times of the rescaled pair. -/
theorem mem_pastPair_times (hc : (c : ℝ) ^ 2 = r.c) {s : ℝ} (hs₁ : s ∈ limitTimes r.T)
    (hs₂ : s ∈ parabolicTimes (limitTimes (S.T r.j) ∩ Iic r.t₀) c (-((c : ℝ) ^ 2 * r.t₀))) :
    s ∈ (r.pastPair c x₀).times := by
  refine ⟨hs₂.1, ?_⟩
  change (s - -((c : ℝ) ^ 2 * r.t₀)) / (c : ℝ) ^ 2 < r.t₀
  rw [r.preTime_eq hc]
  have : s / r.c < 0 := div_neg_of_neg_of_pos hs₁.1 r.c_pos
  linarith

/-- The identity of `M_j` from a slice of the row to a slice of the rescaled pair of the past
(all supports involved are `M_j`). -/
def sliceFwd (s : ℝ) (hs₁ : s ∈ limitTimes r.T) (hs₂ : s ∈ (r.pastPair c x₀).times)
    (x : r.pair.flow.Slice ⟨s, hs₁⟩) : (r.pastPair c x₀).flow.Slice ⟨s, hs₂⟩ :=
  ScaledMetric.mk (Subtype.mk (Subtype.mk (r.toM x.val)
    (eq_univ_iff_forall.1 (S.support_μ_eq_univ r.j _) _))
    (eq_univ_iff_forall.1 (S.pair_sliceSupport_eq_univ r.j _) _))

/-- The identity of `M_j` from a slice of the rescaled pair of the past to a slice of the row. -/
def sliceBwd (s : ℝ) (hs₁ : s ∈ limitTimes r.T) (hs₂ : s ∈ (r.pastPair c x₀).times)
    (y : (r.pastPair c x₀).flow.Slice ⟨s, hs₂⟩) : r.pair.flow.Slice ⟨s, hs₁⟩ :=
  Subtype.mk (r.toM y.val.val.val) (eq_univ_iff_forall.1 (r.support_μ_eq_univ _) _)

theorem edist_sliceFwd_eq (s : ℝ) (hs₁ : s ∈ limitTimes r.T)
    (hs₂ : s ∈ (r.pastPair c x₀).times) (x y : r.pair.flow.Slice ⟨s, hs₁⟩) :
    edist (r.sliceFwd x₀ s hs₁ hs₂ x) (r.sliceFwd x₀ s hs₁ hs₂ y) = (c : ℝ≥0∞) *
      riemannianEDistOf (S.g r.j ((s - -((c : ℝ) ^ 2 * r.t₀)) / (c : ℝ) ^ 2))
        (r.toM x.val) (r.toM y.val) :=
  rfl

theorem edist_pair_slice_eq (s : ℝ) (hs₁ : s ∈ limitTimes r.T)
    (x y : r.pair.flow.Slice ⟨s, hs₁⟩) :
    edist x y = riemannianEDistOf (r.metric s) (r.toM x.val) (r.toM y.val) :=
  rfl

omit [NeZero c] in
theorem edist_scaled_eq (hc : (c : ℝ) ^ 2 = r.c) (s : ℝ) (p q : S.M r.j) :
    (c : ℝ≥0∞) * riemannianEDistOf (S.g r.j ((s - -((c : ℝ) ^ 2 * r.t₀)) / (c : ℝ) ^ 2)) p q =
      riemannianEDistOf (r.metric s) p q := by
  rw [r.preTime_eq hc]
  change _ = riemannianEDistOf (scaleMetric r.c r.c_pos (S.g r.j (r.t₀ + s / r.c))) p q
  rw [edistOf_scale, ← hc, Real.sqrt_sq (NNReal.coe_nonneg c), ENNReal.ofReal_coe_nnreal]

end RowChoice

end SmoothSeq

end RicciFlow.Bamler.Structure
