/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Box27RowRescaleSupport
import RicciFlow.Bamler.MetricFlow.InstantMixingFamily

/-! # The rescaled row is the rescaled pair of the past

`Box27RowRescaleIdentStatement` (`Box27RowClose.lean`) is proved here as `box27RowRescaleIdent`.
On a window `W` of both time domains, the identity of `M_j` is an almost-always isometry
(`RowChoice.rowRescaleAEIsometry`) from the support pair of the `λ`-rescaled row about
`(x_j, t_j)` to the `λ`-rescaling about `t_j` of the pair of the past of `x_j`, defined at every
time of `W`; such an isometry preserves `d_𝔽` with `J = ∅` (`AEIsometry.fDistance_eq_left`).
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.Evolving.Pseudolocality
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair Bamler.MetricFlow
open scoped Topology ENNReal NNReal Manifold ContDiff

namespace RicciFlow.Bamler.Structure

attribute [local instance] RicciFlow.Analysis.Heat.SmoothKernel.borelOf

section Generic

variable {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]

/-- An equivalence multiplying distances by `c` is an isometry onto the `c`-rescaled copy. -/
def isometryEquivScaled (c : ℝ≥0) (e : X ≃ Y) (h : ∀ x y, edist x y = c * edist (e x) (e y)) :
    X ≃ᵢ ScaledMetric c Y where
  toEquiv := e.trans (ScaledMetric.equiv c Y)
  isometry_toFun x y := (h x y).symm

@[simp] theorem isometryEquivScaled_apply_val (c : ℝ≥0) (e : X ≃ Y)
    (h : ∀ x y, edist x y = c * edist (e x) (e y)) (x : X) :
    (isometryEquivScaled c e h x).val = e x :=
  rfl

end Generic

@[simp] theorem ofConjugateHeatFlowSupportSliceIsometry_apply {I : Set ℝ} {F : MetricFlow.{0} I}
    (μ : F.ConjugateHeatFlow) (t : I)
    (h : (μ.probability t : Measure (F.Slice t)).support = univ)
    (x : (ofConjugateHeatFlowSupport μ).flow.Slice t) :
    ofConjugateHeatFlowSupportSliceIsometry μ t h x = x.val :=
  rfl

@[simp] theorem ofConjugateHeatFlowSupportSliceIsometry_symm_val {I : Set ℝ}
    {F : MetricFlow.{0} I} (μ : F.ConjugateHeatFlow) (t : I)
    (h : (μ.probability t : Measure (F.Slice t)).support = univ) (y : F.Slice t) :
    ((ofConjugateHeatFlowSupportSliceIsometry μ t h).symm y).val = y :=
  rfl

@[simp] theorem supportFlowSliceEquiv_symm_val {I : Set ℝ} (F : MetricFlow.{0} I) {s : I}
    (h : F.sliceSupport s = univ) (y : F.Slice s) :
    ((F.supportFlowSliceEquiv h).symm y).val = y :=
  rfl

namespace SmoothSeq

namespace RowChoice

variable {n : ℕ} [NeZero n] {S : SmoothSeq n} (r : S.RowChoice) {c : ℝ≥0} [NeZero c]
  (x₀ : (S.pair r.j).flow.Slice ⟨r.t₀, r.t₀_mem⟩)

/-- The slice of the rescaled pair of the past at a time of the window, as the support slices of
the original row, both of which are the whole slice. -/
def pastSliceIso (v : ((S.pair r.j).times ∩ Iio r.t₀ : Set ℝ)) :
    (r.pastFlow x₀).Slice v ≃ᵢ (S.rowFlow r.j).Slice ⟨v, v.2.1⟩ :=
  ((S.pair r.j).flow.supportFlowSliceEquiv (S.pair_sliceSupport_eq_univ r.j ⟨v, v.2.1⟩)).trans
    (ofConjugateHeatFlowSupportSliceIsometry (S.μ r.j) ⟨v, v.2.1⟩
      (S.support_μ_eq_univ r.j ⟨v, v.2.1⟩))

theorem toM_pastSliceIso_symm (v : ((S.pair r.j).times ∩ Iio r.t₀ : Set ℝ))
    (y : (S.rowFlow r.j).Slice ⟨v, v.2.1⟩) :
    r.toM ((r.pastSliceIso x₀ v).symm y).val.val = r.toM y :=
  rfl

/-- The identity of `M_j`, from the slice of the rescaled row at `s` to `λ` times the slice of the
row at the original time. -/
def midIso (hc : (c : ℝ) ^ 2 = r.c) (s : ℝ) (hs₁ : s ∈ limitTimes r.T)
    (v : ((S.pair r.j).times ∩ Iio r.t₀ : Set ℝ)) (hv : (v : ℝ) = (s - -((c : ℝ) ^ 2 * r.t₀)) /
      (c : ℝ) ^ 2) :
    r.flow.Slice ⟨s, hs₁⟩ ≃ᵢ ScaledMetric c ((S.rowFlow r.j).Slice ⟨v, v.2.1⟩) :=
  isometryEquivScaled c (Equiv.refl (S.M r.j)) fun x y => by
    change riemannianEDistOf (r.metric s) (r.toM x) (r.toM y) =
      (c : ℝ≥0∞) * riemannianEDistOf (S.g r.j v) (r.toM x) (r.toM y)
    rw [hv, r.edist_scaled_eq hc s]

/-- **The slice identification**: the identity of `M_j`, from `(M_j, λ d_{g_{t₀ + s/λ²}})` with
the support of `ν'_{y,0;s}` to `λ (M_j, d_{g_{t₀ + s/λ²}})` with the supports of `μ_j` and of
the kernels; all three supports are `M_j`. -/
def sliceIso (hc : (c : ℝ) ^ 2 = r.c) (s : ℝ) (hs₁ : s ∈ limitTimes r.T)
    (hs₂ : s ∈ (r.pastPair c x₀).times) :
    r.pair.flow.Slice ⟨s, hs₁⟩ ≃ᵢ (r.pastPair c x₀).flow.Slice ⟨s, hs₂⟩ :=
  (ofConjugateHeatFlowSupportSliceIsometry r.μ ⟨s, hs₁⟩ (r.support_μ_eq_univ ⟨s, hs₁⟩)).trans
    ((r.midIso hc s hs₁ (parabolicPreTime (⟨s, hs₂⟩ : (r.pastPair c x₀).times)) rfl).trans
      (ScaledMetric.congr c (r.pastSliceIso x₀ _).symm))

theorem toM_midIso (hc : (c : ℝ) ^ 2 = r.c) (s : ℝ) (hs₁ : s ∈ limitTimes r.T)
    (v : ((S.pair r.j).times ∩ Iio r.t₀ : Set ℝ)) (hv : (v : ℝ) = (s - -((c : ℝ) ^ 2 * r.t₀)) /
      (c : ℝ) ^ 2) (y : r.flow.Slice ⟨s, hs₁⟩) :
    r.toM (r.midIso hc s hs₁ v hv y).val = r.toM y :=
  rfl

theorem toM_midIso_apply (hc : (c : ℝ) ^ 2 = r.c) (s : ℝ) (hs₁ : s ∈ limitTimes r.T)
    (hs₂ : s ∈ (r.pastPair c x₀).times) (x : r.pair.flow.Slice ⟨s, hs₁⟩) :
    r.toM (r.midIso hc s hs₁ (parabolicPreTime (⟨s, hs₂⟩ : (r.pastPair c x₀).times)) rfl
      (ofConjugateHeatFlowSupportSliceIsometry r.μ ⟨s, hs₁⟩
        (r.support_μ_eq_univ ⟨s, hs₁⟩) x)).val = r.toM x.val :=
  (r.toM_midIso hc s hs₁ _ rfl _).trans
    (congrArg r.toM (ofConjugateHeatFlowSupportSliceIsometry_apply r.μ _ _ x))

theorem sliceIso_apply (hc : (c : ℝ) ^ 2 = r.c) (s : ℝ) (hs₁ : s ∈ limitTimes r.T)
    (hs₂ : s ∈ (r.pastPair c x₀).times) (x : r.pair.flow.Slice ⟨s, hs₁⟩) :
    r.sliceIso x₀ hc s hs₁ hs₂ x = ScaledMetric.mk ((r.pastSliceIso x₀ _).symm
      ((r.midIso hc s hs₁ (parabolicPreTime (⟨s, hs₂⟩ : (r.pastPair c x₀).times)) rfl)
        (ofConjugateHeatFlowSupportSliceIsometry r.μ ⟨s, hs₁⟩
          (r.support_μ_eq_univ ⟨s, hs₁⟩) x)).val) :=
  rfl

theorem pastVal_sliceIso (hc : (c : ℝ) ^ 2 = r.c) (s : ℝ) (hs₁ : s ∈ limitTimes r.T)
    (hs₂ : s ∈ (r.pastPair c x₀).times) (x : r.pair.flow.Slice ⟨s, hs₁⟩) :
    r.pastVal c x₀ ⟨s, hs₂⟩ (r.sliceIso x₀ hc s hs₁ hs₂ x) = r.toM x.val :=
  (congrArg (r.pastVal c x₀ ⟨s, hs₂⟩) (r.sliceIso_apply x₀ hc s hs₁ hs₂ x)).trans
    ((r.toM_pastSliceIso_symm x₀ _ _).trans (r.toM_midIso_apply x₀ hc s hs₁ hs₂ x))

theorem sliceIso_measurable (hc : (c : ℝ) ^ 2 = r.c) (s : ℝ) (hs₁ : s ∈ limitTimes r.T)
    (hs₂ : s ∈ (r.pastPair c x₀).times) : Measurable (r.sliceIso x₀ hc s hs₁ hs₂) :=
  (r.sliceIso x₀ hc s hs₁ hs₂).continuous.measurable

/-- Kernel measures at corresponding times. -/
theorem kernel_time_eq (hc : (c : ℝ) ^ 2 = r.c) {u v : ℝ} (hu : u ∈ (r.pastPair c x₀).times)
    (hv : v ∈ (r.pastPair c x₀).times) (p : S.M r.j) :
    conjugateKernelMeasure (S.g r.j) (S.K r.j) (r.t₀ + v / r.c) p (r.t₀ + u / r.c) =
      conjugateKernelMeasure (S.g r.j) (S.K r.j)
        (parabolicPreTime (⟨v, hv⟩ : (r.pastPair c x₀).times)) p
        (parabolicPreTime (⟨u, hu⟩ : (r.pastPair c x₀).times)) := by
  rw [r.coe_preTime_mk x₀ hc, r.coe_preTime_mk x₀ hc]

/-- **The rescaled row is almost-always isometric to the rescaled pair of the past**, on every
window of both time domains: the identity of `M_j` at every time of the window. -/
def rowRescaleAEIsometry (hc : (c : ℝ) ^ 2 = r.c)
    (hx : r.toM x₀.val = r.y) (W : Set ℝ)
    (hW : W ⊆ limitTimes r.T)
    (hW' : W ⊆ parabolicTimes (limitTimes (S.T r.j) ∩ Iic r.t₀) c (-((c : ℝ) ^ 2 * r.t₀))) :
    AEIsometry (r.pair.restrict hW) ((r.pastPair c x₀).restrict hW') where
  times := W
  subset_left _ hs := ⟨hs, hW hs⟩
  subset_right _ hs := ⟨hs, r.mem_pastPair_times x₀ hc (hW hs) (hW' hs)⟩
  null_left := by
    change volume ((W ∩ limitTimes r.T) \ W) = 0
    rw [sdiff_eq_empty.2 inter_subset_left, measure_empty]
  null_right := by
    change volume ((W ∩ (r.pastPair c x₀).times) \ W) = 0
    rw [sdiff_eq_empty.2 inter_subset_left, measure_empty]
  iso :=
    { slice := fun s => r.sliceIso x₀ hc s (hW s.2) (r.mem_pastPair_times x₀ hc (hW s.2) (hW' s.2))
      map_kernel := fun s t hst x => by
        have hs₂ := r.mem_pastPair_times x₀ hc (hW s.2) (hW' s.2)
        have ht₂ := r.mem_pastPair_times x₀ hc (hW t.2) (hW' t.2)
        apply (r.pastVal_measurableEmbedding c x₀ ⟨s, hs₂⟩).map_injective
        refine (Measure.map_map (r.pastVal_measurableEmbedding c x₀ _).measurable
          (r.sliceIso_measurable x₀ hc _ _ _)).trans ?_
        refine (congrArg (fun f => Measure.map f _)
          (funext (r.pastVal_sliceIso x₀ hc s (hW s.2) hs₂))).trans ?_
        refine (r.pair_map_kernel ⟨s, hW s.2⟩ ⟨t, hW t.2⟩ hst x).trans ?_
        refine Eq.trans ?_ (congrArg (fun y => ((r.pastPair c x₀).flow.kernel ⟨s, hs₂⟩ ⟨t, ht₂⟩
          hst y).map (r.pastVal c x₀ ⟨s, hs₂⟩)) (r.sliceIso_apply x₀ hc t (hW t.2) ht₂ x)).symm
        refine Eq.trans ?_ (r.pastPair_map_kernel c x₀ ⟨s, hs₂⟩ ⟨t, ht₂⟩ hst _).symm
        refine Eq.trans ?_ (congrArg (fun p => conjugateKernelMeasure (S.g r.j) (S.K r.j) _ p _)
          (r.toM_pastSliceIso_symm x₀ _ _)).symm
        refine (r.kernel_time_eq x₀ hc hs₂ ht₂ _).trans ?_
        exact congrArg (fun p => conjugateKernelMeasure (S.g r.j) (S.K r.j) _ p _)
          (r.toM_midIso_apply x₀ hc t (hW t.2) ht₂ x).symm }
  map_probability s := by
    have hs₂ := r.mem_pastPair_times x₀ hc (hW s.2) (hW' s.2)
    apply (r.pastVal_measurableEmbedding c x₀ ⟨s, hs₂⟩).map_injective
    refine (Measure.map_map (r.pastVal_measurableEmbedding c x₀ _).measurable
      (r.sliceIso_measurable x₀ hc _ _ _)).trans ?_
    refine (congrArg (fun f => Measure.map f _)
      (funext (r.pastVal_sliceIso x₀ hc s (hW s.2) hs₂))).trans ?_
    refine (r.pair_map_probability ⟨s, hW s.2⟩).trans ?_
    refine Eq.trans ?_ (r.pastPair_map_probability c x₀ ⟨s, hs₂⟩).symm
    rw [r.coe_preTime_mk x₀ hc, hx]

end RowChoice

end SmoothSeq

/-- **The rescaled row is the rescaled pair of the past** (`Box27RowRescaleIdentStatement`). -/
theorem box27RowRescaleIdent : Box27RowRescaleIdentStatement := by
  intro n _ Y₀ τ₀ Tinf L X j c _ d hd hdT W hW hW' Q
  exact ((L.rowAt X j c d hd hdT).rowRescaleAEIsometry (X (some j)).point rfl rfl W hW
    hW').fDistance_eq_left (empty_subset _) Q

end RicciFlow.Bamler.Structure

