/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.BlowdownWindowCompactness
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.SupportRecognition
import RicciFlow.Bamler.MetricFlow.PairIntrinsicWithin
import RicciFlow.Bamler.MetricFlow.PairIntrinsicIsometry

/-! # Compactness for the strict pointed past used in the tangent-flow definition -/

noncomputable section
open Set Filter MeasureTheory Bamler Bamler.MetricFlow Bamler.MetricFlowPair
open scoped Topology NNReal ENNReal
namespace BryantBlueprint.SphericalEnd
universe u
variable {I : Set ℝ} (F : MetricFlow.{u} I) (t : I) (ht : Iic (t : ℝ) ⊆ I)
  (l : ℝ≥0) [NeZero l] (x : F.Slice t)

include ht in
theorem closedWindow_subset_rescaled_past (T : ℝ) :
    Icc (-T) 0 ⊆ parabolicTimes (I ∩ Iic (t : ℝ)) l (-((l : ℝ)^2 * (t : ℝ))) := by
  have hw : Icc ((t : ℝ) - T / (l : ℝ)^2) (t : ℝ) ⊆ I :=
    fun _ h => ht h.2
  rw [← tangentWindow_eq_Icc (c := l) hw]
  exact tangentWindow_subset_domain ..

/-- The same pointed rescalings appearing in `MetricFlow.IsTangentFlowAlong`,
restricted to the finite ambient window. -/
abbrev actualBlowdownPair (T : ℝ) : MetricFlowPair.{u} (Icc (-T) 0) :=
  (F.rescaledPointedPair t x l).restrict (closedWindow_subset_rescaled_past t ht l T)

private def ambientRegularInclusion {T : ℝ} (s : (actualBlowdownPair F t ht l x T).times) :
    (actualBlowdownPair F t ht l x T).flow.Slice s →
      (closedBlowdownFlow F t ht l T).Slice ⟨s, s.2.1⟩ := fun z => ⟨z.val.val⟩

private theorem ambientRegularInclusion_isometry {T : ℝ}
    (s : (actualBlowdownPair F t ht l x T).times) :
    Isometry (ambientRegularInclusion F t ht l x s) := fun _ _ => rfl

private theorem scaled_map_inclusion {X Y : Type u} [MetricSpace X] [MetricSpace Y]
    [MeasurableSpace X] [MeasurableSpace Y] [BorelSpace X] [BorelSpace Y]
    (j : X → Y) (hj : Measurable j) (μ : Measure X) (ν : Measure Y)
    (h : μ.map j = ν) :
    (μ.map (ScaledMetric.mk : X → ScaledMetric l X)).map
      (fun z => (ScaledMetric.mk (j z.val) : ScaledMetric l Y)) =
    ν.map (ScaledMetric.mk : Y → ScaledMetric l Y) := by
  subst ν
  exact (Measure.map_map (ScaledMetric.measurable_mk.comp (hj.comp ScaledMetric.measurable_val))
    ScaledMetric.measurable_mk).trans (Measure.map_map ScaledMetric.measurable_mk hj).symm

private theorem transported_pole_kernel {s v : I} (hs : s ≤ t) (h : v = t) (hv : s ≤ v) :
    F.kernel s v hv (h.symm ▸ x) = F.kernel s t hs x := by
  subst v
  rfl

/-- The closed Dirac support model and the original strict pointed past agree
on every actual time of the latter, including their full kernel rows. -/
def actualBlowdownPair_closed_isometry {T : ℝ} (hT : 0 ≤ T) :
    (actualBlowdownPair F t ht l x T).AEIsometry (closedBlowdownPair F t ht l x hT) := by
  let P := actualBlowdownPair F t ht l x T
  let B := closedBlowdownFlow F t ht l T
  let b : ℝ := -((l : ℝ)^2 * (t : ℝ))
  let T₀ : Icc (-T) 0 := ⟨0, neg_nonpos.mpr hT, le_rfl⟩
  have hmax : IsGreatest (Icc (-T) 0) 0 := ⟨T₀.2, fun _ h => h.2⟩
  let v : parabolicTimes I l b := ⟨0, closedWindow_subset_rescaled_domain t ht l T T₀.2⟩
  have hv : parabolicPreTime v = t := by
    apply Subtype.ext
    change (0 - -((l : ℝ)^2 * (t : ℝ))) / (l : ℝ)^2 = (t : ℝ)
    rw [sub_neg_eq_add, zero_add, mul_div_cancel_left₀ _ (sq_scale_pos (c := l)).ne']
  let pre (s : P.times) : (F.pointedPastPair t x).times :=
    parabolicPreTime (I := (F.pointedPastPair t x).times) (c := l) (t₀ := b) ⟨s, s.2.2⟩
  let inc := ambientRegularInclusion F t ht l x (T := T)
  apply aeIsometry_of_pushed_rows P (B.conjugateHeatKernelOfGreatest hmax
    (closedBlowdownPole F t ht l x hT)) inc (ambientRegularInclusion_isometry F t ht l x)
  · intro s
    let u : parabolicTimes I l b := ⟨s, closedWindow_subset_rescaled_domain t ht l T s.2.1⟩
    have hlt : (pre s : ℝ) < (t : ℝ) := (pre s).2.2
    have hs : u ≤ v := s.2.1.2
    rw [B.conjugateHeatKernelOfGreatest_probability]
    change _ = (F.parabolicRescale l b).kernel u v hs
      (F.parabolicRescaleEquiv l b v (hv.symm ▸ x))
    rw [F.parabolicRescale_kernel_apply, transported_pole_kernel F t x hlt.le hv]
    exact scaled_map_inclusion l Subtype.val measurable_subtype_coe _ _
      (F.map_pointedPastPair_probability t x (pre s))
  · intro s u hsu z
    let s' : parabolicTimes ((F.pointedPastPair t x).times) l b := ⟨s, s.2.2⟩
    let u' : parabolicTimes ((F.pointedPastPair t x).times) l b := ⟨u, u.2.2⟩
    let s₁ : parabolicTimes I l b := ⟨s, closedWindow_subset_rescaled_domain t ht l T s.2.1⟩
    let u₁ : parabolicTimes I l b := ⟨u, closedWindow_subset_rescaled_domain t ht l T u.2.1⟩
    let G := (F.pointedPastPair t x).flow
    change ((G.parabolicRescale l b).kernel s' u' hsu
      (G.parabolicRescaleEquiv l b u' z.val)).map _ =
      (F.parabolicRescale l b).kernel s₁ u₁ hsu (F.parabolicRescaleEquiv l b u₁ z.val.val)
    exact (congrArg (Measure.map (inc s))
      (G.parabolicRescale_kernel_apply (s' := s') (t' := u') l b hsu z.val)).trans
      ((scaled_map_inclusion l Subtype.val measurable_subtype_coe _ _
        (F.supportFlow_map_kernel _ _ _ z.val)).trans
        (F.parabolicRescale_kernel_apply (s' := s₁) (t' := u₁) l b hsu z.val.val).symm)

omit l [NeZero l] in
/-- The actual rescalings of the strict pointed past, at any prescribed sequence
of scales, have intrinsic measured limits on each individual closed window.
The extracted representative contains a genuine singleton vertex at time zero. -/
theorem exists_actualBlowdownWindow_limit {H : ℝ≥0} (hF : F.IsHConcentrated H)
    (l : ℕ → ℝ≥0) [∀ n, NeZero (l n)] {T : ℝ} (hT : 0 < T)
    {S : Set ℝ} (hS : S.Countable) (hSI : S ⊆ Icc (-T) 0) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∃ Q : MetricFlowPair.{u} (Icc (-T) 0),
      Q.HasSingletonSlice 0 ∧ S ⊆ Q.times ∧ Q.flow.IsHConcentrated H ∧
      (∀ v, Q.conjugate.variance v ≤ ENNReal.ofReal ((H : ℝ) * -(v : ℝ))) ∧
      Tendsto (fun n => fDistance (actualBlowdownPair F t ht (l (σ n)) x T) Q ∅)
        atTop (𝓝 0) := by
  obtain ⟨σ,hσ,Q,h0,hSQ,hQ,hv,C,hC⟩ :=
    exists_closedBlowdownWindow_limit F t ht hF x l hT hS hSI
  refine ⟨σ,hσ,Q,h0,hSQ,hQ,hv,?_⟩
  exact hC.tendsto_fDistance.congr fun n =>
    ((actualBlowdownPair_closed_isometry F t ht (l (σ n)) x hT.le).fDistance_eq_left
      (empty_subset _) Q).symm

end BryantBlueprint.SphericalEnd
