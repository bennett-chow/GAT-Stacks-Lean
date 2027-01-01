/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.PairRescaling
import RicciFlow.Bamler.MetricFlow.PairIntrinsicDistance
import RicciFlow.Bamler.MetricFlow.SliceCongrComposition
import RicciFlow.MeasureTheory.WassersteinOne.PrimalDilation

/-!
# Scaling law of the F-distance under parabolic rescaling

Journal Definitions 5.5 and 5.7, Section 6.8. Under the time map `t ↦ c² t + t₀` with
distances multiplied by `c`, exceptional time sets have `c²` times the Lebesgue measure and all
ambient Wasserstein costs are multiplied by `c`. Hence the radius in Definition 5.5 scales by
`c`. This file proves the exact law

`d_F^{c² J + t₀}(X^{c,t₀}, Y^{c,t₀}) = c · d_F^J(X, Y)`

for the intrinsic distance `MetricFlowPair.fDistance`, with the retained set transformed by the
same time map. The journal convention `X^{-T,λ}` is the case `t₀ = -λ² T`, giving the retained
set `λ² (J - T)`. The same exact law holds for the distance within a correspondence and its
rescaling (`Correspondence.fDistanceWithin_parabolicRescale`), for arbitrary indexed families.

The proof transports actual correspondences and actual admissible comparisons in both
directions. `Correspondence.parabolicRescale` rescales every ambient slice by `c`;
`Correspondence.parabolicPullback` pulls a correspondence of the rescaled flows back to the
original flows, with ambient slices rescaled by `c⁻¹`. Exceptional sets are the exact images
(preimages) under the time map, and the couplings are the actual couplings transported by the
slice identifications. No distance identity is assumed.
-/

open MeasureTheory MeasureTheory.ProbabilityMeasure ProbabilityTheory Set
open scoped ENNReal NNReal

universe u v w

noncomputable section

namespace Bamler.MetricFlow

/-- The inverse of a nonzero scale is nonzero. -/
theorem neZero_inv_scale (c : ℝ≥0) [NeZero c] : NeZero c⁻¹ := ⟨inv_ne_zero (NeZero.ne c)⟩

attribute [local instance] neZero_inv_scale

/-- Three successive measurable pushforwards of a probability measure compose. -/
private theorem probabilityMeasure_map_map_map {X Y Z W : Type*} [MeasurableSpace X]
    [MeasurableSpace Y] [MeasurableSpace Z] [MeasurableSpace W] (μ : ProbabilityMeasure X)
    {f : X → Y} {g : Y → Z} {h : Z → W} (hf : Measurable f) (hg : Measurable g)
    (hh : Measurable h) : ((μ.map f).map g).map h = μ.map (h ∘ g ∘ f) := by
  rw [ProbabilityMeasure.map_map _ hg hf, ProbabilityMeasure.map_map _ hh (hg.comp hf)]

namespace Correspondence

variable {ι : Type w} {I : ι → Set ℝ} {F : ∀ i, MetricFlow.{u} (I i)} {A : Set ℝ}
  (c : ℝ≥0) [NeZero c] (t₀ : ℝ)

section Rescale

/-- Rescale an actual correspondence: every ambient slice is rescaled by `c`, every embedding
time domain is transported by `t ↦ c² t + t₀`, and every slice embedding is the original one. -/
def parabolicRescale (C : Correspondence.{u, v} F A) :
    Correspondence.{u, v} (fun i => (F i).parabolicRescale c t₀) (parabolicTimes A c t₀) where
  Space t' := ScaledMetric c (C.Space (parabolicPreTime t'))
  metric _ := inferInstance
  times i := parabolicTimes (C.times i) c t₀
  subset_domain i := parabolicTimes_mono (C.subset_domain i)
  subset_ambient i := parabolicTimes_mono (C.subset_ambient i)
  embedding i t' x := ScaledMetric.mk (C.embedding i (parabolicPreTime t') x.val)
  isometry_embedding i t' x y :=
    congrArg (fun z => (c : ℝ≥0∞) * z)
      ((C.isometry_embedding i (parabolicPreTime t')) x.val y.val)

/-- The rescaled correspondence embeds each flow exactly at the rescaled embedding times. -/
@[simp] theorem parabolicRescale_times (C : Correspondence.{u, v} F A) (i : ι) :
    (C.parabolicRescale c t₀).times i = parabolicTimes (C.times i) c t₀ := rfl

/-- Full definition of the rescaled correspondence on a rescaled set. -/
theorem IsFullyDefinedOn.parabolicRescale {C : Correspondence.{u, v} F A} {J : Set ℝ}
    (h : C.IsFullyDefinedOn J) :
    (C.parabolicRescale c t₀).IsFullyDefinedOn (parabolicTimes J c t₀) :=
  fun i => parabolicTimes_mono (h i)

/-- Every rescaled kernel transport cost is `c` times the original kernel transport cost at the
original times and points. -/
theorem parabolicRescale_kernelTransportCost (C : Correspondence.{u, v} F A) (i j : ι)
    (s' t' : (C.parabolicRescale c t₀).commonTimes i j) (hst : s' ≤ t')
    (p : ((F i).parabolicRescale c t₀).Slice ((C.parabolicRescale c t₀).leftTime i j t') ×
      ((F j).parabolicRescale c t₀).Slice ((C.parabolicRescale c t₀).rightTime i j t')) :
    (C.parabolicRescale c t₀).kernelTransportCost i j s' t' hst p =
      c * C.kernelTransportCost i j (parabolicPreTime (I := C.commonTimes i j) s')
        (parabolicPreTime (I := C.commonTimes i j) t') (parabolicPreTime_le_iff.mpr hst)
        (p.1.val, p.2.val) := by
  unfold kernelTransportCost
  have hmap (k : ι) (s t : (C.parabolicRescale c t₀).times k) (h : s ≤ t)
      (x : ((F k).parabolicRescale c t₀).Slice ⟨t, (C.parabolicRescale c t₀).subset_domain k t.2⟩) :
      ((((F k).parabolicRescale c t₀).kernelProbability
          ⟨s, (C.parabolicRescale c t₀).subset_domain k s.2⟩
          ⟨t, (C.parabolicRescale c t₀).subset_domain k t.2⟩ h x).map
        ((C.parabolicRescale c t₀).embedding k s)) =
        (((F k).kernelProbability ⟨_, C.subset_domain k (parabolicPreTime s).2⟩
          ⟨_, C.subset_domain k (parabolicPreTime t).2⟩ (parabolicPreTime_le_iff.mpr h)
          x.val).map (C.embedding k (parabolicPreTime s))).map
          (ScaledMetric.measurableEquiv c (C.Space ⟨_, C.subset_ambient k
            (parabolicPreTime s).2⟩)) := by
    apply Subtype.ext
    change Measure.map ((C.parabolicRescale c t₀).embedding k s)
        (((F k).parabolicRescale c t₀).kernel _ _ h
          ((F k).parabolicRescaleEquiv c t₀ ⟨t, (C.parabolicRescale c t₀).subset_domain k t.2⟩
            x.val)) =
      Measure.map (ScaledMetric.measurableEquiv c _)
        (Measure.map (C.embedding k (parabolicPreTime s)) ((F k).kernel
          ⟨_, C.subset_domain k (parabolicPreTime s).2⟩
          ⟨_, C.subset_domain k (parabolicPreTime t).2⟩ (parabolicPreTime_le_iff.mpr h) x.val))
    rw [parabolicRescale_kernel_apply, Measure.map_map
      ((C.parabolicRescale c t₀).measurable_embedding k s) (MeasurableEquiv.measurable _),
      Measure.map_map (MeasurableEquiv.measurable _) (C.measurable_embedding k _)]
    rfl
  rw [hmap i ⟨s', s'.2.1⟩ ⟨t', t'.2.1⟩ hst p.1, hmap j ⟨s', s'.2.2⟩ ⟨t', t'.2.2⟩ hst p.2]
  exact wassersteinOnePrimal_map_dilation _ (NeZero.ne c) (fun _ _ => rfl) _ _

variable {C : Correspondence.{u, v} F A} {i j : ι}
  {μ : (F i).ConjugateHeatFlow} {ν : (F j).ConjugateHeatFlow} {J : Set ℝ} {r : ℝ}

/-- Rescale an actual admissible comparison. The exceptional set is the rescaled exceptional
set, the retained set is the rescaled retained set, the radius is multiplied by `c`, and every
coupling is the original coupling transported by the slice identifications. -/
def AdmissibleComparison.parabolicRescale (D : C.AdmissibleComparison i j μ ν J r) :
    (C.parabolicRescale c t₀).AdmissibleComparison i j (μ.parabolicRescale (F i) c t₀)
      (ν.parabolicRescale (F j) c t₀) (parabolicTimes J c t₀) (c * r) where
  positive := mul_pos (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr (NeZero.ne c))) D.positive
  exceptional := parabolicTimes D.exceptional c t₀
  measurable_exceptional := nullMeasurableSet_parabolicTimes D.measurable_exceptional
  exceptional_subset := parabolicTimes_mono D.exceptional_subset
  retained := parabolicTimes_mono D.retained
  defined := parabolicTimes_mono D.defined
  coupling t' := (D.coupling (parabolicPreTime (I := A \ D.exceptional) t')).map
    (((F i).parabolicRescaleEquiv c t₀ _).prodCongr ((F j).parabolicRescaleEquiv c t₀ _))
  isCoupling t' := (D.isCoupling (parabolicPreTime (I := A \ D.exceptional) t')).map
    (MeasurableEquiv.measurable _) (MeasurableEquiv.measurable _)
  volume_le := by
    rw [volume_parabolicTimes]
    calc ENNReal.ofReal ((c : ℝ) ^ 2) * volume D.exceptional
        ≤ ENNReal.ofReal ((c : ℝ) ^ 2) * ENNReal.ofReal (r ^ 2) := mul_le_mul_right D.volume_le _
      _ = ENNReal.ofReal (((c : ℝ) * r) ^ 2) := by
        rw [← ENNReal.ofReal_mul (sq_nonneg _), mul_pow]
  kernel_cost_le s' t' hst := by
    refine (lintegral_map_equiv _ _).trans_le ?_
    refine (lintegral_congr fun p =>
      parabolicRescale_kernelTransportCost c t₀ C i j _ _ hst _).trans_le ?_
    refine (lintegral_const_mul' _ _ ENNReal.coe_ne_top).trans_le ?_
    refine (mul_le_mul_right (D.kernel_cost_le (parabolicPreTime (I := A \ D.exceptional) s')
      (parabolicPreTime (I := A \ D.exceptional) t') (parabolicPreTime_le_iff.mpr hst)) _).trans_eq
      ?_
    rw [ENNReal.ofReal_mul c.coe_nonneg, ENNReal.ofReal_coe_nnreal]

/-- The rescaled comparison has exactly the rescaled exceptional set. -/
@[simp] theorem AdmissibleComparison.parabolicRescale_exceptional
    (D : C.AdmissibleComparison i j μ ν J r) :
    (D.parabolicRescale c t₀).exceptional = parabolicTimes D.exceptional c t₀ := rfl

/-- The within-correspondence distance of the rescaled correspondence, retaining the rescaled
set, is at most `c` times the original within-correspondence distance. -/
theorem fDistanceWithin_parabolicRescale_le :
    (C.parabolicRescale c t₀).fDistanceWithin i j (μ.parabolicRescale (F i) c t₀)
      (ν.parabolicRescale (F j) c t₀) (parabolicTimes J c t₀) ≤
      c * C.fDistanceWithin i j μ ν J := by
  simp only [fDistanceWithin, ENNReal.mul_iInf_of_ne (ENNReal.coe_ne_zero.mpr (NeZero.ne c))
    ENNReal.coe_ne_top]
  refine le_iInf fun r => le_iInf fun ⟨D⟩ => ?_
  rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul c.coe_nonneg]
  exact fDistanceWithin_le_of_comparison (D.parabolicRescale c t₀)

end Rescale

section Pullback

variable {A' : Set ℝ}

/-- Pull a correspondence of the rescaled flows back to the original flows over an ambient time
set `B` whose rescaled times are exactly the ambient times `A'`. Every ambient slice is rescaled
by `c⁻¹`, every original slice is identified with its rescaled slice at the corresponding time,
and every embedding is the given one. -/
def parabolicPullback (C' : Correspondence.{u, v} (fun i => (F i).parabolicRescale c t₀) A')
    (B : Set ℝ) (hB : ∀ t, t ∈ B ↔ (c : ℝ) ^ 2 * t + t₀ ∈ A') :
    Correspondence.{u, v} F B where
  Space t := ScaledMetric c⁻¹ (C'.Space ⟨(c : ℝ) ^ 2 * t + t₀, (hB t).mp t.2⟩)
  metric _ := inferInstance
  times i := (fun t => (c : ℝ) ^ 2 * t + t₀) ⁻¹' C'.times i
  subset_domain i _ ht := add_mem_parabolicTimes_iff.mp (C'.subset_domain i ht)
  subset_ambient i t ht := (hB t).mpr (C'.subset_ambient i ht)
  embedding i t x := ScaledMetric.mk (C'.embedding i ⟨_, t.2⟩
    ((F i).parabolicPostEquiv c t₀ ⟨t, add_mem_parabolicTimes_iff.mp (C'.subset_domain i t.2)⟩ x))
  isometry_embedding i t x y := by
    have ht : (t : ℝ) ∈ I i := add_mem_parabolicTimes_iff.mp (C'.subset_domain i t.2)
    have h₁ := (C'.isometry_embedding i ⟨_, t.2⟩) ((F i).parabolicPostEquiv c t₀ ⟨t, ht⟩ x)
      ((F i).parabolicPostEquiv c t₀ ⟨t, ht⟩ y)
    have h₂ := (F i).edist_parabolicPostEquiv c t₀ ⟨t, ht⟩ x y
    calc _ = ((c⁻¹ : ℝ≥0) : ℝ≥0∞) * edist ((F i).parabolicPostEquiv c t₀ ⟨t, ht⟩ x)
          ((F i).parabolicPostEquiv c t₀ ⟨t, ht⟩ y) := congrArg (fun z => _ * z) h₁
      _ = ((c⁻¹ : ℝ≥0) : ℝ≥0∞) * (c * edist x y) := congrArg (fun z => _ * z) h₂
      _ = edist x y := by
        rw [← mul_assoc, ← ENNReal.coe_mul, inv_mul_cancel₀ (NeZero.ne c), ENNReal.coe_one,
          one_mul]

/-- The pulled-back correspondence embeds each flow exactly at the preimage times. -/
@[simp] theorem parabolicPullback_times
    (C' : Correspondence.{u, v} (fun i => (F i).parabolicRescale c t₀) A')
    (B : Set ℝ) (hB : ∀ t, t ∈ B ↔ (c : ℝ) ^ 2 * t + t₀ ∈ A') (i : ι) :
    (C'.parabolicPullback c t₀ B hB).times i = (fun t => (c : ℝ) ^ 2 * t + t₀) ⁻¹' C'.times i :=
  rfl

/-- Every pulled-back kernel transport cost is `c⁻¹` times the given kernel transport cost at the
corresponding times and points. -/
theorem parabolicPullback_kernelTransportCost
    (C' : Correspondence.{u, v} (fun i => (F i).parabolicRescale c t₀) A')
    (B : Set ℝ) (hB : ∀ t, t ∈ B ↔ (c : ℝ) ^ 2 * t + t₀ ∈ A') (i j : ι)
    (s t : (C'.parabolicPullback c t₀ B hB).commonTimes i j) (hst : s ≤ t)
    (p : (F i).Slice ((C'.parabolicPullback c t₀ B hB).leftTime i j t) ×
      (F j).Slice ((C'.parabolicPullback c t₀ B hB).rightTime i j t)) :
    (C'.parabolicPullback c t₀ B hB).kernelTransportCost i j s t hst p =
      c⁻¹ * C'.kernelTransportCost i j ⟨_, s.2⟩ ⟨_, t.2⟩
        (parabolicPostTime_le_parabolicPostTime c t₀
          (show (⟨s, (C'.parabolicPullback c t₀ B hB).subset_domain i s.2.1⟩ : I i) ≤
            ⟨t, (C'.parabolicPullback c t₀ B hB).subset_domain i t.2.1⟩ from hst))
        ((F i).parabolicPostEquiv c t₀ _ p.1, (F j).parabolicPostEquiv c t₀ _ p.2) := by
  unfold kernelTransportCost
  have hmap (k : ι) (s t : (C'.parabolicPullback c t₀ B hB).times k) (h : s ≤ t)
      (x : (F k).Slice ⟨t, (C'.parabolicPullback c t₀ B hB).subset_domain k t.2⟩) :
      (((F k).kernelProbability ⟨s, (C'.parabolicPullback c t₀ B hB).subset_domain k s.2⟩
          ⟨t, (C'.parabolicPullback c t₀ B hB).subset_domain k t.2⟩ h x).map
        ((C'.parabolicPullback c t₀ B hB).embedding k s)) =
        ((((F k).parabolicRescale c t₀).kernelProbability
          (parabolicPostTime ⟨s, (C'.parabolicPullback c t₀ B hB).subset_domain k s.2⟩)
          (parabolicPostTime ⟨t, (C'.parabolicPullback c t₀ B hB).subset_domain k t.2⟩)
          (parabolicPostTime_le_parabolicPostTime c t₀ h)
          ((F k).parabolicPostEquiv c t₀ _ x)).map (C'.embedding k ⟨_, s.2⟩)).map
          (ScaledMetric.measurableEquiv c⁻¹ (C'.Space ⟨_, C'.subset_ambient k s.2⟩)) := by
    rw [(F k).parabolicRescale_kernelProbability_postTime c t₀ h x]
    refine Eq.symm (probabilityMeasure_map_map_map _ ?_ ?_ ?_)
    exacts [MeasurableEquiv.measurable _, C'.measurable_embedding k _,
      MeasurableEquiv.measurable _]
  rw [hmap i ⟨s, s.2.1⟩ ⟨t, t.2.1⟩ hst p.1, hmap j ⟨s, s.2.2⟩ ⟨t, t.2.2⟩ hst p.2]
  exact wassersteinOnePrimal_map_dilation _ (inv_ne_zero (NeZero.ne c)) (fun _ _ => rfl) _ _

/-- The pulled-back kernel transport cost at the pulled-back points of a pair of rescaled points
is `c⁻¹` times the given cost at that pair. -/
theorem parabolicPullback_kernelTransportCost_symm
    (C' : Correspondence.{u, v} (fun i => (F i).parabolicRescale c t₀) A')
    (B : Set ℝ) (hB : ∀ t, t ∈ B ↔ (c : ℝ) ^ 2 * t + t₀ ∈ A') (i j : ι)
    (s t : (C'.parabolicPullback c t₀ B hB).commonTimes i j) (hst : s ≤ t)
    (p : ((F i).parabolicRescale c t₀).Slice
        (parabolicPostTime ((C'.parabolicPullback c t₀ B hB).leftTime i j t)) ×
      ((F j).parabolicRescale c t₀).Slice
        (parabolicPostTime ((C'.parabolicPullback c t₀ B hB).rightTime i j t))) :
    (C'.parabolicPullback c t₀ B hB).kernelTransportCost i j s t hst
        (((F i).parabolicPostEquiv c t₀ _).symm p.1, ((F j).parabolicPostEquiv c t₀ _).symm p.2) =
      c⁻¹ * C'.kernelTransportCost i j ⟨_, s.2⟩ ⟨_, t.2⟩
        (parabolicPostTime_le_parabolicPostTime c t₀
          (show (⟨s, (C'.parabolicPullback c t₀ B hB).subset_domain i s.2.1⟩ : I i) ≤
            ⟨t, (C'.parabolicPullback c t₀ B hB).subset_domain i t.2.1⟩ from hst)) p := by
  rw [parabolicPullback_kernelTransportCost, MeasurableEquiv.apply_symm_apply,
    MeasurableEquiv.apply_symm_apply]
  rfl

variable {C' : Correspondence.{u, v} (fun i => (F i).parabolicRescale c t₀) A'} {i j : ι}
  {μ : (F i).ConjugateHeatFlow} {ν : (F j).ConjugateHeatFlow} {J' K : Set ℝ} {r : ℝ}

/-- Pull an actual admissible comparison of the rescaled flows back to the original flows. The
exceptional set is the exact preimage of the given one under `t ↦ c² t + t₀`, the radius is
multiplied by `c⁻¹`, and every coupling is the given coupling transported by the inverse slice
identifications. Any set `K` whose rescaled times are retained is retained. -/
def AdmissibleComparison.parabolicPullback
    (D : C'.AdmissibleComparison i j (μ.parabolicRescale (F i) c t₀)
      (ν.parabolicRescale (F j) c t₀) J' r)
    (B : Set ℝ) (hB : ∀ t, t ∈ B ↔ (c : ℝ) ^ 2 * t + t₀ ∈ A')
    (hK : ∀ t ∈ K, (c : ℝ) ^ 2 * t + t₀ ∈ J') :
    (C'.parabolicPullback c t₀ B hB).AdmissibleComparison i j μ ν K (c⁻¹ * r) where
  positive := mul_pos (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr (inv_ne_zero (NeZero.ne c))))
    D.positive
  exceptional := (fun t => (c : ℝ) ^ 2 * t + t₀) ⁻¹' D.exceptional
  measurable_exceptional := Real.nullMeasurableSet_preimage_affine (sq_scale_pos (c := c)).ne' t₀
    D.measurable_exceptional
  exceptional_subset t ht := (hB t).mpr (D.exceptional_subset ht)
  retained t ht := ⟨(hB t).mpr (D.retained (hK t ht)).1, (D.retained (hK t ht)).2⟩
  defined t ht := D.defined ⟨(hB t).mp ht.1, ht.2⟩
  coupling t := (D.coupling ⟨_, (hB t).mp t.2.1, t.2.2⟩).map
    (((F i).parabolicPostEquiv c t₀ ⟨t, add_mem_parabolicTimes_iff.mp
        (C'.subset_domain i (D.defined ⟨(hB t).mp t.2.1, t.2.2⟩).1)⟩).symm.prodCongr
      ((F j).parabolicPostEquiv c t₀ ⟨t, add_mem_parabolicTimes_iff.mp
        (C'.subset_domain j (D.defined ⟨(hB t).mp t.2.1, t.2.2⟩).2)⟩).symm)
  isCoupling t := by
    have h := (D.isCoupling ⟨_, (hB t).mp t.2.1, t.2.2⟩).map
      ((F i).parabolicPostEquiv c t₀ ⟨t, add_mem_parabolicTimes_iff.mp
        (C'.subset_domain i (D.defined ⟨(hB t).mp t.2.1, t.2.2⟩).1)⟩).symm.measurable
      ((F j).parabolicPostEquiv c t₀ ⟨t, add_mem_parabolicTimes_iff.mp
        (C'.subset_domain j (D.defined ⟨(hB t).mp t.2.1, t.2.2⟩).2)⟩).symm.measurable
    exact ⟨h.fst_eq.trans (μ.map_symm_parabolicRescale_probability_postTime (F i) c t₀ _),
      h.snd_eq.trans (ν.map_symm_parabolicRescale_probability_postTime (F j) c t₀ _)⟩
  volume_le := by
    rw [Real.volume_preimage_affine (sq_scale_pos (c := c)).ne', abs_of_pos
      (inv_pos.mpr (sq_scale_pos (c := c)))]
    calc ENNReal.ofReal ((c : ℝ) ^ 2)⁻¹ * volume D.exceptional
        ≤ ENNReal.ofReal ((c : ℝ) ^ 2)⁻¹ * ENNReal.ofReal (r ^ 2) := mul_le_mul_right D.volume_le _
      _ = ENNReal.ofReal ((((c⁻¹ : ℝ≥0) : ℝ) * r) ^ 2) := by
        rw [← ENNReal.ofReal_mul (inv_nonneg.mpr (sq_nonneg _)), mul_pow, NNReal.coe_inv, inv_pow]
  kernel_cost_le s t hst := by
    refine (lintegral_map_equiv _ _).trans_le ?_
    have hst' : (⟨_, (hB s).mp s.2.1, s.2.2⟩ : (A' \ D.exceptional : Set ℝ)) ≤
        ⟨_, (hB t).mp t.2.1, t.2.2⟩ := by
      have h : (s : ℝ) ≤ t := hst
      change (c : ℝ) ^ 2 * (s : ℝ) + t₀ ≤ (c : ℝ) ^ 2 * (t : ℝ) + t₀
      exact add_le_add_left (mul_le_mul_of_nonneg_left h (sq_nonneg _)) _
    refine (lintegral_congr fun p =>
      parabolicPullback_kernelTransportCost_symm c t₀ C' B hB i j
        ⟨s, D.defined ⟨(hB s).mp s.2.1, s.2.2⟩⟩ ⟨t, D.defined ⟨(hB t).mp t.2.1, t.2.2⟩⟩ hst
        p).trans_le ?_
    refine (lintegral_const_mul' _ _ ENNReal.coe_ne_top).trans_le ?_
    refine (mul_le_mul_right (D.kernel_cost_le _ _ hst') _).trans_eq ?_
    rw [ENNReal.ofReal_mul (c⁻¹).coe_nonneg, ENNReal.ofReal_coe_nnreal]

/-- The pulled-back comparison has exactly the preimage exceptional set. -/
@[simp] theorem AdmissibleComparison.parabolicPullback_exceptional
    (D : C'.AdmissibleComparison i j (μ.parabolicRescale (F i) c t₀)
      (ν.parabolicRescale (F j) c t₀) J' r)
    (B : Set ℝ) (hB : ∀ t, t ∈ B ↔ (c : ℝ) ^ 2 * t + t₀ ∈ A')
    (hK : ∀ t ∈ K, (c : ℝ) ^ 2 * t + t₀ ∈ J') :
    (D.parabolicPullback c t₀ B hB hK).exceptional =
      (fun t => (c : ℝ) ^ 2 * t + t₀) ⁻¹' D.exceptional := rfl

/-- The within-correspondence distance of the pulled-back correspondence, retaining any set
whose rescaled times are retained, is at most `c⁻¹` times the given within-correspondence
distance. -/
theorem fDistanceWithin_parabolicPullback_le (B : Set ℝ)
    (hB : ∀ t, t ∈ B ↔ (c : ℝ) ^ 2 * t + t₀ ∈ A') (hK : ∀ t ∈ K, (c : ℝ) ^ 2 * t + t₀ ∈ J') :
    (C'.parabolicPullback c t₀ B hB).fDistanceWithin i j μ ν K ≤
      c⁻¹ * C'.fDistanceWithin i j (μ.parabolicRescale (F i) c t₀)
        (ν.parabolicRescale (F j) c t₀) J' := by
  simp only [fDistanceWithin, ENNReal.mul_iInf_of_ne
    (ENNReal.coe_ne_zero.mpr (inv_ne_zero (NeZero.ne c))) ENNReal.coe_ne_top]
  refine le_iInf fun r => le_iInf fun ⟨D⟩ => ?_
  rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (c⁻¹).coe_nonneg]
  exact fDistanceWithin_le_of_comparison (D.parabolicPullback c t₀ B hB hK)

end Pullback

section Within

/-- Relabel an ambient slice along an equality of ambient times. -/
def spaceCongr (C : Correspondence.{u, v} F A) {s t : A} (h : s = t) : C.Space s ≃ᵢ C.Space t := by
  subst h
  exact IsometryEquiv.refl _

/-- Relabelling the ambient slice of an embedded point along an equality of embedding times is
the embedding of the relabelled point. -/
theorem spaceCongr_embedding (C : Correspondence.{u, v} F A) (k : ι) {s t : C.times k}
    (h : s = t) (x : (F k).Slice ⟨s, C.subset_domain k s.2⟩) :
    C.spaceCongr (congrArg (fun r : C.times k => (⟨r, C.subset_ambient k r.2⟩ : A)) h)
        (C.embedding k s x) =
      C.embedding k t ((F k).sliceCongr
        (congrArg (fun r : C.times k => (⟨r, C.subset_domain k r.2⟩ : I k)) h) x) := by
  subst h
  rfl

/-- The ambient times whose rescaled times are rescaled ambient times are the original ones. -/
theorem mem_iff_add_mem_parabolicTimes (A : Set ℝ) (t : ℝ) :
    t ∈ A ↔ (c : ℝ) ^ 2 * t + t₀ ∈ parabolicTimes A c t₀ :=
  add_mem_parabolicTimes_iff.symm

/-- Pulling back the rescaled correspondence gives the original correspondence up to an actual
ambient isometric identification, with the same embedding times and embeddings. -/
def pullbackRescaleAmbientEmbedding (C : Correspondence.{u, v} F A) :
    AmbientEmbedding ((C.parabolicRescale c t₀).parabolicPullback c t₀ A
      (mem_iff_add_mem_parabolicTimes c t₀ A)) C where
  times_subset _ _ ht := add_mem_parabolicTimes_iff.mp ht
  map t x := C.spaceCongr (parabolicPreTime_postTime (c := c) (t₀ := t₀) t) x.val.val
  isometry_map t x y := by
    change edist (C.spaceCongr _ x.val.val) (C.spaceCongr _ y.val.val) =
      ((c⁻¹ : ℝ≥0) : ℝ≥0∞) * (c * edist x.val.val y.val.val)
    rw [IsometryEquiv.edist_eq, ← mul_assoc, ← ENNReal.coe_mul, inv_mul_cancel₀ (NeZero.ne c),
      ENNReal.coe_one, one_mul]
  map_embedding k t x := by
    have hs : (parabolicPreTime (I := C.times k) ⟨(c : ℝ) ^ 2 * t + t₀, t.2⟩ : C.times k) =
        ⟨t, add_mem_parabolicTimes_iff.mp t.2⟩ :=
      parabolicPreTime_postTime (c := c) (t₀ := t₀) ⟨t, add_mem_parabolicTimes_iff.mp t.2⟩
    change C.spaceCongr _ (C.embedding k (parabolicPreTime (I := C.times k) ⟨_, t.2⟩)
      ((F k).sliceCongr _ x)) = _
    exact (spaceCongr_embedding C k hs _).trans
      (congrArg (C.embedding k _) (sliceCongr_sliceCongr (F k) _ _ x))

variable {C : Correspondence.{u, v} F A} {i j : ι}
  {μ : (F i).ConjugateHeatFlow} {ν : (F j).ConjugateHeatFlow} {J : Set ℝ}

/-- **Exact scaling law of the within-correspondence F-distance** (journal Definition 5.5): the
rescaled correspondence, retaining the rescaled set, has `c` times the original
within-correspondence distance. -/
theorem fDistanceWithin_parabolicRescale :
    (C.parabolicRescale c t₀).fDistanceWithin i j (μ.parabolicRescale (F i) c t₀)
      (ν.parabolicRescale (F j) c t₀) (parabolicTimes J c t₀) =
      c * C.fDistanceWithin i j μ ν J := by
  refine le_antisymm (fDistanceWithin_parabolicRescale_le c t₀) ?_
  have he := (pullbackRescaleAmbientEmbedding c t₀ C).fDistanceWithin_eq (i := i) (j := j)
    (μ := μ) (ν := ν) (J := J) (fun _ _ ht => add_mem_parabolicTimes_iff.mpr ht)
  rw [he]
  calc (c : ℝ≥0∞) * ((C.parabolicRescale c t₀).parabolicPullback c t₀ A
        (mem_iff_add_mem_parabolicTimes c t₀ A)).fDistanceWithin i j μ ν J
      ≤ c * (c⁻¹ * (C.parabolicRescale c t₀).fDistanceWithin i j (μ.parabolicRescale (F i) c t₀)
        (ν.parabolicRescale (F j) c t₀) (parabolicTimes J c t₀)) :=
        mul_le_mul_right (fDistanceWithin_parabolicPullback_le c t₀ A _
          (fun _ ht => add_mem_parabolicTimes_iff.mpr ht)) _
    _ = _ := by
      rw [← mul_assoc, ← ENNReal.coe_mul, mul_inv_cancel₀ (NeZero.ne c), ENNReal.coe_one, one_mul]

end Within

end Correspondence

end Bamler.MetricFlow

namespace Bamler.MetricFlowPair

open MetricFlow MetricFlow.Correspondence

variable {I : Set ℝ} (c : ℝ≥0) [NeZero c] (t₀ : ℝ)

section Adapters

variable {P Q : MetricFlowPair.{u} I} {A : Set ℝ}

/-- A correspondence of the rescaled flows of two pairs, read as a binary correspondence of the
rescaled pairs. All data are unchanged. -/
def ofRescaledFamily
    (C : Correspondence.{u, v} (fun b => (binaryFamily P Q b).flow.parabolicRescale c t₀) A) :
    Correspondence.{u, v}
      (fun b => (binaryFamily (P.parabolicRescale c t₀) (Q.parabolicRescale c t₀) b).flow) A where
  Space := C.Space
  metric := C.metric
  times := C.times
  subset_domain b := by cases b <;> exact C.subset_domain _
  subset_ambient := C.subset_ambient
  embedding b := by cases b <;> exact C.embedding _
  isometry_embedding b := by cases b <;> exact C.isometry_embedding _

/-- An actual comparison in a correspondence of the rescaled flows, read in the binary
correspondence of the rescaled pairs, with all data unchanged. -/
def ofRescaledFamilyComparison
    {C : Correspondence.{u, v} (fun b => (binaryFamily P Q b).flow.parabolicRescale c t₀) A}
    {J : Set ℝ} {r : ℝ}
    (D : C.AdmissibleComparison false true (P.conjugate.parabolicRescale P.flow c t₀)
      (Q.conjugate.parabolicRescale Q.flow c t₀) J r) :
    (ofRescaledFamily c t₀ C).AdmissibleComparison false true
      (P.parabolicRescale c t₀).conjugate (Q.parabolicRescale c t₀).conjugate J r :=
  ⟨D.positive, D.exceptional, D.measurable_exceptional, D.exceptional_subset, D.retained,
    D.defined, D.coupling, D.isCoupling, D.volume_le, D.kernel_cost_le⟩

/-- A binary correspondence of the rescaled pairs, read as a correspondence of the rescaled
flows. All data are unchanged. -/
def toRescaledFamily
    (C : Correspondence.{u, v}
      (fun b => (binaryFamily (P.parabolicRescale c t₀) (Q.parabolicRescale c t₀) b).flow) A) :
    Correspondence.{u, v} (fun b => (binaryFamily P Q b).flow.parabolicRescale c t₀) A where
  Space := C.Space
  metric := C.metric
  times := C.times
  subset_domain b := by cases b <;> exact C.subset_domain _
  subset_ambient := C.subset_ambient
  embedding b := by cases b <;> exact C.embedding _
  isometry_embedding b := by cases b <;> exact C.isometry_embedding _

/-- An actual comparison in a binary correspondence of the rescaled pairs, read in the
correspondence of the rescaled flows, with all data unchanged. -/
def toRescaledFamilyComparison
    {C : Correspondence.{u, v}
      (fun b => (binaryFamily (P.parabolicRescale c t₀) (Q.parabolicRescale c t₀) b).flow) A}
    {J : Set ℝ} {r : ℝ}
    (D : C.AdmissibleComparison false true (P.parabolicRescale c t₀).conjugate
      (Q.parabolicRescale c t₀).conjugate J r) :
    (toRescaledFamily c t₀ C).AdmissibleComparison false true
      (P.conjugate.parabolicRescale P.flow c t₀) (Q.conjugate.parabolicRescale Q.flow c t₀) J r :=
  ⟨D.positive, D.exceptional, D.measurable_exceptional, D.exceptional_subset, D.retained,
    D.defined, D.coupling, D.isCoupling, D.volume_le, D.kernel_cost_le⟩

end Adapters

/-- **Within-correspondence scaling law for indexed families of pairs** (journal
Definition 5.5): rescaling every pair of a family and the correspondence by `c` with shift `t₀`,
and transforming the retained set by `t ↦ c² t + t₀`, multiplies the F-distance within the
correspondence by `c`. -/
theorem fDistanceWithin_parabolicRescale {ι : Type*} {I : ι → Set ℝ}
    (P : ∀ k, MetricFlowPair.{u} (I k)) {A : Set ℝ}
    (C : Correspondence.{u, v} (fun k => (P k).flow) A) (i j : ι) (J : Set ℝ) :
    fDistanceWithin (fun k => (P k).parabolicRescale c t₀) (C.parabolicRescale c t₀) i j
        (parabolicTimes J c t₀) = c * fDistanceWithin P C i j J :=
  Correspondence.fDistanceWithin_parabolicRescale c t₀

/-- A bound by `c` times every actual comparison radius bounds `c` times the intrinsic
distance. -/
private theorem le_mul_fDistance_of {P Q : MetricFlowPair.{u} I} (J : Set ℝ) {a : ℝ≥0∞}
    (h : ∀ (C : BinaryCorrespondence.{u, u} P Q) (r : ℝ),
      C.AdmissibleComparison false true P.conjugate Q.conjugate J r →
        a ≤ ENNReal.ofReal (c * r)) :
    a ≤ c * fDistance P Q J := by
  simp only [fDistance, MetricFlowPair.fDistanceWithin, Correspondence.fDistanceWithin,
    ENNReal.mul_iInf_of_ne (ENNReal.coe_ne_zero.mpr (NeZero.ne c)) ENNReal.coe_ne_top]
  refine le_iInf fun C => le_iInf fun _ => le_iInf fun r => le_iInf fun ⟨D⟩ => ?_
  rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul c.coe_nonneg]
  exact h C r D

/-- **Exact scaling law of the intrinsic F-distance** (journal Definitions 5.5, 5.7 under the
rescaling of Section 6.8). Rescaling both pairs by `c` with shift `t₀`, and transforming the
retained set by `t ↦ c² t + t₀`, multiplies the intrinsic distance by `c`. Infinite distances
are included. -/
theorem fDistance_parabolicRescale (P Q : MetricFlowPair.{u} I) (J : Set ℝ) :
    fDistance (P.parabolicRescale c t₀) (Q.parabolicRescale c t₀) (parabolicTimes J c t₀) =
      c * fDistance P Q J := by
  apply le_antisymm
  · refine le_mul_fDistance_of c J fun C r D => ?_
    exact fDistance_le_of_comparison _ _ _ (ofRescaledFamily c t₀ (C.parabolicRescale c t₀))
      (ofRescaledFamilyComparison c t₀ (D.parabolicRescale c t₀))
  · refine le_fDistance _ _ _ fun C' _ => le_fDistanceWithin fun r' D' => ?_
    have hB : ∀ t, t ∈ I ↔ (c : ℝ) ^ 2 * t + t₀ ∈ parabolicTimes I c t₀ :=
      fun t => add_mem_parabolicTimes_iff.symm
    have hK : ∀ t ∈ J, (c : ℝ) ^ 2 * t + t₀ ∈ parabolicTimes J c t₀ :=
      fun t ht => add_mem_parabolicTimes_iff.mpr ht
    have h := fDistance_le_of_comparison P Q J
      ((toRescaledFamily c t₀ C').parabolicPullback c t₀ I hB)
      ((toRescaledFamilyComparison c t₀ D').parabolicPullback c t₀ I hB hK)
    calc (c : ℝ≥0∞) * fDistance P Q J
        ≤ c * ENNReal.ofReal (((c⁻¹ : ℝ≥0) : ℝ) * r') := mul_le_mul_right h _
      _ = ENNReal.ofReal r' := by
        rw [ENNReal.ofReal_mul (c⁻¹).coe_nonneg, ENNReal.ofReal_coe_nnreal, ← mul_assoc,
          ← ENNReal.coe_mul, mul_inv_cancel₀ (NeZero.ne c), ENNReal.coe_one, one_mul]

/-- The journal form of the scaling law: for `X^{-T,λ}` with `λ = c`, retaining the set
`λ² (J - T)`, the intrinsic distance is `λ` times the original one. -/
theorem fDistance_shiftRescale (P Q : MetricFlowPair.{u} I) (T : ℝ) (J : Set ℝ) :
    fDistance (P.shiftRescale T c) (Q.shiftRescale T c)
        ((fun t => (c : ℝ) ^ 2 * (t - T)) '' J) = c * fDistance P Q J := by
  rw [← shiftTimes_eq_image]
  exact fDistance_parabolicRescale c _ P Q J

/-- The journal form at the base time: for `X^{-T,λ}` with `λ = c`, retaining the new terminal
time `0` corresponds to retaining `T`. -/
theorem fDistance_shiftRescale_singleton (P Q : MetricFlowPair.{u} I) (T : ℝ) :
    fDistance (P.shiftRescale T c) (Q.shiftRescale T c) {0} = c * fDistance P Q {T} := by
  rw [← shiftTimes_singleton (c := c) (T := T)]
  exact fDistance_parabolicRescale c _ P Q {T}

/-- The intrinsic distances of two restrictions to equal ambient windows agree. -/
theorem fDistance_restrict_congr (P Q : MetricFlowPair.{u} I) {W₁ W₂ : Set ℝ}
    (h₁ : W₁ ⊆ I) (h₂ : W₂ ⊆ I) (h : W₁ = W₂) (J : Set ℝ) :
    fDistance (P.restrict h₁) (Q.restrict h₁) J = fDistance (P.restrict h₂) (Q.restrict h₂) J := by
  subst h
  rfl

/-- Restriction compatibility of the scaling law: restricting both rescaled pairs to the rescaled
window of `W` gives `c` times the intrinsic distance of the restrictions to `W`. -/
theorem fDistance_parabolicRescale_restrict (P Q : MetricFlowPair.{u} I) {W : Set ℝ}
    (hW : W ⊆ I) (J : Set ℝ) :
    fDistance ((P.parabolicRescale c t₀).restrict (parabolicTimes_mono hW))
        ((Q.parabolicRescale c t₀).restrict (parabolicTimes_mono hW)) (parabolicTimes J c t₀) =
      c * fDistance (P.restrict hW) (Q.restrict hW) J :=
  fDistance_parabolicRescale c t₀ (P.restrict hW) (Q.restrict hW) J

/-- The journal window form: restricting `X^{-T,λ}` and `Y^{-T,λ}` to `[-S, 0]` gives `λ` times
the intrinsic distance of the restrictions of `X, Y` to `[T - S/λ², T]`, with the retained set
transformed by `t ↦ λ² (t - T)`. The window `[-S, 0]` lies in the rescaled time set by
`Icc_subset_shiftTimes`. -/
theorem fDistance_shiftRescale_restrict_Icc (P Q : MetricFlowPair.{u} I) (T S : ℝ)
    (hW : Icc (T - S / (c : ℝ) ^ 2) T ⊆ I) (J : Set ℝ) :
    fDistance ((P.shiftRescale T c).restrict (Icc_subset_shiftTimes S hW))
        ((Q.shiftRescale T c).restrict (Icc_subset_shiftTimes S hW))
        ((fun t => (c : ℝ) ^ 2 * (t - T)) '' J) =
      c * fDistance (P.restrict hW) (Q.restrict hW) J := by
  rw [← shiftTimes_eq_image, fDistance_restrict_congr _ _ (Icc_subset_shiftTimes S hW)
    (parabolicTimes_mono hW) (shiftTimes_Icc S).symm]
  exact fDistance_parabolicRescale_restrict c _ P Q hW J

end Bamler.MetricFlowPair
