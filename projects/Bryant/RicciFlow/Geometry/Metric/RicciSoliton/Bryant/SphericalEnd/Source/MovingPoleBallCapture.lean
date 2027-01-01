/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.ConjugateFlowTimewise
import RicciFlow.Bamler.MetricFlow.MeasureConvergenceWithin
import RicciFlow.Bamler.MetricFlow.Centers
import RicciFlow.MeasureTheory.WassersteinOne.MarkedBallCapture

/-! # High mass near actual earlier slice marks for a converging family of later poles -/
noncomputable section
open Set Filter Metric MeasureTheory Bamler
open Bamler.MetricFlow Bamler.MetricFlow.Correspondence
open MeasureTheory.ProbabilityMeasure
open scoped Topology ENNReal NNReal
universe u v
namespace BryantBlueprint.SphericalEnd
variable {I : Option ℕ → Set ℝ} {F : ∀ o, MetricFlow.{u} (I o)} {A J : Set ℝ}
  (C : Correspondence.{u, v} F A) (T : ∀ o, I o) (x : ∀ o, (F o).Slice (T o))

/-- At almost every earlier time in a fixed band the true limiting center can be
used to capture nearly all of the original kernel. The original poles and their
times may both vary. Every prescribed subsequence has the indicated refinement. -/
theorem exists_ae_earlier_physical_ball_capture
    (hconv : C.PointConvergesWithin T x J) {H : ℝ≥0} (hH : (F none).IsHConcentrated H)
    (hH₀ : 0 < H) {a b : ℝ} (hband : Icc a b ⊆ I none ∩ Iio (T none : ℝ))
    (hbandA : Icc a b ⊆ A) {ns : ℕ → ℕ} (hns : StrictMono ns) :
    ∃ κ : ℕ → ℕ, StrictMono κ ∧ ∀ᵐ s : ℝ, ∀ hs : s ∈ Icc a b,
      ∃ z : (F none).Slice ⟨s, (hband hs).1⟩,
        (F none).IsHCenter H ⟨s, (hband hs).1⟩ (T none) (hband hs).2.le (x none) z ∧
        (∀ᶠ i in atTop, s ∈ I (some (ns (κ i))) ∩ Iio (T (some (ns (κ i))) : ℝ) ∧
          s ∈ C.commonTimes (some (ns (κ i))) none) ∧
        ∀ D : ℝ, 1 ≤ D → ∀ δ : ℝ, 0 < δ →
          let r := Real.sqrt (D * ((H : ℝ) * ((T none : ℝ) - s)))
          ∀ᶠ i in atTop, ∀ (hn : s ∈ I (some (ns (κ i))) ∩ Iio (T (some (ns (κ i))) : ℝ))
            (hc : s ∈ C.commonTimes (some (ns (κ i))) none)
            (y : (F (some (ns (κ i)))).Slice ⟨s, hn.1⟩),
            dist (C.embedding none ⟨s, hc.2⟩ z) (C.embedding (some _) ⟨s, hc.1⟩ y) ≤ r →
            1 - D⁻¹ - δ ≤
              ((F (some (ns (κ i)))).kernel ⟨s, hn.1⟩ (T _) hn.2.le (x _)).real
                (ball y (3 * r)) := by
  let C' := C.restrictTime (inter_subset_left : A ∩ Icc a b ⊆ A)
  have h := (C.pointConvergesWithin_iff T x J).mp hconv
  obtain ⟨κ,hκ,N,hN,Hk⟩ := (h.2 a b hband).exists_subsequence_ae_strict hns
  refine ⟨κ,hκ,?_⟩
  have hgood : ∀ᵐ s : ℝ, s ∉ N := by simpa only [ae_iff,not_not, ofPred_mem_eq] using hN
  filter_upwards [hgood] with s hsN hs
  let s₀ : I none := ⟨s,(hband hs).1⟩
  have hst : s₀ < T none := (hband hs).2
  obtain ⟨z,_,hz⟩ := (F none).exists_isHCenter_mem_support hH s₀ (T none) hst.le (x none)
  obtain ⟨hmem,hW⟩ := Hk s ⟨⟨hband hs,hbandA hs,hs⟩,hsN⟩
  refine ⟨z,hz,hmem.mono (fun i hi => ⟨hi.1,hi.2.1.1,hi.2.2.1⟩),?_⟩
  intro D hD δ hδ r
  have hD₀ : 0 < D := zero_lt_one.trans_le hD
  have Ht : 0 < (H : ℝ) * ((T none : ℝ)-s) := mul_pos (by exact_mod_cast hH₀) (sub_pos.mpr hst)
  have hr : 0 < r := Real.sqrt_pos.mpr (mul_pos hD₀ Ht)
  have hball := (F none).one_sub_inv_le_kernel_ball_of_isHCenter s₀ (T none) hst.le hz Ht hD₀
  have hi : (ENNReal.ofReal D)⁻¹ ≤ 1 := by
    rw [ENNReal.inv_le_one]
    exact ENNReal.one_le_ofReal.mpr hD
  have hbr := ENNReal.toReal_mono (measure_ne_top _ _) hball
  rw [ENNReal.toReal_sub_of_le hi (by simp), ENNReal.toReal_one, ENNReal.toReal_inv,
    ENNReal.toReal_ofReal hD₀.le] at hbr
  filter_upwards [hW (ENNReal.ofReal (r*δ)) (ENNReal.ofReal_pos.mpr (mul_pos hr hδ))] with i hw
    hn hc y hclose
  let j := some (ns (κ i))
  have hcc : s ∈ C'.commonTimes j none := ⟨⟨hc.1,hbandA hs,hs⟩,hc.2,hbandA hs,hs⟩
  have hw' := hw hn (hband hs) hcc
  let m := (F none).kernelProbability s₀ (T none) hst.le (x none)
  let n := (F j).kernelProbability ⟨s,hn.1⟩ (T j) hn.2.le (x j)
  have hb := ball_mass_le_of_close_embeddings m n (C.embedding none ⟨s,hc.2⟩)
    (C.embedding j ⟨s,hc.1⟩) (C.isometry_embedding _ _) (C.isometry_embedding _ _) z y hr hδ.le
    hclose hw'
  change 1-D⁻¹ ≤ m.toMeasure.real (ball z r) at hbr
  change 1-D⁻¹-δ ≤ n.toMeasure.real (ball y (3*r))
  linarith only [hbr,hb]
end BryantBlueprint.SphericalEnd
