/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.TangentFlow

/-! # Sampling common times in a tangent-flow comparison

Bamler's intrinsic distance permits exceptional times. Small distance supplies a
single actual comparison for an entire window. Its coupling is available in each
subinterval whose length exceeds the sum of the absent-time and exceptional-time budgets.
-/

open Bamler Set MeasureTheory Filter
open scoped ENNReal NNReal Topology
noncomputable section
universe u v

namespace Bamler.MetricFlow.Correspondence.AdmissibleComparison

/-- Each time interval of sufficient volume meets the good set of this very comparison,
even if some times of the enclosing window are absent from the ambient domain. -/
theorem exists_good_time_of_volume {ι : Type*} {I : ι → Set ℝ}
    {F : ∀ i, MetricFlow.{u} (I i)} {A J W : Set ℝ}
    {C : MetricFlow.Correspondence.{u, v} F A} {i j : ι}
    {μ : (F i).ConjugateHeatFlow} {ν : (F j).ConjugateHeatFlow} {r : ℝ}
    (D : C.AdmissibleComparison i j μ ν J r) {a b : ℝ} (hI : Ioo a b ⊆ W)
    (hvol : volume (W \ A) + ENNReal.ofReal (r ^ 2) < ENNReal.ofReal (b - a)) :
    ∃ t ∈ Ioo a b, t ∈ A \ D.exceptional := by
  by_contra! hn
  have hcover : Ioo a b ⊆ (W \ A) ∪ D.exceptional := by
    intro t ht
    by_cases hA : t ∈ A
    · exact Or.inr (by_contra fun h => hn t ht ⟨hA, h⟩)
    · exact Or.inl ⟨hI ht, hA⟩
  have hupper := (measure_mono (μ := volume) hcover).trans
    ((measure_union_le _ _).trans (add_le_add le_rfl D.volume_le))
  rw [Real.volume_Ioo] at hupper
  exact hvol.not_ge hupper

/-- A positive-mass target neighborhood at a comparison time contains a point whose
kernel is close to a genuine source kernel at a prescribed earlier comparison time.
At equal times the cost is exactly ambient distance. -/
theorem exists_close_kernel_pair_of_mass {ι : Type*} {I : ι → Set ℝ}
    {F : ∀ i, MetricFlow.{u} (I i)} {A J : Set ℝ}
    {C : MetricFlow.Correspondence.{u, v} F A} {i j : ι}
    {μ : (F i).ConjugateHeatFlow} {ν : (F j).ConjugateHeatFlow} {r : ℝ}
    (D : C.AdmissibleComparison i j μ ν J r) (s t : (A \ D.exceptional : Set ℝ))
    (hst : s ≤ t) (U : Set ((F j).Slice (C.rightTime i j (D.commonTime t))))
    (hU : MeasurableSet U) (d : ℝ≥0∞)
    (hm : ENNReal.ofReal r < d * (ν.probability (C.rightTime i j (D.commonTime t)) : Measure _) U) :
    ∃ p, p.2 ∈ U ∧ C.kernelTransportCost i j (D.commonTime s) (D.commonTime t) hst p < d := by
  by_contra! hn
  let V : Set ((F i).Slice (C.leftTime i j (D.commonTime t)) ×
      (F j).Slice (C.rightTime i j (D.commonTime t))) := Prod.snd ⁻¹' U
  have hV : MeasurableSet V := measurable_snd hU
  have hmass : D.coupling t V =
      (ν.probability (C.rightTime i j (D.commonTime t)) : Measure _) U := by
    rw [← (D.isCoupling t).snd_eq]
    exact (Measure.map_apply measurable_snd hU).symm
  have hbot : d * D.coupling t V ≤ ∫⁻ p in V,
      C.kernelTransportCost i j (D.commonTime s) (D.commonTime t) hst p ∂D.coupling t := by
    rw [← setLIntegral_const]
    exact setLIntegral_mono' hV fun p hp => hn p hp
  rw [hmass] at hbot
  exact hm.not_ge ((hbot.trans (setLIntegral_le_lintegral _ _)).trans (D.kernel_cost_le s t hst))

end Bamler.MetricFlow.Correspondence.AdmissibleComparison

namespace Bamler.MetricFlow

/-- Along a tangent-flow sequence, one common comparison of radius below `ε`
eventually contains a coupling time in every subinterval of `[-T,0]` of length
greater than `2 ε²`. In particular one can bracket an interior time with good
comparison times on both sides, without requiring that time to be retained. -/
theorem IsTangentFlowAlong.eventually_good_time_comparison {I : Set ℝ}
    {F : MetricFlow.{u} I} {t : I} {x : F.Slice t} {Q : MetricFlowPair.{u} (Iic (0 : ℝ))}
    {l : ℕ → ℝ≥0} [∀ n, NeZero (l n)] (h : F.IsTangentFlowAlong t x Q l)
    {T ε : ℝ} (hT : 0 < T) (hε : 0 < ε) :
    ∀ᶠ n in atTop,
      let W := tangentWindow I t (l n) T
      let P := (F.rescaledPointedPair t x (l n)).restrict (tangentWindow_subset_domain I t (l n) T)
      let Q' := Q.restrict (tangentWindow_subset_Iic I t (l n) T)
      ∃ (C : MetricFlowPair.BinaryCorrespondence.{u, u} P Q') (r : ℝ)
        (D : C.AdmissibleComparison false true P.conjugate Q'.conjugate ∅ r),
        r < ε ∧ ∀ a b : ℝ, Ioo a b ⊆ Icc (-T) 0 → 2 * ε ^ 2 < b - a →
          ∃ s ∈ Ioo a b, s ∈ W \ D.exceptional := by
  have hd := (h.2.1 T hT).eventually_lt_const (ENNReal.ofReal_pos.mpr hε)
  have hm := (h.2.2 T hT).eventually_lt_const (ENNReal.ofReal_pos.mpr (sq_pos_of_pos hε))
  filter_upwards [hd, hm] with n hn hmn
  obtain ⟨C, r, ⟨D⟩, hr⟩ := (MetricFlowPair.fDistance_lt_iff_comparison _ _ _).mp hn
  have hrε : r < ε := (ENNReal.ofReal_lt_ofReal_iff hε).mp hr
  refine ⟨C, r, D, hrε, ?_⟩
  intro a b hI hlen
  apply D.exists_good_time_of_volume hI
  have hrsq : r ^ 2 ≤ ε ^ 2 := by nlinarith [D.positive]
  calc
    _ ≤ ENNReal.ofReal (ε ^ 2) + ENNReal.ofReal (ε ^ 2) :=
      add_le_add hmn.le (ENNReal.ofReal_le_ofReal hrsq)
    _ = ENNReal.ofReal (ε ^ 2 + ε ^ 2) := (ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _)).symm
    _ < _ := (ENNReal.ofReal_lt_ofReal_iff (by nlinarith [sq_nonneg ε])).mpr (by linarith)

end Bamler.MetricFlow
