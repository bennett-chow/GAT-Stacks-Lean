/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import RicciFlow.Analysis.Elliptic.FlatMeasure
import RicciFlow.Analysis.Elliptic.CommutingPlanes

/-! # Continuity of the flat Levi derivative on the quotient

Smoothness of the lift suffices, including at the seams of the
fundamental square. This yields a bounded density for each fixed
potential and a finite normalized flat measure.
-/

open Set Function Real
open scoped ContDiff ENNReal

namespace AddCircle

variable {p : ℝ} {b : AddCircle p × AddCircle p → ℝ}

/-- The quotient by both periods is open and surjective. -/
theorem isQuotientMap_squareQuotient (p : ℝ) : Topology.IsQuotientMap (squareQuotient p) := by
  have op : IsOpenMap (fun x : ℝ => (x : AddCircle p)) := QuotientAddGroup.isOpenMap_coe
  have sur : Surjective (fun x : ℝ => (x : AddCircle p)) := QuotientAddGroup.mk_surjective
  have cont : Continuous (fun x : ℝ => (x : AddCircle p)) := AddCircle.continuous_mk' p
  exact (op.prodMap op).isQuotientMap (cont.prodMap cont) (sur.prodMap sur)

private theorem partial_smooth {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (u : ℝ × ℝ) :
    ContDiff ℝ ∞ (partialAlong u f) :=
  (hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

private theorem axis {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (w x : ℝ × ℝ) :
    deriv (deriv (fun t : ℝ => f (x + t • w))) 0 = partialAlong w (partialAlong w f) x := by
  have line (g : ℝ × ℝ → ℝ) (hg : ContDiff ℝ ∞ g) :
      deriv (fun t : ℝ => g (x + t • w)) = fun t : ℝ => partialAlong w g (x + t • w) := by
    funext t
    have hw : HasDerivAt (fun s : ℝ => x + s • w) w t := by
      simpa using ((hasDerivAt_id' t).smul_const w).const_add x
    exact ((hg.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t hw).deriv
  rw [line f hf, line _ (partial_smooth hf w)]
  simp

/-- The lifted Levi coefficient is the sum of the ordinary second
partials of the lift, divided by four. -/
theorem flatLevi_lift (hb : ContDiff ℝ ∞ (b ∘ squareQuotient p)) (x : ℝ × ℝ) :
    flatLevi b (squareQuotient p x) =
      planeLaplacian (1, 0) (0, 1) (b ∘ squareQuotient p) x / 4 := by
  unfold planeLaplacian
  rw [Pi.add_apply, ← axis hb, ← axis hb]
  obtain ⟨s, t⟩ := x
  simp [flatLevi, squareQuotient, Prod.mk_add_mk]

/-- Continuity descends through the open quotient mapping. -/
theorem continuous_flatLevi (hb : ContDiff ℝ ∞ (b ∘ squareQuotient p)) :
    Continuous (flatLevi b) := by
  rw [(isQuotientMap_squareQuotient p).continuous_iff]
  simp_rw [Function.comp_def, flatLevi_lift hb]
  exact ((partial_smooth (partial_smooth hb (1, 0)) (1, 0)).continuous.add
    (partial_smooth (partial_smooth hb (0, 1)) (0, 1)).continuous).div_const 4

end AddCircle

namespace MeasureTheory

open AddCircle

/-- For a smooth flat potential and finite reference measure the
normalized flat measure is finite. There is no uniformity in b. -/
theorem finite_normalizedFlatVolume {p : ℝ} [Fact (0 < p)] {M : ℝ}
    {b : AddCircle p × AddCircle p → ℝ} (hb : b ∈ flatPositive p M)
    (ν : Measure (AddCircle p × AddCircle p)) [IsFiniteMeasure ν] :
    IsFiniteMeasure (normalizedFlatVolume ν M b) := by
  have cont : Continuous (fun z => 1 + flatLevi b z / M) :=
    continuous_const.add ((continuous_flatLevi hb.1).div_const _)
  obtain ⟨K, hK⟩ := isCompact_univ.bddAbove_image cont.continuousOn
  apply isFiniteMeasure_withDensity
  refine ne_top_of_le_ne_top (b := ∫⁻ _x, ENNReal.ofReal K ∂ν) ?_ ?_
  · rw [lintegral_const]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)
  · exact lintegral_mono fun z => ENNReal.ofReal_le_ofReal (hK ⟨z, mem_univ z, rfl⟩)

end MeasureTheory
