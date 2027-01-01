/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.FourManifold.SpaceForm.FiniteLinks
import RicciFlow.CheegerNaber2015.CodimensionTwo.Growth.SmallBallDensity

/-! A finite list of spherical space forms from a bound on the group order. -/
noncomputable section
open Metric Set Manifold MeasureTheory
open scoped ContDiff Manifold ENNReal
namespace DifferentialGeometry.FourManifold
open DifferentialGeometry.Geometry Geometry.Riemannian.VolumeComparison Integral.Measure
local notation "V₄" => EuclideanSpace ℝ (Fin 4)
local notation "S" => sphere (0:V₄) 1
private local instance : Fact (Module.finrank ℝ V₄ = 3+1) := ⟨by simp⟩

/-- All representatives obey the same numerical volume-order inequality as the quotients
they classify. The finite list depends only on the lower volume bound. -/
theorem exists_finite_round_links_of_group_order {v : ℝ} (hv : 0 < v) :
    ∃ models : Finset (RoundSphereQuotient.{0,0} V₄ 3),
      (∀ Q ∈ models, (Nat.card Q.Γ : ℝ)*v ≤ euclideanUnitBallVolume 4) ∧
      ∀ Q : RoundSphereQuotient.{0,0} V₄ 3, (Nat.card Q.Γ : ℝ)*v ≤ euclideanUnitBallVolume 4 →
        ∃ D ∈ models, ∃ f : Q.Q ≃ₘ⟮𝓡 3, 𝓡 3⟯ D.Q,
          Diffeomorph.pullbackMetricCross D.gQuot f = Q.gQuot := by
  let A := (riemannianVolumeMeasure (𝓡 3) S (roundMetric (n := 3) (E := V₄))).real univ
  let := riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace (roundMetric (n := 3) (E := V₄))
  let := riemannianVolumeMeasure_isOpenPosMeasure (roundMetric (n := 3) (E := V₄))
  let : Nonempty S := (NormedSpace.sphere_nonempty.mpr zero_le_one).coe_sort
  have hA : 0 < A := ENNReal.toReal_pos (isOpen_univ.measure_pos _ univ_nonempty).ne'
    (measure_ne_top _ _)
  let W := euclideanUnitBallVolume 4
  have hW : 0 < W := euclideanUnitBallVolume_pos 4
  let a := A*v/W
  have ha : 0 < a := div_pos (mul_pos hA hv) hW
  have he (Q : RoundSphereQuotient.{0,0} V₄ 3) :
      (Nat.card Q.Γ : ℝ)*v ≤ W ↔ a ≤ (riemannianVolumeMeasure (𝓡 3) Q.Q Q.gQuot).real univ := by
    have h := congrArg ENNReal.toReal (round_area_eq_card_mul_quotient Q)
    change A = _ at h
    rw [ENNReal.toReal_mul,ENNReal.toReal_natCast] at h
    let B := (riemannianVolumeMeasure (𝓡 3) Q.Q Q.gQuot).real univ
    change A = (Nat.card Q.Γ : ℝ)*B at h
    have hB : 0 < B := by
      by_contra! hb
      exact hA.not_ge (h.trans_le (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) hb))
    change _ ↔ A*v/W ≤ B
    rw [div_le_iff₀ hW,h,mul_right_comm,mul_comm B W]
    exact (mul_le_mul_iff_of_pos_right hB).symm
  obtain ⟨models,hm,hcov⟩ := exists_finite_round_link_metrics.{0} ha
  exact ⟨models,fun D hD => (he D).mpr (hm D hD), fun Q hQ => hcov Q ((he Q).mp hQ)⟩

end DifferentialGeometry.FourManifold
