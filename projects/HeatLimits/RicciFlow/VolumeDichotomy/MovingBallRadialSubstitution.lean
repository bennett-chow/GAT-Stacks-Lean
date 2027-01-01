/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.RadialCurvatureMoment
import Mathlib.MeasureTheory.Function.JacobianOneDim

/-! # Time-to-radius substitution for the single-slice curvature moment

Li–Wang II, Corollary 6.24, equations (6.15)–(6.17). In dimension four
the rescaled moving-ball slice mass is (1−t)^ε m((1−t)^(-1/2)).
The derivative of t = 1−r^(-2) contributes the factor two.
-/

noncomputable section
open Set MeasureTheory DifferentialGeometry DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff
namespace RicciFlow.VolumeDichotomy

/-- The time interval includes its initial slice. The change of variables gives
both equivalence of integrability and the exact normalization of the integral. -/
theorem canonical_moving_ball_radial_substitution (m : ℝ → ℝ) (ε : ℝ) :
    let M := fun t : ℝ => (1-t)^ε * m ((1-t)^(-(1/2:ℝ)))
    let D := fun r : ℝ => r^(-3-2*ε) * m r
    (IntegrableOn M (Ico 0 1) volume ↔ IntegrableOn D (Ici 1) volume) ∧
      (∫ t in Ico 0 1, M t) = 2 * ∫ r in Ici 1, D r := by
  intro M D
  let T := fun r : ℝ => 1-r^(-2:ℝ)
  let R := fun t : ℝ => (1-t)^(-(1/2:ℝ))
  have hT (r : ℝ) (hr : r ∈ Ici (1:ℝ)) : T r ∈ Ico (0:ℝ) 1 := by
    have hp := Real.rpow_pos_of_pos (lt_of_lt_of_le zero_lt_one hr) (-2:ℝ)
    exact ⟨sub_nonneg.mpr (Real.rpow_le_one_of_one_le_of_nonpos hr (by norm_num)), by
      dsimp [T]; linarith⟩
  have hRT (r : ℝ) (hr : r ∈ Ici (1:ℝ)) : R (T r) = r := by
    have hp : 0 ≤ r := zero_le_one.trans hr
    simp only [R, T, sub_sub_cancel, ← Real.rpow_mul hp]
    norm_num
  have hsurj : T '' Ici 1 = Ico 0 1 := by
    refine subset_antisymm (image_subset_iff.mpr hT) ?_
    intro t ht
    have hp : 0 < 1-t := sub_pos.mpr ht.2
    refine ⟨R t, Real.one_le_rpow_of_pos_of_le_one_of_nonpos hp (by linarith [ht.1])
      (by norm_num), ?_⟩
    simp only [T, R, ← Real.rpow_mul hp.le]
    norm_num
  have hinj : InjOn T (Ici 1) :=
    fun x hx y hy h => (hRT x hx).symm.trans ((congrArg R h).trans (hRT y hy))
  have hder (r : ℝ) (hr : r ∈ Ici (1:ℝ)) :
      HasDerivWithinAt T (2*r^(-3:ℝ)) (Ici 1) r := by
    have hp : 0 < r := lt_of_lt_of_le zero_lt_one (show 1 ≤ r from hr)
    have hd := (Real.hasDerivAt_rpow_const (p := (-2:ℝ)) (Or.inl hp.ne')).const_sub 1
    convert hd.hasDerivWithinAt using 1
    norm_num [T]
  have he : (fun r : ℝ => |2*r^(-3:ℝ)| • M (T r)) =ᵐ[volume.restrict (Ici 1)]
      (fun r => 2 * D r) := by
    filter_upwards [ae_restrict_mem measurableSet_Ici] with r hr
    have hp : 0 < r := lt_of_lt_of_le zero_lt_one hr
    change |2*r^(-3:ℝ)| * ((1-T r)^ε * m (R (T r))) = 2 * (r^(-3-2*ε) * m r)
    rw [hRT r hr, abs_of_pos (mul_pos (by norm_num) (Real.rpow_pos_of_pos hp _))]
    simp only [T, sub_sub_cancel, ← Real.rpow_mul hp.le]
    have hpow : r^(-3:ℝ) * r^((-2:ℝ)*ε) = r^(-3-2*ε) := by
      rw [← Real.rpow_add hp]; congr 1; ring
    rw [← hpow]
    ring
  have hi := integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ici hder hinj M
  have hj := integral_image_eq_integral_abs_deriv_smul measurableSet_Ici hder hinj M
  rw [hsurj] at hi hj
  constructor
  · refine hi.trans ?_
    constructor
    · intro hh
      have htwo := hh.congr he
      exact (integrable_const_mul_iff (isUnit_iff_ne_zero.mpr (by norm_num : (2:ℝ) ≠ 0)) D).mp htwo
    · intro hh
      exact (hh.const_mul 2).congr he.symm
  · exact hj.trans ((integral_congr_ae he).trans (integral_const_mul 2 D))

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
  [ConnectedSpace M] [NeZero (Module.finrank ℝ E)]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- At a common minimizing center the rescaled time integral gives the original
closed-ball moment for every exponent in the contract. -/
theorem liWangBallMoment_of_selfsimilar_time_integrability
    {g : SmoothRiemannianMetric I M} {f : C^∞⟮I, M; ℝ⟯}
    (hn : normalizedGradientRicciSoliton g f) (p : M) (hp : IsMinOn (f : M → ℝ) univ p)
    (ht : ∀ ε : ℝ, 0 < ε → ε < 1 →
      let m := fun r => ∫ x in riemannianBallOf g p r,
        riemannNorm g x ^ (2-ε) ∂riemannianVolumeMeasure I M g
      IntegrableOn (fun t : ℝ => (1-t)^ε * m ((1-t)^(-(1/2:ℝ)))) (Ico 0 1) volume) :
    LiWangBallMomentStatement g f := by
  apply liWangBallMoment_of_radial_integrability hn p hp
  intro ε hε hε1
  exact (canonical_moving_ball_radial_substitution _ ε).1.mp (ht ε hε hε1)

end RicciFlow.VolumeDichotomy
