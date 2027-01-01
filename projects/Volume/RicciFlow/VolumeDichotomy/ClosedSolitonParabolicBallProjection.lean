/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedTangentSolitonSpatialDiameter
import RicciFlow.VolumeDichotomy.ClosedSolitonDiracMomentScaling

/-! # Projecting natural parabolic balls to the model space

A drift coefficient growing at most linearly in model distance gives the upper
containment in Bamler III, Claim `Cl_HK_no_drift_c`, on the normalized time band.
The radius is chosen at the center, independently of the point tested for membership.
-/
noncomputable section
open Set Metric MeasureTheory MeasureTheory.ProbabilityMeasure Bamler Bamler.MetricFlow
open scoped ENNReal NNReal
namespace RicciFlow.VolumeDichotomy
universe u v
variable {I : Set ℝ} {hI : IsSolitonTimes I} {F : MetricFlow.{u} I}
  {μ : F.ConjugateHeatFlow} {X : Type v} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  (A : SolitonModel hI F μ X)

/-- On a given base slice, the distance between two projected points is at most
the sum of both first moments and the transport cost between the actual kernels. -/
theorem soliton_model_distance_le_of_two_physical_moments (s t u : I)
    (st : s ≤ t) (su : s ≤ u) (x y : X) {a r b : ℝ} (ha : 0 ≤ a) (hr : 0 ≤ r) (hb : 0 ≤ b)
    (mx : (∫⁻ z, edist (A.phiInv s x) z ∂F.kernel s t st (A.phiInv t x)) ≤ ENNReal.ofReal a)
    (my : (∫⁻ z, edist (A.phiInv s y) z ∂F.kernel s u su (A.phiInv u y)) ≤ ENNReal.ofReal b)
    (gap : wassersteinOnePrimal (F.kernelProbability s t st (A.phiInv t x))
      (F.kernelProbability s u su (A.phiInv u y)) ≤ ENNReal.ofReal r) :
    (solitonScale s : ℝ) * dist x y ≤ a + r + b := by
  let k := F.kernelProbability s t st (A.phiInv t x)
  let l := F.kernelProbability s u su (A.phiInv u y)
  let dx := (Measure.dirac (A.phiInv s x)).toProbabilityMeasure
  let dy := (Measure.dirac (A.phiInv s y)).toProbabilityMeasure
  have left : wassersteinOnePrimal dx k ≤ ENNReal.ofReal a := by
    rw [wassersteinOnePrimal_dirac]
    exact mx
  have right : wassersteinOnePrimal l dy ≤ ENNReal.ofReal b := by
    rw [wassersteinOnePrimal_comm,wassersteinOnePrimal_dirac]
    exact my
  have step := (wassersteinOnePrimal_triangle dx k l).trans (add_le_add left gap)
  have total := (wassersteinOnePrimal_triangle dx l dy).trans (add_le_add step right)
  rw [← ENNReal.ofReal_add ha hr,← ENNReal.ofReal_add (add_nonneg ha hr) hb] at total
  change wassersteinOnePrimal (Measure.dirac (A.phiInv s x)).toProbabilityMeasure
    (Measure.dirac (A.phiInv s y)).toProbabilityMeasure ≤ _ at total
  rw [wassersteinOnePrimal_dirac_dirac_of_borel,edist_dist,A.dist_eq,A.phi_phiInv,
    A.phi_phiInv] at total
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp total

/-- In a parabolic ball of sufficiently small radius, the growth of the first moment
at the unknown point is absorbed into its own model distance from the center. -/
theorem soliton_model_projection_of_parabolic_ball_with_linear_drift
    (o : X) (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (drift : ∀ (s t : I) (st : s ≤ t), (s : ℝ) ∈ Icc (-3) (-1) →
      (t : ℝ) ∈ Icc (-2) (-1) → ∀ x : X,
      (∫⁻ z, edist (A.phiInv s x) z ∂F.kernel s t st (A.phiInv t x)) ≤
        ENNReal.ofReal ((a + b * dist o x) * Real.sqrt ((t : ℝ)-s)))
    (t : I) (x : X) (r : ℝ≥0) (base : (t : ℝ) - (r^2 : ℝ≥0) ∈ I)
    (ts : (t : ℝ) ∈ Icc (-2) (-1))
    (sb : (t : ℝ) - (r : ℝ)^2 ∈ Icc (-3) (-1)) (small : 2 * b * r ≤ 1/2)
    (q : F.SpaceTime) (qs : (q.time : ℝ) ∈ Icc (-2) (-1))
    (member : q ∈ F.parabolicBall ⟨t,A.phiInv t x⟩ r base) :
    dist x (A.phi q.time q.point) ≤ (2 + 8 * (a + b * dist o x)) * r := by
  let s : I := ⟨(t : ℝ) - (r^2 : ℝ≥0),base⟩
  let y := A.phi q.time q.point
  have clock : (s : ℝ) = (t : ℝ) - (r : ℝ)^2 := by simp only [s,NNReal.coe_pow]
  have live : (s : ℝ) ∈ Icc (-3) (-1) := by simpa only [clock] using sb
  have st : s ≤ t := sub_le_self _ (NNReal.coe_nonneg _)
  obtain ⟨sq,late,cost⟩ := member
  have upper : (q.time : ℝ) ≤ (t : ℝ) + (r : ℝ)^2 := by simpa only [NNReal.coe_pow] using late
  have root {w : I} (uw : (w : ℝ) ≤ t + (r : ℝ)^2) :
      Real.sqrt ((w : ℝ)-s) ≤ 2 * r := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity,?_⟩
    rw [clock]
    nlinarith only [uw,sq_nonneg (r : ℝ)]
  let coeff (z : X) := a + b * dist o z
  have pos (z : X) : 0 ≤ coeff z := add_nonneg ha (mul_nonneg hb dist_nonneg)
  have top (w : I) (sw : s ≤ w) (valid : (w : ℝ) ∈ Icc (-2) (-1))
      (uw : (w : ℝ) ≤ t + (r : ℝ)^2) (z : X) :
      (∫⁻ v, edist (A.phiInv s z) v ∂F.kernel s w sw (A.phiInv w z)) ≤
        ENNReal.ofReal (coeff z * (2 * r)) :=
    (drift s w sw live valid z).trans (ENNReal.ofReal_mono
      (mul_le_mul_of_nonneg_left (root uw) (pos z)))
  have priced : wassersteinOnePrimal (F.kernelProbability s t st (A.phiInv t x))
      (F.kernelProbability s q.time sq (A.phiInv q.time y)) ≤ ENNReal.ofReal (r : ℝ) := by
    simpa only [y,A.phiInv_phi,ENNReal.ofReal_coe_nnreal] using cost.le
  have distance := soliton_model_distance_le_of_two_physical_moments A s t q.time st sq x y
    (mul_nonneg (pos x) (by positivity)) r.coe_nonneg (mul_nonneg (pos y) (by positivity))
    (top t st ts (le_add_of_nonneg_right (sq_nonneg _)) x) (top q.time sq qs upper y) priced
  have unit : (1 : ℝ≥0) ≤ solitonScale s := NNReal.one_le_sqrt.mpr
    (Real.one_le_toNNReal.mpr (by linarith only [live.2]))
  have native : dist x y ≤ (solitonScale s : ℝ) * dist x y := by
    simpa only [NNReal.coe_one,one_mul] using mul_le_mul_of_nonneg_right
      (NNReal.coe_le_coe.mpr unit) (dist_nonneg (x := x) (y := y))
  have triangle : coeff y ≤ coeff x + b * dist x y := by
    dsimp only [coeff]
    have tri := mul_le_mul_of_nonneg_left (dist_triangle o x y) hb
    rw [mul_add] at tri
    linarith only [tri]
  have lhs := (native.trans distance).trans (add_le_add (le_refl _)
    (mul_le_mul_of_nonneg_right triangle (show 0 ≤ 2 * (r : ℝ) by positivity)))
  have absorb := mul_le_mul_of_nonneg_right small (dist_nonneg (x := x) (y := y))
  change dist x y ≤ (2 + 8 * coeff x) * r
  nlinarith only [lhs,absorb]

end RicciFlow.VolumeDichotomy
