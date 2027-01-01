/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.Bamler.MetricFlow.StarDimension
import RicciFlow.Bamler.MetricFlow.Soliton
import RicciFlow.VolumeDichotomy.TangentRetainedRegularity

/-! # A local first-moment bound gives spatial diameters of actual P-star balls

This is the upper-containment implication in Bamler III, arXiv v2,
Claim `Cl_HK_no_drift_c`. The first-moment estimate is required only along the
realized soliton trajectories in the specified model domain. In particular, no
estimate at the possibly remote parabolic-cover center or ordinary volume bound
is used. Wasserstein triangle/Dirac conventions agree with MSM293,
`tex/Chapter-06.tex`, equation `eq:1-Wasserstein defin sup` and the following
triangle inequality and Dirac example. Distances are the native slice distances
and the model distance related
by `SolitonModel.dist_eq`.
-/
noncomputable section
open Set Metric MeasureTheory MeasureTheory.ProbabilityMeasure Bamler Bamler.MetricFlow
open scoped NNReal ENNReal
universe u
namespace RicciFlow.VolumeDichotomy

/-- Two bounded first moments and two costs to one common probability control the
actual distance between the first-moment basepoints. All costs may be infinite. -/
theorem edist_le_of_two_local_kernel_moments
    {Z : Type u} [MetricSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    [SecondCountableTopology Z] [StandardBorelSpace Z]
    (a b : Z) (ν κ₁ κ₂ : ProbabilityMeasure Z) (d r : ℝ≥0∞)
    (ha : wassersteinOnePrimal (Measure.dirac a).toProbabilityMeasure κ₁ ≤ d)
    (hb : wassersteinOnePrimal (Measure.dirac b).toProbabilityMeasure κ₂ ≤ d)
    (h₁ : wassersteinOnePrimal ν κ₁ ≤ r) (h₂ : wassersteinOnePrimal ν κ₂ ≤ r) :
    edist a b ≤ d + (r + r) + d := by
  have mid : wassersteinOnePrimal κ₁ κ₂ ≤ r + r := by
    apply (wassersteinOnePrimal_triangle κ₁ ν κ₂).trans
    exact add_le_add (by simpa only [wassersteinOnePrimal_comm] using h₁) h₂
  have last : wassersteinOnePrimal κ₁ (Measure.dirac b).toProbabilityMeasure ≤ r + r + d := by
    apply (wassersteinOnePrimal_triangle κ₁ κ₂ (Measure.dirac b).toProbabilityMeasure).trans
    exact add_le_add mid (by simpa only [wassersteinOnePrimal_comm] using hb)
  rw [← wassersteinOnePrimal_dirac_dirac_of_borel a b]
  apply (wassersteinOnePrimal_triangle (Measure.dirac a).toProbabilityMeasure κ₁
    (Measure.dirac b).toProbabilityMeasure).trans
  simpa only [add_assoc] using add_le_add ha last

/-- A volume-independent drift coefficient on one model domain controls the diameter
of its intersection with each actual original P-star ball on the negative slab.
The input is the literal Dirac-to-kernel first moment; no density or volume premise
is substituted for it. The same realized slice maps appear in the input and output. -/
theorem solitonModel_starBall_slice_diameter_of_local_first_moment
    (Q : MetricFlowPair.{u} (Iic (0 : ℝ)))
    {hI : IsSolitonTimes (Q.times ∩ Iio (0 : ℝ))}
    {X : Type u} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    (S : SolitonModel hI (tangentNegativeFlow Q) (tangentNegativeConjugate Q) X)
    (U : Set X) (D : ℝ≥0)
    (drift : ∀ (s t : ↥(Q.times ∩ Iio (0 : ℝ))) (hst : s ≤ t),
      (s : ℝ) ∈ Icc (-3) (-1) → (t : ℝ) ∈ Icc (-2) (-1) → ∀ x ∈ U,
      (∫⁻ z, edist (S.phiInv s x) z ∂Q.flow.kernel
        ⟨s, ((mem_inter_iff _ _ _).mp s.2).1⟩ ⟨t, ((mem_inter_iff _ _ _).mp t.2).1⟩ hst (S.phiInv
    t x)) ≤
          ((D * NNReal.sqrt (Real.toNNReal ((t : ℝ) - s)) : ℝ≥0) : ℝ≥0∞))
    (t : ↥(Q.times ∩ Iio (0 : ℝ))) (ht : (t : ℝ) ∈ Icc (-2) (-1))
    (r : ℝ≥0) (hr : r ≤ 1 / 2) (c : Q.flow.SpaceTime)
    (x y : X) (hx : x ∈ U) (hy : y ∈ U)
    (hitx : (⟨⟨t, ((mem_inter_iff _ _ _).mp t.2).1⟩, S.phiInv t x⟩ : Q.flow.SpaceTime) ∈
    Q.flow.starBall c r)
    (hity : (⟨⟨t, ((mem_inter_iff _ _ _).mp t.2).1⟩, S.phiInv t y⟩ : Q.flow.SpaceTime) ∈
    Q.flow.starBall c r) :
    dist x y ≤ (((2 + 4 * D) * r : ℝ≥0) : ℝ) := by
  obtain ⟨hb, hitx⟩ := mem_iUnion.mp hitx
  rw [starBall_eq_parabolicBall hb] at hity
  obtain ⟨hbt, hup, hcostx⟩ := hitx
  obtain ⟨_, _, hcosty⟩ := hity
  let b : Q.times := ⟨(c.time : ℝ) - (r ^ 2 : ℝ≥0), hb⟩
  have bt : (b : ℝ) ≤ t := hbt
  have upper : (t : ℝ) ≤ c.time + (r : ℝ) ^ 2 := by
    simpa only [NNReal.coe_pow] using hup
  have rsmall : (r : ℝ) ≤ 1 / 2 := by exact_mod_cast hr
  have rpos : (0 : ℝ) ≤ r := NNReal.coe_nonneg r
  have rSq : (r : ℝ) ^ 2 ≤ 1 / 4 := by
    nlinarith only [mul_le_mul rsmall rsmall rpos (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  have blow : -3 ≤ (b : ℝ) := by
    change -3 ≤ (c.time : ℝ) - (r : ℝ) ^ 2
    linarith only [upper, ht.1, rSq]
  have age : (t : ℝ) - b ≤ 2 * (r : ℝ) ^ 2 := by
    change (t : ℝ) - ((c.time : ℝ) - (r : ℝ) ^ 2) ≤ 2 * (r : ℝ) ^ 2
    linarith only [upper]
  have bupper : (b : ℝ) ≤ -1 := bt.trans ht.2
  let bm : ↥(Q.times ∩ Iio (0 : ℝ)) := ⟨b, b.2, mem_Iio.mpr (lt_of_le_of_lt bupper (by norm_num :
    (-1 : ℝ) < 0))⟩
  have sqrtAge : NNReal.sqrt (Real.toNNReal ((t : ℝ) - bm)) ≤ 2 * r := by
    apply NNReal.sqrt_le_iff_le_sq.mpr
    apply Real.toNNReal_le_iff_le_coe.mpr
    change (t : ℝ) - b ≤ ((2 * r : ℝ≥0) : ℝ) ^ 2
    norm_num only [NNReal.coe_mul, NNReal.coe_ofNat]
    nlinarith only [age, sq_nonneg (r : ℝ)]
  let T : Q.times := ⟨t, ((mem_inter_iff _ _ _).mp t.2).1⟩
  let zt (z : X) : Q.flow.Slice T := S.phiInv t z
  let zb (z : X) : Q.flow.Slice b := S.phiInv bm z
  have hst : b ≤ T := hbt
  have moment (z : X) (hz : z ∈ U) :
      wassersteinOnePrimal (Measure.dirac (zb z)).toProbabilityMeasure
        (Q.flow.kernelProbability b T hst (zt z)) ≤
          ((D * (2 * r) : ℝ≥0) : ℝ≥0∞) := by
    rw [wassersteinOnePrimal_dirac]
    exact (drift bm t bt ⟨blow, bupper⟩ ht z hz).trans
      (ENNReal.coe_le_coe.mpr (mul_le_mul le_rfl sqrtAge bot_le bot_le))
  have bound := edist_le_of_two_local_kernel_moments (zb x) (zb y)
    (Q.flow.kernelProbability b c.time (sub_le_self _ (NNReal.coe_nonneg _)) c.point)
    (Q.flow.kernelProbability b T hst (zt x))
    (Q.flow.kernelProbability b T hst (zt y))
    ((D * (2 * r) : ℝ≥0) : ℝ≥0∞) r (moment x hx) (moment y hy) hcostx.le hcosty.le
  have coefficient : ((D * (2 * r) : ℝ≥0) : ℝ≥0∞) + (r + r) +
      ((D * (2 * r) : ℝ≥0) : ℝ≥0∞) = (((2 + 4 * D) * r : ℝ≥0) : ℝ≥0∞) := by
    norm_cast
    ring
  rw [coefficient] at bound
  have distance : dist (zb x) (zb y) ≤ (((2 + 4 * D) * r : ℝ≥0) : ℝ) :=
    ENNReal.ofReal_le_coe.mp (by simpa only [edist_dist] using bound)
  have one : (1 : ℝ≥0) ≤ Real.toNNReal (-(b : ℝ)) :=
    Real.one_le_toNNReal.mpr (by linarith only [bupper])
  have scale : (1 : ℝ≥0) ≤ solitonScale (bm : ℝ) := by
    change (1 : ℝ≥0) ≤ NNReal.sqrt (Real.toNNReal (-(bm : ℝ)))
    exact NNReal.one_le_sqrt.mpr one
  have scaleEq : dist (zb x) (zb y) = (solitonScale (bm : ℝ) : ℝ) * dist x y := by
    change dist (S.phiInv bm x) (S.phiInv bm y) =
      (solitonScale (bm : ℝ) : ℝ) * dist x y
    rw [S.dist_eq, S.phi_phiInv, S.phi_phiInv]
  rw [scaleEq] at distance
  have scaleReal : (1 : ℝ) ≤ solitonScale (bm : ℝ) := by exact_mod_cast scale
  calc
    dist x y ≤ (solitonScale (bm : ℝ) : ℝ) * dist x y := by
      simpa only [one_mul] using
        mul_le_mul_of_nonneg_right scaleReal (show 0 ≤ dist x y from dist_nonneg)
    _ ≤ _ := distance

end RicciFlow.VolumeDichotomy
