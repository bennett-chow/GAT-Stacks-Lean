import RicciFlow.CheegerNaber2015.FourManifold.BodyTypes.AngularMarks.Comparison

/-! The cutoff mass and radial mark recognize the genuine uncut middle shell. -/
noncomputable section
open Set Metric Manifold Function
open scoped Topology ContDiff Manifold
namespace DifferentialGeometry.FourManifold
open DifferentialGeometry.Geometry HarmonicRadius Metric.SplitCone
local notation "V" => EuclideanSpace ℝ (Fin 4)
local notation "J" => ModelWithCorners.prod 𝓘(ℝ) (𝓡 3)
local notation:max "Euc" n:arg => EuclideanSpace ℝ (Fin n)

def angularMassObservation (Q : RoundSphereQuotient V 3) (x : positiveRadius × Q.Q) : ℝ :=
  angularObservationCutoff x.1.val

theorem angularMassObservation_smooth (Q : RoundSphereQuotient V 3) :
    ContMDiff J 𝓘(ℝ) ∞ (angularMassObservation Q) := by
  have hr : ContMDiff J 𝓘(ℝ) ∞ (fun x : positiveRadius × Q.Q => x.1.val) :=
    contMDiff_subtype_val.comp contMDiff_fst
  exact contDiff_angularObservationCutoff.contMDiff.comp hr

theorem angularMassObservation_support (Q : RoundSphereQuotient V 3) :
    support (angularMassObservation Q) ⊆ roundShell Q 1 (15 / 8) :=
  fun _ hx => angularObservationCutoff_support hx

/-- Two real observations certify that a moving target point actually lies in the marked chart
and its inverse lies on the middle annulus, where all angular observations are uncut. -/
theorem shellObservation_mem_middle_of_mass {Q : RoundSphereQuotient V 3}
    {M : Type*} [TopologicalSpace M] [ChartedSpace V M]
    (e : PartialDiffeomorph J (𝓡 4) (positiveRadius × Q.Q) M ∞)
    {n : ℕ} (W : Q.Q → Euc n) {x : M} {t : ℝ} (ht : t ∈ Icc (11 / 8 : ℝ) (13 / 8))
    (hm : |shellObservation e (angularMassObservation Q) x - 1| < 1 / 32)
    (hr : |shellObservation e (angularObservationRow W none) x - t| < 1 / 32) :
    x ∈ e.target ∧ e.symm x ∈ roundShell Q (9 / 8) (7 / 4) := by
  have hx : x ∈ e.target := by
    by_contra h
    rw [shellObservation,indicator_of_notMem h] at hm
    norm_num at hm
  refine ⟨hx,?_⟩
  rw [shellObservation,indicator_of_mem hx,comp_apply] at hm hr
  let s := (e.symm x).1.val
  change |angularObservationCutoff s-1| < 1/32 at hm
  change |angularObservationCutoff s*s-t| < 1/32 at hr
  have hc : angularObservationCutoff s ≠ 0 := by intro he; rw [he] at hm; norm_num at hm
  have hs := angularObservationCutoff_support hc
  have hsp : 0 < s := (e.symm x).1.property
  have hmul : |s-angularObservationCutoff s*s| < 2/32 := calc
    _ = |1-angularObservationCutoff s| * s := by
      rw [show s-angularObservationCutoff s*s = (1-angularObservationCutoff s)*s by ring,
        abs_mul,show |s| = s from abs_of_pos hsp]
    _ = |angularObservationCutoff s-1| * s := by rw [abs_sub_comm]
    _ < 1/32 * s := mul_lt_mul_of_pos_right hm hsp
    _ ≤ 2/32 := by linarith [hs.2]
  have hst : |s-t| < 3/32 := calc
    _ ≤ |s-angularObservationCutoff s*s|+|angularObservationCutoff s*s-t| :=
      abs_sub_le _ _ _
    _ < _ := by linarith
  have hd := abs_lt.mp hst
  exact ⟨by change 9/8 ≤ s; linarith [ht.1,hd.1],by change s ≤ 7/4; linarith [ht.2,hd.2]⟩

end DifferentialGeometry.FourManifold
