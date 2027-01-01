/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscFiberMean

/-! # Compact chart margins for the terminal submean -/
noncomputable section
open Set Filter MeasureTheory ContinuousAlternatingMap Manifold Bundle
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.ComplexDifferential.ClosedForm
open DifferentialGeometry.ComplexDifferential.Kahler
open DifferentialGeometry.ComplexDifferential.Semipositive
open DifferentialGeometry.ComplexDifferential.DivisorNormal
open DifferentialGeometry.ComplexDifferential.CoordinateLog
open DifferentialGeometry.ComplexDifferential.CoordinateCrossing
open ComplexManifold ComplexManifold.PotentialCurrent
open ComplexManifold.PotentialCurrent.PositivityStokes
namespace DifferentialGeometry.PDE.RicciFlow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
attribute [local instance] ComplexManifold.realIsManifold
attribute [local instance] DifferentialGeometry.normedAddCommGroupTangentSpace
  DifferentialGeometry.normedSpaceTangentSpace
local notation "II" => 𝓘(ℝ, E)
variable [T2Space M] [SigmaCompactSpace M]
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Geometry.Connection

open DifferentialGeometry.Geometry.Curvature

open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.ComplexDifferential.KahlerDirichletHessian
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.VectorField
open scoped InnerProductSpace ENNReal
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

open DifferentialGeometry.Analysis.Parabolic.TimeSobolev

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩

/-- Localize the corrected potential to a measurable scalar.
A single margin and bound work for every center in each
compact interior, including its exceptional points. -/
def nativeDiscAnchorPatchContract : Prop :=
  ∀ {N : Type*} [NormedAddCommGroup N] [NormedSpace ℂ N] [FiniteDimensional ℂ N]
    [MeasurableSpace N] [BorelSpace N] (D : Set N) (F Q : N → ℝ), IsOpen D →
    (∀ z ∈ D, UpperSemicontinuousAt F z) → (∃ B : ℝ, ∀ z ∈ D, |F z| ≤ B) →
    (∀ z ∈ D, ContinuousAt Q z) →
    (∀ (G : ℂ → N) (R : ℝ), 1 < R →
      (∀ z ∈ Metric.ball (0 : ℂ) R, ContDiffAt ℂ 2 G z ∧ G z ∈ D) →
      let W := fun z => F (G z) + Q (G z)
      W 0 ≤ Real.circleAverage W 0 1) →
    let V := D.indicator (fun z => F z + Q z)
    Measurable V ∧ (∀ z ∈ D, UpperSemicontinuousAt V z) ∧
    ∀ K : Set N, IsCompact K → K ⊆ D →
      ∃ R M : ℝ, 0 < R ∧ ∀ p ∈ K, ∀ z ∈ Metric.ball p R,
        z ∈ D ∧ |V z| ≤ M ∧
        V p ≤ Real.circleAverage (fun a : ℂ => V (p + a • (z - p))) 0 1

open Metric

/-- The zero extension retains all the interior tests,
with room for a disc of radius two in the parameter. -/
theorem native_disc_anchor_patch : nativeDiscAnchorPatchContract := by
  intro N _ _ _ _ _ D F Q ho hf hb hq hw V
  let W := fun z => F z + Q z
  have hu (x) (hx : x ∈ D) : UpperSemicontinuousAt W x :=
    (hf x hx).add (hq x hx).upperSemicontinuousAt
  have he (z) (hz : z ∈ D) : V z = F z + Q z := Set.indicator_of_mem hz _
  have hm : Measurable V := by
    have hs : UpperSemicontinuousOn W D :=
      fun x hx => (hu x hx).upperSemicontinuousWithinAt D
    have hi := MeasurableEmbedding.subtype_coe ho.measurableSet
    have hv : V = Function.extend (Subtype.val : D → N) (D.domRestrict W) (0 : N → ℝ) := by
      funext z
      by_cases hz : z ∈ D
      · let x : D := ⟨z, hz⟩
        exact (he z hz).trans (hi.injective.extend_apply (D.domRestrict W) 0 x).symm
      have hn : ¬ ∃ x : D, (x : N) = z := by
        rintro ⟨x, rfl⟩
        exact hz x.property
      simp only [V, Set.indicator_of_notMem hz, Function.extend_apply' _ _ _ hn, Pi.zero_apply]
    rw [hv]
    exact hi.measurable_extend
      (upperSemicontinuousOn_iff_restrict.mpr hs).measurable measurable_zero
  refine ⟨hm, ?_, ?_⟩
  · intro x hx b hb'
    rw [he x hx] at hb'
    filter_upwards [ho.eventually_mem hx, hu x hx b hb'] with z hz hh
    exact (he z hz).trans_lt hh
  intro K hk hkd
  obtain ⟨r, hr, hs⟩ := hk.exists_cthickening_subset_open ho hkd
  obtain ⟨B, hB⟩ := hb
  have hc : ContinuousOn (fun z => |Q z|) (cthickening r K) :=
    fun z hz => (hq _ (hs hz)).abs.continuousWithinAt
  obtain ⟨C, hC⟩ := hk.cthickening.bddAbove_image hc
  refine ⟨r / 2, B + C, by positivity, ?_⟩
  intro p hp z hz
  have hball := closedBall_subset_cthickening hp r
  have hz' := hball (mem_closedBall.mpr ((mem_ball.mp hz).le.trans (half_le_self hr.le)))
  refine ⟨hs hz', ?_, ?_⟩
  · rw [he _ (hs hz')]
    exact (abs_add_le _ _).trans (add_le_add (hB _ (hs hz')) (hC (mem_image_of_mem _ hz')))
  let G := fun a : ℂ => p + a • (z - p)
  have hG (a) (ha : a ∈ ball (0 : ℂ) 2) : G a ∈ D := by
    apply hs
    apply hball
    rw [mem_closedBall, dist_eq_norm]
    simp only [G, add_sub_cancel_left, norm_smul]
    rw [mem_ball, dist_zero_right] at ha
    rw [mem_ball, dist_eq_norm] at hz
    exact (mul_le_mul_of_nonneg_right ha.le (norm_nonneg _)).trans (by linarith only [hz])
  have h := hw G 2 one_lt_two fun a ha => ⟨contDiffAt_const.add
      (contDiffAt_id.smul contDiffAt_const), hG a ha⟩
  have h0 : G 0 = p := by simp [G]
  change F (G 0) + Q (G 0) ≤ Real.circleAverage (fun a => F (G a) + Q (G a)) 0 1 at h
  rw [h0] at h
  rw [he _ (hkd hp)]
  refine h.trans_eq (Real.circleAverage_congr_sphere ?_)
  intro a ha
  have ha' : a ∈ ball (0 : ℂ) 2 := by
    rw [mem_sphere, abs_one] at ha
    exact mem_ball.mpr (ha.trans_lt one_lt_two)
  exact (he _ (hG _ ha')).symm

end DifferentialGeometry.PDE.RicciFlow
end
