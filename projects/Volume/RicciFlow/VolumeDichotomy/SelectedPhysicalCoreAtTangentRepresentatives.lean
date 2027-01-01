/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.SelectedTangentSourceVolumeAtAllRadii
import RicciFlow.VolumeDichotomy.TwoPolePhysicalCoreOnEveryEarlierSlice
import RicciFlow.VolumeDichotomy.ClosedTangentBasedClocks
import RicciFlow.Bamler.MetricFlow.SingletonConjugateFlow

/-! # The original terminal probability near each retained tangent representative -/
noncomputable section
open Bundle Manifold Set Filter MeasureTheory TopologicalSpace DifferentialGeometry
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Geometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Curvature
open Bamler Bamler.MetricFlow Bamler.MetricFlowPair Bamler.SmoothFlow
open scoped Bundle Manifold ContDiff Topology ENNReal NNReal
universe u
namespace RicciFlow.VolumeDichotomy
attribute [local instance] PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact PointedRiemannianManifold.t2TangentBundle
namespace SelectedInteriorTangentSlices
variable {h b : ℝ} {Q : MetricFlowPair.{u} (Iic h)} {hfull : Q.times = Iic h} {hb : b < h}
  {z : (closedLimitInteriorPast Q hfull hb).Slice ⟨0, by simp⟩}
  {T : MetricFlowPair.{u} (Iic (0 : ℝ))} {scale : ℕ → ℝ≥0} [∀ n, NeZero (scale n)]
  (S : SelectedInteriorTangentSlices Q hfull hb z T scale)
  (hint : ∀ t, (closedLimitStrictPast Q hfull).IsIntrinsicAt t)

set_option backward.isDefEq.respectTransparency false in
/-- Given the fraction to discard, a single physical radius suffices about the
retained representatives of the tangent point. The probability is that of the
original terminal pole, at the actual earlier physical times before rescaling. -/
theorem SourceCentersWithVolume.original_terminal_mass_in_one_physical_radius
    (diverges : Tendsto (fun i => (scale i : ℝ)) atTop atTop)
    (conc : Q.flow.IsHConcentrated (bamlerHn 4)) (pole : Q.HasSingletonSlice h)
    {q : T.flow.Slice ⟨S.time, S.mem_times none⟩} (P : S.SourceCentersWithVolume hint q)
    (δ : ℝ) (positive : 0 < δ) :
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ n in atTop,
      let k := P.rows n
      let old := S.original hint k
      let t := S.physicalTime k
      let τ : Q.times := ⟨t, hfull.ge (mem_Iic.mpr (le_of_lt (t.property : (t : ℝ) < h)))⟩
      1 - δ < (Q.conjugate.probability τ).toMeasure.real
        (Metric.ball (old.identify (P.point n)) A) := by
  let B := closedInteriorBasedPole Q hfull hb z
  let top : Q.times := ⟨h,hfull.ge (mem_Iic.mpr le_rfl)⟩
  let p := Classical.choice (Q.nonempty_slice top)
  let : Subsingleton (Q.flow.Slice top) := pole.choose_spec
  have clock : (B : ℝ) = b := by
    simp only [B, closedInteriorBasedPole, closedLimitInteriorPole, add_zero]
  have order : B ≤ top := hfull.le B.2
  obtain ⟨β, pos, mass⟩ := P.positive_mass
  obtain ⟨A, hA, tight⟩ := exists_physical_core_about_every_massive_interior_kernel_center
    Q.flow conc B top order z p (b-1) 1 β δ zero_lt_one pos positive
  refine ⟨A,hA,?_⟩
  let c (n : ℕ) : ℝ := scale (S.subseq (P.rows n))
  have grows : Tendsto c atTop atTop := (diverges.comp S.strict.tendsto_atTop).comp
    P.strict.tendsto_atTop
  have band := (S.physicalTime_tendsto.comp P.strict.tendsto_atTop).eventually
    (lt_mem_nhds (by linarith : b - 1 < b))
  filter_upwards [mass, grows.eventually_ge_atTop 3, band] with n based large late
  dsimp only
  let k := P.rows n
  let t := S.physicalTime k
  let τ : Q.times := ⟨t,hfull.ge (mem_Iic.mpr (le_of_lt (t.property : (t : ℝ) < h)))⟩
  let center := (S.original hint k).identify (P.point n)
  have sb : τ ≤ B := by
    change (t : ℝ) ≤ (B : ℝ)
    rw [clock]
    exact (S.physicalTime_lt k).le
  have small : 3 / c n ≤ 1 := (div_le_iff₀ (by linarith : 0 < c n)).mpr (by linarith)
  have earlier : β ≤ (Q.flow.kernel τ B sb z).real (Metric.ball center (3 / c n)) := by
    simpa only [family, normalized, c, k, t, τ, B, center] using
      (show β ≤ _ from (interiorScaledSourceRealization_ball_mass_original Q hfull hb z
        (scale (S.subseq k)) ⟨S.time, S.native_mem_times k⟩ (S.physical_good _) (hint _)
        (P.point n) 3) ▸ based)
  have heavy := earlier.trans (measureReal_mono (Metric.ball_subset_ball small))
  have tail := tight τ late.le sb center heavy
  rw [Q.conjugate.probability_eq_kernel_of_subsingleton top p τ (sb.trans order)]
  exact tail

end SelectedInteriorTangentSlices
end RicciFlow.VolumeDichotomy
