/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.VolumeDichotomy.InteriorTangentReferenceBalls
import RicciFlow.VolumeDichotomy.CMZKernelMass
import RicciFlow.VolumeDichotomy.TangentReferenceKernelDistance
import RicciFlow.VolumeDichotomy.TangentScaledGaussian

/-! The actual reference-ball contradiction at a selected negative tangent
time. Native kernel masses, source Ricci sign and the reference chart are
combined internally; no reference distance, ball volume or target Ricci sign
is assumed. -/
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

/-- A genuine smooth shrinking tangent comparison is Gaussian. The proof
uses actual selected original good slices and constructs all mass, volume,
reference-distance, completeness and target Ricci inputs internally. -/
theorem shrinking_slice_isGaussian
    (hscale : Tendsto (fun n => (scale n : ℝ)) atTop atTop)
    (hF : (closedLimitStrictPast Q hfull).IsHConcentrated (bamlerHn 4))
    (hRic : ∀ φ : (closedLimitStrictPast Q hfull).RegularChart,
      ∀ t ∈ φ.openTimes, ∀ x, ∀ v : TangentSpace (𝓡 φ.dim) x,
        0 ≤ ricciTensor (φ.metric t) x v v)
    (A : InteriorReferenceChart Q hfull hb)
    (R₀ : ShrinkerSliceRealization (I := 𝓡 4) (T.flow.Slice ⟨S.time,S.mem_times none⟩))
    (D : CMZPointedSliceComparison S.family S.mem_times (S.normalized hint)
      R₀.toRiemannianSliceRealization)
    (hCN : CarrilloNiShrinkerZeroAVRStatement R₀.model.metric R₀.potential R₀.sigma) :
    isGaussianGradientRicciSoliton (E := EuclideanSpace ℝ (Fin 4))
      R₀.model.metric R₀.potential R₀.sigma := by
  classical
  let : ConnectedSpace R₀.model.M := R₀.connected
  let F := closedLimitStrictPast Q hfull
  let B : Iio h := interiorPoleTime hb
  have hBT : B ≤ A.future := by
    change b+0 ≤ (A.future : ℝ)
    linarith [A.right_gt,A.later_gt,A.future_gt]
  have hsB (i : ℕ) : S.physicalTime i ≤ B := by
    change (S.physicalTime i : ℝ) ≤ b+0
    linarith [S.physicalTime_lt i]
  obtain ⟨radius,βref,vref,hradius,hβref,hvref,hmref,hvballs⟩ := S.exists_reference_balls hint A
  obtain ⟨β,hβ,hmass⟩ := D.exists_eventually_kernel_ball_mass
  obtain ⟨bound,hbound,hdistance⟩ := exists_reference_distance_bound_of_two_terminal_masses
    F hF B A.future hBT z A.pole (b-1) 1 radius (by dsimp [B,interiorPoleTime]; linarith)
    zero_le_one hradius.le hβ hβref
  let c (n : ℕ) : ℝ := scale (S.subseq n)
  have hc (n : ℕ) : 0 < c n :=
    NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr (NeZero.ne (scale (S.subseq n))))
  have hcinf : Tendsto c atTop atTop := hscale.comp S.strict.tendsto_atTop
  have hsmall : ∀ᶠ n in atTop, 3/c (D.subseq n) ≤ 1 := by
    have ht := (tendsto_inv_atTop_zero.comp (hcinf.comp D.strict.tendsto_atTop)).const_mul 3
    have he : ∀ᶠ n in atTop, 3*(c (D.subseq n))⁻¹ < 1 :=
      ht.eventually (gt_mem_nhds (by norm_num))
    simpa only [div_eq_mul_inv] using he.mono (fun _ hi => hi.le)
  have hwindow : ∀ᶠ n in atTop, b-1 ≤ (S.physicalTime (D.subseq n) : ℝ) := by
    have ht := S.physicalTime_tendsto.comp D.strict.tendsto_atTop
    exact (ht.eventually (lt_mem_nhds (by linarith : b-1 < b))).mono (fun _ hi => hi.le)
  let X : PointedRiemannianSeq (𝓡 4) := ⟨fun n =>
    (S.original hint n).model.repoint (D.point n)⟩
  have hdist : ∀ᶠ n in atTop,
      riemannianEDistOf (X.obj (D.subseq n)).metric (X.obj (D.subseq n)).basepoint
        (S.referenceCenter hint A (D.subseq n)) ≤ ENNReal.ofReal bound := by
    filter_upwards [hmass,D.strict.tendsto_atTop.eventually hmref,hsmall,hwindow]
      with n hmz hmr hsm hwin
    have hz : β ≤ (F.kernel (S.physicalTime (D.subseq n)) B (hsB _) z).real
        (Metric.ball ((S.original hint (D.subseq n)).identify (D.point (D.subseq n)))
          (3/c (D.subseq n))) := by
      simpa only [family,normalized,c] using
        (show β ≤ _ from
          (interiorScaledSourceRealization_ball_mass_original Q hfull hb z
            (scale (S.subseq (D.subseq n))) ⟨S.time,S.native_mem_times (D.subseq n)⟩
            (S.physical_good _) (hint _) (D.point (D.subseq n)) 3) ▸ hmz)
    have hd := hdistance (S.physicalTime (D.subseq n)) hwin (hsB _)
      ((S.original hint (D.subseq n)).identify (D.point (D.subseq n)))
      ((S.original hint (D.subseq n)).identify (S.referenceCenter hint A (D.subseq n)))
      (3/c (D.subseq n)) hsm hz hmr
    have he : edist ((S.original hint (D.subseq n)).identify (D.point (D.subseq n)))
        ((S.original hint (D.subseq n)).identify
          (S.referenceCenter hint A (D.subseq n))) ≤ ENNReal.ofReal bound := by
      rw [edist_dist]
      exact ENNReal.ofReal_le_ofReal hd
    exact (S.original hint (D.subseq n)).reference_edist_le _ _ he
  apply scalar_scaled_tangent_isGaussian_of_reference_ball X (S.referenceCenter hint A)
    (fun n => (S.original hint n).riemannianMetricComplete)
    (fun n => interiorOriginalSourceRealization_ricci_nonneg Q hfull hb z
      (scale (S.subseq n)) ⟨S.time,S.native_mem_times n⟩ (S.physical_good n) (hint _)
      (fun φ ht => hRic φ _ ht)) D.strict hbound.le hradius hvref hdist
    (D.strict.tendsto_atTop.eventually hvballs) c hc hcinf
    D.maps D.metric D.canonical R₀.toRiemannianSliceRealization.metricComplete
    R₀.potential R₀.sigma R₀.soliton
    R₀.sigma_pos hCN

end SelectedInteriorTangentSlices
end RicciFlow.VolumeDichotomy
