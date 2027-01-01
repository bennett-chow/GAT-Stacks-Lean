/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.InteriorTangentReferenceBalls
import RicciFlow.VolumeDichotomy.SelectedTangentRetainedBallCenters
import RicciFlow.VolumeDichotomy.TangentReferenceKernelDistance
import RicciFlow.VolumeDichotomy.TangentScaledGaussian

/-! # Gaussian detection from pointed metrics at the retained tangent slice -/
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

/-- On the selected comparison rows, a pointed smooth metric limit at centers
converging in the retained ambient slice is Gaussian. One native ball per row
carries the heat mass needed for the reference-distance argument. -/
theorem shrinking_slice_isGaussian_of_retained_pointed_metrics
    (hscale : Tendsto (fun n => (scale n : ℝ)) atTop atTop)
    (hF : (closedLimitStrictPast Q hfull).IsHConcentrated (bamlerHn 4))
    (hRic : ∀ φ : (closedLimitStrictPast Q hfull).RegularChart,
      ∀ t ∈ φ.openTimes, ∀ x, ∀ v : TangentSpace (𝓡 φ.dim) x,
        0 ≤ ricciTensor (φ.metric t) x v v)
    (A : InteriorReferenceChart Q hfull hb)
    (R₀ : ShrinkerSliceRealization (I := 𝓡 4) (T.flow.Slice ⟨S.time,S.mem_times none⟩))
    (κ : ℕ → ℕ) (mono : StrictMono κ)
    (ht : ∀ o : Option ℕ, S.time ∈ S.correspondence.times (o.map κ))
    (point : ∀ n, (S.normalized hint (κ n)).model.M)
    (approach : Tendsto (fun n => S.correspondence.embedding (some (κ n)) ⟨S.time,ht (some n)⟩
      ((S.normalized hint (κ n)).identify (point n))) atTop
        (𝓝 (S.correspondence.embedding none ⟨S.time,ht none⟩
          (R₀.identify R₀.model.basepoint))))
    (θ : ℕ → ℕ) (strict : StrictMono θ)
    (maps : PointedRiemannianConvergenceMaps
      (⟨fun n => (S.normalized hint (κ n)).model.repoint (point n)⟩ :
        PointedRiemannianSeq (𝓡 4)) R₀.model θ)
    (metric : MetricConvergenceData maps)
    (canonical : ∀ n, metric.domain n = CanonicalMetricCompactness.canonicalSourceData maps n)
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
  obtain ⟨β,hβ,mass⟩ := S.positive_retained_ball_mass_of_converging_centers hint
    (R₀.identify R₀.model.basepoint) κ mono ht point approach
  have hmass := strict.tendsto_atTop.eventually mass
  let l := κ ∘ θ
  have seq := mono.comp strict
  obtain ⟨bound,hbound,hdistance⟩ := exists_reference_distance_bound_of_two_terminal_masses
    F hF B A.future hBT z A.pole (b-1) 1 radius (by dsimp [B,interiorPoleTime]; linarith)
    zero_le_one hradius.le hβ hβref
  let c (n : ℕ) : ℝ := scale (S.subseq n)
  have hc (n : ℕ) : 0 < c n :=
    NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr (NeZero.ne (scale (S.subseq n))))
  have hcinf : Tendsto c atTop atTop := hscale.comp S.strict.tendsto_atTop
  have hsmall : ∀ᶠ n in atTop, 3/c (l n) ≤ 1 := by
    have ht := (tendsto_inv_atTop_zero.comp (hcinf.comp seq.tendsto_atTop)).const_mul 3
    have he : ∀ᶠ n in atTop, 3*(c (l n))⁻¹ < 1 :=
      ht.eventually (gt_mem_nhds (by norm_num))
    simpa only [div_eq_mul_inv] using he.mono (fun _ hi => hi.le)
  have hwindow : ∀ᶠ n in atTop, b-1 ≤ (S.physicalTime (l n) : ℝ) := by
    have ht := S.physicalTime_tendsto.comp seq.tendsto_atTop
    exact (ht.eventually (lt_mem_nhds (by linarith : b-1 < b))).mono (fun _ hi => hi.le)
  let X : PointedRiemannianSeq (𝓡 4) := ⟨fun n =>
    (S.original hint (κ n)).model.repoint (point n)⟩
  have hdist : ∀ᶠ n in atTop,
      riemannianEDistOf (X.obj (θ n)).metric (X.obj (θ n)).basepoint
        (S.referenceCenter hint A (l n)) ≤ ENNReal.ofReal bound := by
    filter_upwards [hmass,seq.tendsto_atTop.eventually hmref,hsmall,hwindow]
      with n hmz hmr hsm hwin
    have hz : β ≤ (F.kernel (S.physicalTime (l n)) B (hsB _) z).real
        (Metric.ball ((S.original hint (l n)).identify (point (θ n)))
          (3/c (l n))) := by
      simpa only [family,normalized,c] using
        (show β ≤ _ from
          (interiorScaledSourceRealization_ball_mass_original Q hfull hb z
            (scale (S.subseq (l n))) ⟨S.time,S.native_mem_times (l n)⟩
            (S.physical_good _) (hint _) (point (θ n)) 3) ▸ hmz)
    have hd := hdistance (S.physicalTime (l n)) hwin (hsB _)
      ((S.original hint (l n)).identify (point (θ n)))
      ((S.original hint (l n)).identify (S.referenceCenter hint A (l n)))
      (3/c (l n)) hsm hz hmr
    have he : edist ((S.original hint (l n)).identify (point (θ n)))
        ((S.original hint (l n)).identify
          (S.referenceCenter hint A (l n))) ≤ ENNReal.ofReal bound := by
      rw [edist_dist]
      exact ENNReal.ofReal_le_ofReal hd
    exact (S.original hint (l n)).reference_edist_le _ _ he
  apply scalar_scaled_tangent_isGaussian_of_reference_ball X
    (fun n => S.referenceCenter hint A (κ n))
    (fun n => (S.original hint (κ n)).riemannianMetricComplete)
    (fun n => interiorOriginalSourceRealization_ricci_nonneg Q hfull hb z
      (scale (S.subseq (κ n))) ⟨S.time,S.native_mem_times (κ n)⟩ (S.physical_good (κ n)) (hint _)
      (fun φ ht => hRic φ _ ht)) strict hbound.le hradius hvref hdist
    (seq.tendsto_atTop.eventually hvballs) (fun n => c (κ n)) (fun n => hc (κ n))
    (hcinf.comp mono.tendsto_atTop)
    maps metric canonical R₀.toRiemannianSliceRealization.metricComplete
    R₀.potential R₀.sigma R₀.soliton
    R₀.sigma_pos hCN

end SelectedInteriorTangentSlices
end RicciFlow.VolumeDichotomy
