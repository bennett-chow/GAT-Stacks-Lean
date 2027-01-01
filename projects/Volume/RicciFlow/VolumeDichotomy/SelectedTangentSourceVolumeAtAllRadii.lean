/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.InteriorTangentReferenceBalls
import RicciFlow.VolumeDichotomy.SelectedTangentRetainedBallCenters
import RicciFlow.VolumeDichotomy.TangentReferenceKernelDistance
import RicciFlow.VolumeDichotomy.TangentScaledGaussian

/-! # Uniform source ball volume along a retained interior tangent

The reference ball uses the original regular chart and its ordinary heat kernel.
The conjugate probability of the selected pole controls the other endpoint.
Bishop volume comparison is Chow–Lu–Ni, *Hamilton's Ricci Flow*,
GSM77/tex/chapters/chapter1.tex, theorem `Thm bish vol compr`, with K = 0.
-/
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
/-- At the prescribed source representatives one positive constant controls every ball
whose scaled radius is at most the row's length scale. The starting row is independent
of the radius. This estimate uses only the two actual kernel masses and the geometry
of the regular source slices. -/
theorem source_ball_lower_through_length_scale_of_retained_centers
    (hscale : Tendsto (fun n => (scale n : ℝ)) atTop atTop)
    (hF : (closedLimitStrictPast Q hfull).IsHConcentrated (bamlerHn 4))
    (hRic : ∀ φ : (closedLimitStrictPast Q hfull).RegularChart,
      ∀ t ∈ φ.openTimes, ∀ x, ∀ v : TangentSpace (𝓡 φ.dim) x,
        0 ≤ ricciTensor (φ.metric t) x v v)
    (A : InteriorReferenceChart Q hfull hb)
    (p : T.flow.Slice ⟨S.time,S.mem_times none⟩)
    (κ : ℕ → ℕ) (mono : StrictMono κ)
    (ht : ∀ o : Option ℕ, S.time ∈ S.correspondence.times (o.map κ))
    (point : ∀ n, (S.normalized hint (κ n)).model.M)
    (approach : Tendsto (fun n => S.correspondence.embedding (some (κ n)) ⟨S.time,ht (some n)⟩
      ((S.normalized hint (κ n)).identify (point n))) atTop
        (𝓝 (S.correspondence.embedding none ⟨S.time,ht none⟩
          p))) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ᶠ n in atTop, ∀ r : ℝ, 0 < r →
      r ≤ (scale (S.subseq (κ n)) : ℝ) →
        ENNReal.ofReal (γ * r^4) ≤ riemannianVolumeMeasure (𝓡 4)
          (S.normalized hint (κ n)).model.M (S.normalized hint (κ n)).model.metric
          (riemannianBallOf (S.normalized hint (κ n)).model.metric (point n) r) := by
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
    p κ mono ht point approach
  obtain ⟨bound,hbound,hdistance⟩ := exists_reference_distance_bound_of_two_terminal_masses
    F hF B A.future hBT z A.pole (b-1) 1 radius (by dsimp [B,interiorPoleTime]; linarith)
    zero_le_one hradius.le hβ hβref
  let c (n : ℕ) : ℝ := scale (S.subseq n)
  have hc (n : ℕ) : 0 < c n :=
    NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr (NeZero.ne (scale (S.subseq n))))
  have hcinf : Tendsto c atTop atTop := hscale.comp S.strict.tendsto_atTop
  have hsmall : ∀ᶠ n in atTop, 3/c (κ n) ≤ 1 := by
    have ht := (tendsto_inv_atTop_zero.comp (hcinf.comp mono.tendsto_atTop)).const_mul 3
    have he : ∀ᶠ n in atTop, 3*(c (κ n))⁻¹ < 1 :=
      ht.eventually (gt_mem_nhds (by norm_num))
    simpa only [div_eq_mul_inv] using he.mono (fun _ hi => hi.le)
  have hwindow : ∀ᶠ n in atTop, b-1 ≤ (S.physicalTime (κ n) : ℝ) := by
    have ht := S.physicalTime_tendsto.comp mono.tendsto_atTop
    exact (ht.eventually (lt_mem_nhds (by linarith : b-1 < b))).mono (fun _ hi => hi.le)
  have hdist : ∀ᶠ n in atTop,
      riemannianEDistOf (S.original hint (κ n)).model.metric (point n)
        (S.referenceCenter hint A (κ n)) ≤ ENNReal.ofReal bound := by
    filter_upwards [mass,mono.tendsto_atTop.eventually hmref,hsmall,hwindow]
      with n hmz hmr hsm hwin
    have hz : β ≤ (F.kernel (S.physicalTime (κ n)) B (hsB _) z).real
        (Metric.ball ((S.original hint (κ n)).identify (point n))
          (3/c (κ n))) := by
      simpa only [family,normalized,c] using
        (show β ≤ _ from
          (interiorScaledSourceRealization_ball_mass_original Q hfull hb z
            (scale (S.subseq (κ n))) ⟨S.time,S.native_mem_times (κ n)⟩
            (S.physical_good _) (hint _) (point n) 3) ▸ hmz)
    have hd := hdistance (S.physicalTime (κ n)) hwin (hsB _)
      ((S.original hint (κ n)).identify (point n))
      ((S.original hint (κ n)).identify (S.referenceCenter hint A (κ n)))
      (3/c (κ n)) hsm hz hmr
    have he : edist ((S.original hint (κ n)).identify (point n))
        ((S.original hint (κ n)).identify
          (S.referenceCenter hint A (κ n))) ≤ ENNReal.ofReal bound := by
      rw [edist_dist]
      exact ENNReal.ofReal_le_ofReal hd
    exact (S.original hint (κ n)).reference_edist_le _ _ he
  refine ⟨vref / (bound + radius + 1)^4,
    div_pos hvref (pow_pos (by linarith) _),?_⟩
  filter_upwards [hdist,mono.tendsto_atTop.eventually hvballs] with n hd volume
  intro r hr hrScale
  have ratio : (c (κ n))⁻¹ * r ≤ 1 := by
    rw [inv_mul_eq_div]
    exact (div_le_one (hc _)).mpr hrScale
  have small : (c (κ n))⁻¹ * r ≤ bound + radius + 1 := by linarith
  have lower := length_rescaled_ball_lower_of_reference
    (S.original hint (κ n)).model.metric (point n) (S.referenceCenter hint A (κ n))
    (S.original hint (κ n)).riemannianMetricComplete
    (interiorOriginalSourceRealization_ricci_nonneg Q hfull hb z (scale (S.subseq (κ n)))
      ⟨S.time,S.native_mem_times (κ n)⟩ (S.physical_good _) (hint _) (fun φ ht => hRic φ _ ht))
    hbound.le hradius hvref hd volume (inv_pos.mpr (hc _)) hr small
  simp only [inv_inv,finrank_euclideanSpace_fin] at lower
  change ENNReal.ofReal (vref/(bound+radius+1)^4*r^4) ≤
    riemannianVolumeMeasure (𝓡 4) (S.original hint (κ n)).model.M
      (scaleMetric ((c (κ n))^2) (sq_pos_of_pos (hc (κ n))) (S.original hint (κ n)).model.metric)
      (riemannianBallOf
        (scaleMetric ((c (κ n))^2) (sq_pos_of_pos (hc (κ n))) (S.original hint (κ n)).model.metric)
        (point n) r)
  exact lower

/-- Representatives of one target point in its retained correspondence, with bounds on
the actual conjugate probability and the normalized Riemannian ball volumes. -/
structure SourceCentersWithVolume
    (target : T.flow.Slice ⟨S.time, S.mem_times none⟩) where
  rows : ℕ → ℕ
  strict : StrictMono rows
  retained : ∀ o : Option ℕ, S.time ∈ S.correspondence.times (o.map rows)
  point : ∀ n, (S.normalized hint (rows n)).model.M
  approaches : Tendsto (fun n => S.correspondence.embedding (some (rows n))
    ⟨S.time,retained (some n)⟩ ((S.normalized hint (rows n)).identify (point n))) atTop
      (𝓝 (S.correspondence.embedding none ⟨S.time,retained none⟩ target))
  positive_mass : ∃ β > (0 : ℝ), ∀ᶠ n in atTop, β ≤
    ((S.family (some (rows n))).conjugate.probability
      ⟨S.time,S.mem_times (some (rows n))⟩).toMeasure.real
      (Metric.ball ((S.normalized hint (rows n)).identify (point n)) 3)
  ball_volume : ∃ γ > (0 : ℝ), ∀ᶠ n in atTop, ∀ r : ℝ, 0 < r →
    r ≤ (scale (S.subseq (rows n)) : ℝ) →
      ENNReal.ofReal (γ * r^4) ≤ riemannianVolumeMeasure (𝓡 4)
        (S.normalized hint (rows n)).model.M (S.normalized hint (rows n)).model.metric
        (riemannianBallOf (S.normalized hint (rows n)).model.metric (point n) r)

/-- Choose the representatives of a specified target point and their volume constants
before choosing a radius or a pointed metric comparison. Their normalized heat balls
also retain one fixed positive mass. -/
theorem exists_retained_centers_with_native_heat_mass_and_ball_volume
    (hscale : Tendsto (fun n => (scale n : ℝ)) atTop atTop)
    (hF : (closedLimitStrictPast Q hfull).IsHConcentrated (bamlerHn 4))
    (hRic : ∀ φ : (closedLimitStrictPast Q hfull).RegularChart,
      ∀ t ∈ φ.openTimes, ∀ x, ∀ v : TangentSpace (𝓡 φ.dim) x,
        0 ≤ ricciTensor (φ.metric t) x v v)
    (A : InteriorReferenceChart Q hfull hb)
    (p : T.flow.Slice ⟨S.time,S.mem_times none⟩) :
    Nonempty (S.SourceCentersWithVolume hint p) := by
  obtain ⟨κ,mono,ht,point,approach,mass⟩ := S.exists_centers_with_positive_retained_ball_mass hint p
  exact ⟨⟨κ,mono,ht,point,approach,mass,
    S.source_ball_lower_through_length_scale_of_retained_centers
      hint hscale hF hRic A p κ mono ht point approach⟩⟩

end SelectedInteriorTangentSlices
end RicciFlow.VolumeDichotomy
