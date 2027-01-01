/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import DifferentialGeometry.Geometry.Metric.Pullback.Local
import DifferentialGeometry.Geometry.Metric.Euclidean

/-! # The literal full metric on an actual product chart

The time domain is an open subtype, and the spatial metric is allowed to
vary with physical time. Joint smoothness of that literal family supplies
the full metric; no time-independent replacement of the slice metric is used.
-/
noncomputable section
open Set Bundle DifferentialGeometry DifferentialGeometry.Geometry
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

omit [FiniteDimensional ℝ E] [T2Space M] [IsManifold I ∞ M] in
private theorem timeSliceClock_derivative (J : TopologicalSpace.Opens ℝ)
    (p : J × M) (v : TangentSpace (𝓘(ℝ).prod I) p) :
    mfderiv (𝓘(ℝ).prod I) 𝓘(ℝ) (fun z : J × M => (z.1 : ℝ)) p v = v.1 := by
  have subtype : MDifferentiableAt 𝓘(ℝ) 𝓘(ℝ) (Subtype.val : J → ℝ) p.1 :=
    (contMDiff_subtype_val (I := 𝓘(ℝ)) (U := J) (n := ∞)).mdifferentiableAt (by simp)
  rw [show (fun z : J × M => (z.1 : ℝ)) = Subtype.val ∘ Prod.fst from rfl,
    mfderiv_comp p subtype mdifferentiableAt_fst, mfderiv_subtype_val, mfderiv_fst]
  rfl

private def spatialSliceForm (J : TopologicalSpace.Opens ℝ)
    (g : ℝ → SmoothRiemannianMetric I M) (p : J × M) :
    TangentSpace (𝓘(ℝ).prod I) p →L[ℝ] TangentSpace (𝓘(ℝ).prod I) p →L[ℝ] ℝ :=
  let D := mfderiv (𝓘(ℝ).prod I) I (Prod.snd : J × M → M) p
  (ContinuousLinearMap.precomp ℝ D).comp (((g p.1).inner p.2).comp D)

omit [FiniteDimensional ℝ E] [T2Space M] in
private theorem spatialSliceForm_apply (J : TopologicalSpace.Opens ℝ)
    (g : ℝ → SmoothRiemannianMetric I M) (p : J × M)
    (v w : TangentSpace (𝓘(ℝ).prod I) p) :
    spatialSliceForm J g p v w = (g p.1).inner p.2 v.2 w.2 := by
  simp only [spatialSliceForm, ContinuousLinearMap.comp_apply,
    mfderiv_snd]
  rfl

private def timeSliceForm (J : TopologicalSpace.Opens ℝ) (q : ℝ)
    (g : ℝ → SmoothRiemannianMetric I M) (p : J × M) :
    TangentSpace (𝓘(ℝ).prod I) p →L[ℝ] TangentSpace (𝓘(ℝ).prod I) p →L[ℝ] ℝ :=
  q • localPullInner (euclideanMetric (E := ℝ)) (fun z : J × M => (z.1 : ℝ)) p +
    spatialSliceForm J g p

set_option backward.isDefEq.respectTransparency false in
omit [FiniteDimensional ℝ E] [T2Space M] in
private theorem timeSliceForm_apply (J : TopologicalSpace.Opens ℝ) (q : ℝ)
    (g : ℝ → SmoothRiemannianMetric I M) (p : J × M)
    (v w : TangentSpace (𝓘(ℝ).prod I) p) :
    timeSliceForm J q g p v w = q * v.1 * w.1 + (g p.1).inner p.2 v.2 w.2 := by
  simp only [timeSliceForm, add_apply, smul_apply, smul_eq_mul,
    localPullInner_apply, timeSliceClock_derivative, spatialSliceForm_apply]
  have flat : (euclideanMetric (E := ℝ)).inner (p.1 : ℝ) v.1 w.1 = v.1 * w.1 := by
    change inner ℝ (v.1 : ℝ) (w.1 : ℝ) = v.1 * w.1
    exact Real.inner_apply _ _
  rw [flat]
  ring

set_option backward.isDefEq.respectTransparency false in
private theorem timeSliceForm_smooth (J : TopologicalSpace.Opens ℝ) (q : ℝ)
    (g : ℝ → SmoothRiemannianMetric I M)
    (joint : ContMDiff (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : J × M => TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun x : M => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
        p.2 ((g p.1).inner p.2))) :
    ContMDiff (𝓘(ℝ).prod I)
      ((𝓘(ℝ).prod I).prod 𝓘(ℝ, (ℝ × E) →L[ℝ] (ℝ × E) →L[ℝ] ℝ)) ∞
      (fun p : J × M => TotalSpace.mk' ((ℝ × E) →L[ℝ] (ℝ × E) →L[ℝ] ℝ)
        p (timeSliceForm J q g p)) := by
  have spatial : ContMDiff (𝓘(ℝ).prod I)
      ((𝓘(ℝ).prod I).prod 𝓘(ℝ, (ℝ × E) →L[ℝ] (ℝ × E) →L[ℝ] ℝ)) ∞
      (fun p : J × M => TotalSpace.mk' ((ℝ × E) →L[ℝ] (ℝ × E) →L[ℝ] ℝ)
        p (spatialSliceForm J g p)) := by
    apply contMDiff_continuousLinearMap_section_of_apply
      (V₂ := fun p : J × M => TangentSpace (𝓘(ℝ).prod I) p →L[ℝ] ℝ)
      (φ := spatialSliceForm J g)
    intro Y
    apply contMDiff_continuousLinearMap_section_of_apply
      (V₂ := fun _ : J × M => ℝ) (φ := fun p => spatialSliceForm J g p (Y p))
    intro W
    have spatialY : ContMDiff (𝓘(ℝ).prod I) I.tangent ∞
        (fun p : J × M => TotalSpace.mk' E p.2
          (mfderiv (𝓘(ℝ).prod I) I Prod.snd p (Y p))) :=
      (contMDiff_snd.contMDiff_tangentMap (le_refl _)).comp Y.contMDiff
    have spatialW : ContMDiff (𝓘(ℝ).prod I) I.tangent ∞
        (fun p : J × M => TotalSpace.mk' E p.2
          (mfderiv (𝓘(ℝ).prod I) I Prod.snd p (W p))) :=
      (contMDiff_snd.contMDiff_tangentMap (le_refl _)).comp W.contMDiff
    have total := ContMDiff.clm_bundle_apply₂
      (E₁ := fun x : M => TangentSpace I x) (E₂ := fun x : M => TangentSpace I x)
      (E₃ := fun _ : M => ℝ) (b := fun p : J × M => p.2)
      (ψ := fun p => (g p.1).inner p.2)
      (v := fun p => mfderiv (𝓘(ℝ).prod I) I Prod.snd p (Y p))
      (w := fun p => mfderiv (𝓘(ℝ).prod I) I Prod.snd p (W p)) joint spatialY spatialW
    have scalar : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) ∞
        (fun p : J × M => (g p.1).inner p.2
          (mfderiv (𝓘(ℝ).prod I) I Prod.snd p (Y p))
          (mfderiv (𝓘(ℝ).prod I) I Prod.snd p (W p))) := by
      intro p
      have atPoint := total p
      rw [contMDiffAt_totalSpace] at atPoint
      exact atPoint.2
    intro p
    rw [contMDiffAt_section]
    refine (scalar p).congr_of_eventuallyEq ?_
    filter_upwards with x
    simp only [spatialSliceForm, ContinuousLinearMap.comp_apply, ContinuousLinearMap.precomp_apply]
    rfl
  have clock : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (fun z : J × M => (z.1 : ℝ)) :=
    (contMDiff_subtype_val (I := 𝓘(ℝ)) (U := J)).comp contMDiff_fst
  exact (contMDiff_const.smul_section
    (contMDiff_localPullInner (euclideanMetric (E := ℝ)) _ clock)).add_section spatial

set_option backward.isDefEq.respectTransparency false in
/-- The full chart metric preserves the original spatial metric at every
physical time. Its clock weight is a fixed positive number. -/
def characteristicTimeSliceMetric (J : TopologicalSpace.Opens ℝ) (q : ℝ) (hq : 0 < q)
    (g : ℝ → SmoothRiemannianMetric I M)
    (joint : ContMDiff (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : J × M => TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun x : M => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
        p.2 ((g p.1).inner p.2))) : SmoothRiemannianMetric (𝓘(ℝ).prod I) (J × M) := by
  have positive (p : J × M) (v : TangentSpace (𝓘(ℝ).prod I) p) (hv : v ≠ 0) :
      0 < timeSliceForm J q g p v v := by
    rw [timeSliceForm_apply]
    by_cases hs : v.2 = 0
    · have ht : v.1 ≠ 0 := fun h => hv (Prod.ext h hs)
      have zero : (g p.1).inner p.2 (0 : TangentSpace I p.2) 0 = 0 := by
        rw [((g p.1).inner p.2).map_zero, zero_apply]
      rw [hs, zero, add_zero]
      simpa only [pow_two, mul_assoc] using mul_pos hq (sq_pos_of_ne_zero ht)
    · exact add_pos_of_nonneg_of_pos
        (by simpa only [pow_two, mul_assoc] using mul_nonneg hq.le (sq_nonneg v.1))
        ((g p.1).pos p.2 v.2 hs)
  exact
    { inner := timeSliceForm J q g
      symm := fun p v w => by
        rw [timeSliceForm_apply, timeSliceForm_apply]
        exact congrArg₂ (· + ·) (by ring) ((g p.1).symm p.2 v.2 w.2)
      pos := positive
      isVonNBounded := fun p => posDef_isVonNBounded (E := ℝ × E)
        (timeSliceForm J q g p) (positive p)
      contMDiff := timeSliceForm_smooth J q g joint }

/-- Exact product coefficient formula, including the physical time component. -/
theorem characteristicTimeSliceMetric_inner (J : TopologicalSpace.Opens ℝ)
    (q : ℝ) (hq : 0 < q) (g : ℝ → SmoothRiemannianMetric I M)
    (joint : ContMDiff (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : J × M => TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun x : M => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
        p.2 ((g p.1).inner p.2))) (p : J × M)
    (v w : TangentSpace (𝓘(ℝ).prod I) p) :
    (characteristicTimeSliceMetric J q hq g joint).inner p v w =
      q * v.1 * w.1 + (g p.1).inner p.2 v.2 w.2 :=
  timeSliceForm_apply J q g p v w

end RicciFlow.VolumeDichotomy
