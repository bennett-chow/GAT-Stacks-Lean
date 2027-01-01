module

public import DGExt.Geometry.Flow.RicciFlow.Extension.Maximal.CurvatureMax
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Extension.Maximal.Scaling

/-!
# Type I and Type II first singularities and parabolic scaling laws

This file defines `HasTypeISingularity` and `HasTypeIISingularity` for a finite maximal time,
proves their complementarity, and establishes the scaling laws for `maximalTime`,
`maximalFlowMetric`, and `curvatureMax`, formalizing `paper/generic-type-i.tex`, Section 1,
lines 55–58, 101, and 236.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.RicciFlow

open _root_.Bundle Set
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection
open scoped _root_.Manifold ContDiff ENNReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [CompleteSpace E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [IsManifold I 1 M]
variable [SigmaCompactSpace M] [T2Space M]
variable [CompactSpace M] [BoundarylessManifold I M] [I.Boundaryless]

/-- `g0` has a Type I singularity: the maximal time is finite, and
`(T - t) * K_g(t)` is bounded for `0 ≤ t < T` (manuscript lines 51-58).  Here `T` is
`(maximalTime g0).toReal` and `K_g(t)` is `curvatureMax g0 t = max_M |Rm_{g(t)}|`. -/
def HasTypeISingularity (g0 : SmoothRiemannianMetric I M) : Prop :=
  maximalTime (I := I) (M := M) g0 < ⊤ ∧
    ∃ C : ℝ, ∀ t : ℝ, 0 ≤ t → t < (maximalTime (I := I) (M := M) g0).toReal →
      ((maximalTime (I := I) (M := M) g0).toReal - t) *
        curvatureMax (I := I) (M := M) g0 t ≤ C

/-- `g0` has a Type II singularity: the maximal time is finite, and
`(T - t) * K_g(t)` is unbounded for `0 ≤ t < T` (manuscript lines 51-58). -/
def HasTypeIISingularity (g0 : SmoothRiemannianMetric I M) : Prop :=
  maximalTime (I := I) (M := M) g0 < ⊤ ∧
    ∀ C : ℝ, ∃ t : ℝ, 0 ≤ t ∧ t < (maximalTime (I := I) (M := M) g0).toReal ∧
      C < ((maximalTime (I := I) (M := M) g0).toReal - t) *
        curvatureMax (I := I) (M := M) g0 t

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [CompactSpace M] [I.Boundaryless] in
/-- A finite singularity is Type I exactly when it is not Type II.  This is the precise content
of "exactly one holds" in the manuscript's dichotomy. -/
theorem hasTypeI_iff_not_hasTypeII (g0 : SmoothRiemannianMetric I M)
    (hfin : maximalTime (I := I) (M := M) g0 < ⊤) :
    HasTypeISingularity (I := I) (M := M) g0 ↔
      ¬ HasTypeIISingularity (I := I) (M := M) g0 := by
  unfold HasTypeISingularity HasTypeIISingularity
  simp only [hfin, true_and]
  constructor
  · rintro ⟨C, hC⟩ hII
    obtain ⟨t, ht0, htT, hlt⟩ := hII (C + 1)
    have hle := hC t ht0 htT
    linarith
  · intro hnot
    by_contra hbdd
    apply hnot
    push Not at hbdd
    exact hbdd

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [CompactSpace M] [I.Boundaryless] in
/-- A finite singularity is Type II exactly when it is not Type I. -/
theorem hasTypeII_iff_not_hasTypeI (g0 : SmoothRiemannianMetric I M)
    (hfin : maximalTime (I := I) (M := M) g0 < ⊤) :
    HasTypeIISingularity (I := I) (M := M) g0 ↔
      ¬ HasTypeISingularity (I := I) (M := M) g0 := by
  rw [hasTypeI_iff_not_hasTypeII (I := I) (M := M) g0 hfin]
  constructor
  · intro h
    exact not_not_intro h
  · intro h
    exact not_not.mp h

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [CompactSpace M] [I.Boundaryless] in
/-- For a finite maximal time exactly one of the two singularity types holds. -/
theorem exactly_one_singularity_type (g0 : SmoothRiemannianMetric I M)
    (hfin : maximalTime (I := I) (M := M) g0 < ⊤) :
    (HasTypeISingularity (I := I) (M := M) g0 ∧
        ¬ HasTypeIISingularity (I := I) (M := M) g0) ∨
      (HasTypeIISingularity (I := I) (M := M) g0 ∧
        ¬ HasTypeISingularity (I := I) (M := M) g0) := by
  by_cases hI : HasTypeISingularity (I := I) (M := M) g0
  · exact Or.inl ⟨hI, (hasTypeI_iff_not_hasTypeII (I := I) (M := M) g0 hfin).mp hI⟩
  · exact Or.inr ⟨(hasTypeII_iff_not_hasTypeI (I := I) (M := M) g0 hfin).mpr hI, hI⟩

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [CompleteSpace E] [IsManifold I 1 M]
  [SigmaCompactSpace M] [T2Space M] [CompactSpace M] [BoundarylessManifold I M] [I.Boundaryless] in
/-- The scale factor `c⁻¹` changes the nested scaling back to the original metric. -/
theorem scaleMetric_inv_scaleMetric {g : SmoothRiemannianMetric I M} {c : ℝ} (hc : 0 < c) :
    scaleMetric (I := I) c⁻¹ (inv_pos.mpr hc) (scaleMetric (I := I) c hc g) = g := by
  apply SmoothRiemannianMetric.ext_inner
  intro x v w
  simp only [scaleMetric_inner]
  rw [← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul]

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [CompactSpace M] in
/-- The maximal existence time scales linearly under a constant rescaling of the initial metric:
`T(c g0) = c T(g0)` (manuscript line 236 and line 101, where parabolic rescalings are used).
The statement is in `ℝ≥0∞`; for finite `T` it reads `T(c g0) = c * T(g0)` in `ℝ`. -/
theorem maximalTime_scaleMetric (g0 : SmoothRiemannianMetric I M) (c : ℝ) (hc : 0 < c) :
    maximalTime (I := I) (M := M) (scaleMetric (I := I) c hc g0) =
      ENNReal.ofReal c * maximalTime (I := I) (M := M) g0 := by
  apply le_antisymm
  · rw [maximalTime, sSup_le_iff]
    rintro y ⟨U, hU, rfl⟩
    rcases hU with ⟨F⟩
    let F' : FlowTo (I := I) (M := M) g0 (c⁻¹ * U) :=
      scaleMetric_inv_scaleMetric (I := I) (M := M) (g := g0) hc ▸ F.scale c⁻¹ (inv_pos.mpr hc)
    have hU' : c⁻¹ * U ∈ maximalTimeEnds (I := I) (M := M) g0 := ⟨F'⟩
    have hle : ENNReal.ofReal (c⁻¹ * U) ≤ maximalTime (I := I) (M := M) g0 :=
      le_sSup (Set.mem_image_of_mem ENNReal.ofReal hU')
    have hof : ENNReal.ofReal U =
        ENNReal.ofReal c * ENNReal.ofReal (c⁻¹ * U) := by
      rw [← ENNReal.ofReal_mul hc.le]
      congr 1
      field_simp
    rw [hof]
    exact mul_le_mul_of_nonneg_left hle (by positivity)
  · rw [maximalTime, ENNReal.mul_sSup]
    refine iSup_le fun y => iSup_le fun hy => ?_
    rcases hy with ⟨T, hT, rfl⟩
    rcases hT with ⟨F⟩
    have hT' : c * T ∈ maximalTimeEnds (I := I) (M := M) (scaleMetric (I := I) c hc g0) :=
      ⟨F.scale c hc⟩
    have hle : ENNReal.ofReal (c * T) ≤
        maximalTime (I := I) (M := M) (scaleMetric (I := I) c hc g0) :=
      le_sSup (Set.mem_image_of_mem ENNReal.ofReal hT')
    rw [← ENNReal.ofReal_mul hc.le]
    exact hle

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [CompactSpace M] in
/-- The real-valued form of the maximal-time scaling: if `T` is the finite maximal time of
`g0`, then the maximal time of `c g0` is `c * T`.  (The `ℝ≥0∞` identity above also covers
`T = ⊤`.) -/
theorem maximalTime_scaleMetric_toReal (g0 : SmoothRiemannianMetric I M) (c : ℝ) (hc : 0 < c) :
    (maximalTime (I := I) (M := M) (scaleMetric (I := I) c hc g0)).toReal =
      c * (maximalTime (I := I) (M := M) g0).toReal := by
  rw [maximalTime_scaleMetric (I := I) (M := M) g0 c hc, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal hc.le]

omit [SigmaCompactSpace M] in
/-- Under a constant rescaling `g0 ↦ c g0`, the maximal-flow metric at the rescaled time
`c t` is `c` times the original maximal-flow metric at `t` (the metric form of the parabolic
rescaling `Q g(t + s/Q)` at manuscript line 101 and the normalization at line 236). -/
theorem maximalFlowMetric_scaleMetric (g0 : SmoothRiemannianMetric I M) (c : ℝ) (hc : 0 < c)
    {t : ℝ} (ht0 : 0 ≤ t) (htM : ENNReal.ofReal t < maximalTime (I := I) (M := M) g0) :
    maximalFlowMetric (I := I) (M := M) (scaleMetric (I := I) c hc g0) (c * t) =
      scaleMetric (I := I) c hc (maximalFlowMetric (I := I) (M := M) g0 t) := by
  let F : FlowTo (I := I) (M := M) g0 (flowEndAfter (I := I) (M := M) g0 htM) :=
    flowAfter (I := I) (M := M) g0 htM
  have htT : t < flowEndAfter (I := I) (M := M) g0 htM :=
    flowEndAfter_gt (I := I) (M := M) g0 htM
  have hct0 : 0 ≤ c * t := mul_nonneg hc.le ht0
  have hct : c * t < c * flowEndAfter (I := I) (M := M) g0 htM :=
    mul_lt_mul_of_pos_left htT hc
  rw [maximalFlowMetric_eq_flow (I := I) (M := M) (scaleMetric (I := I) c hc g0)
      (F.scale c hc) hct0 hct,
    maximalFlowMetric_eq_flow (I := I) (M := M) g0 F ht0 htT]
  simp only [FlowTo.scale_metric, SolutionOn.family_metric]
  congr 1
  field_simp

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [CompactSpace M]
  [BoundarylessManifold I M] [I.Boundaryless] in
/-- The full tensor norm of the Riemann tensor (manuscript line 418) rescales as
`|Rm|_{c g} = c⁻¹ |Rm|_g` (equivalently `|Rm|_{c g}² = c⁻² |Rm|_g²`). -/
theorem sqrt_normSq0S_metricRm04_scaleMetric (g : SmoothRiemannianMetric I M)
    (c : ℝ) (hc : 0 < c) (x : M) :
    Real.sqrt
        (Tensor0SBundle.normSq0S (I := I) (scaleMetric (I := I) c hc g) x 4
          (metricRm04 (I := I) (M := M) (scaleMetric (I := I) c hc g) x)) =
      c⁻¹ * Real.sqrt
        (Tensor0SBundle.normSq0S (I := I) g x 4
          (metricRm04 (I := I) (M := M) g x)) := by
  rw [metricRm_scale (I := I) c hc g x]
  rw [Tensor0SBundle.normSq0S_scale (I := I) c hc g 4
    (c • metricRm04 (I := I) (M := M) g x)]
  rw [Tensor0SBundle.normSq0S_smul (I := I) g c
    (metricRm04 (I := I) (M := M) g x)]
  have hcoef : (c⁻¹) ^ 4 * (c ^ 2 *
      Tensor0SBundle.normSq0S (I := I) g x 4
        (metricRm04 (I := I) (M := M) g x)) =
      (c⁻¹) ^ 2 * Tensor0SBundle.normSq0S (I := I) g x 4
        (metricRm04 (I := I) (M := M) g x) := by
    field_simp
  rw [hcoef, Real.sqrt_mul (sq_nonneg c⁻¹), Real.sqrt_sq_eq_abs,
    abs_of_pos (inv_pos.mpr hc)]

omit [SigmaCompactSpace M] in
/-- The pointwise curvature norm at the rescaled time rescales as
`|Rm_{c g}(c t)| = c⁻¹ |Rm_g(t)|`. -/
theorem curvatureNormAt_scaleMetric (g0 : SmoothRiemannianMetric I M) (c : ℝ) (hc : 0 < c)
    {t : ℝ} (ht0 : 0 ≤ t) (htM : ENNReal.ofReal t < maximalTime (I := I) (M := M) g0)
    (x : M) :
    curvatureNormAt (I := I) (M := M) (scaleMetric (I := I) c hc g0) (c * t) x =
      c⁻¹ * curvatureNormAt (I := I) (M := M) g0 t x := by
  unfold curvatureNormAt
  rw [maximalFlowMetric_scaleMetric (I := I) (M := M) g0 c hc ht0 htM]
  exact sqrt_normSq0S_metricRm04_scaleMetric (I := I) (M := M)
    (maximalFlowMetric (I := I) (M := M) g0 t) c hc x

omit [SigmaCompactSpace M] in
/-- The maximum of the curvature norm rescales as
`K_{c g}(c t) = c⁻¹ K_g(t)`, the curvature form of the scaling at manuscript line 101. -/
theorem curvatureMax_scaleMetric [Nonempty M] (g0 : SmoothRiemannianMetric I M)
    (c : ℝ) (hc : 0 < c) {t : ℝ} (ht0 : 0 ≤ t)
    (htM : ENNReal.ofReal t < maximalTime (I := I) (M := M) g0) :
    curvatureMax (I := I) (M := M) (scaleMetric (I := I) c hc g0) (c * t) =
      c⁻¹ * curvatureMax (I := I) (M := M) g0 t := by
  apply le_antisymm
  · obtain ⟨x, hx, _hle⟩ :=
      curvatureMax_attained (I := I) (M := M) (scaleMetric (I := I) c hc g0) (c * t)
    rw [hx, curvatureNormAt_scaleMetric (I := I) (M := M) g0 c hc ht0 htM x]
    exact mul_le_mul_of_nonneg_left
      (curvatureNormAt_le_curvatureMax (I := I) (M := M) g0 t x) (inv_nonneg.mpr hc.le)
  · obtain ⟨x, hx, _hle⟩ := curvatureMax_attained (I := I) (M := M) g0 t
    rw [hx, ← curvatureNormAt_scaleMetric (I := I) (M := M) g0 c hc ht0 htM x]
    exact curvatureNormAt_le_curvatureMax (I := I) (M := M)
      (scaleMetric (I := I) c hc g0) (c * t) x

end DifferentialGeometry.RicciFlow
