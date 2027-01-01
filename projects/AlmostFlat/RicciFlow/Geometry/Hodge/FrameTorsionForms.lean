/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Hodge.FrameProjectionCoefficients
import RicciFlow.Geometry.Hodge.FrameSmoothProjectedSolution
import RicciFlow.Geometry.Hodge.FrameOneForm
/-!
# Actual torsion forms and cancellation of their mean trace

The exterior derivatives of the metric coframe give smooth output components
of the negative frame bracket, hence of any connection torsion for which the
frame is parallel. Their trace is actual geometric divergence. Compactness and
the divergence theorem force the trace of their actual finite-mode mean to
vanish. Consequently the torsion fluctuation alone produces the divergence
trace and the codifferential of the coframe. No unimodularity assumption,
connection smoothness assumption, or torsion derivative bound is needed.
-/
noncomputable section
open Bundle MeasureTheory
open scoped Manifold ContDiff BigOperators
namespace DifferentialGeometry.Geometry.Hodge.Frame
open DifferentialForm Integral.Measure Integral.DivergenceTheorem
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [I.Boundaryless] {ι : Type*} [Fintype ι] [DecidableEq ι]
variable (g : SmoothRiemannianMetric I M)
  (X : ι → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
  (hframe : IsLocalFrameOn I E ∞ (fun i x => X i x) Set.univ)
  (horth : ∀ x i j, g.inner x (X i x) (X j x) = if i = j then 1 else 0)

/-- The actual smooth output components of frame torsion, given by d of the metric coframe. -/
def frameTorsionForm (a : ι) : DifferentialForm I M 2 :=
  exteriorDerivative (coefficientRepresenter g X 1 (fun _ => a))

omit [T2Space M] [I.Boundaryless] [Fintype ι] in
include horth in
private theorem coframe_coefficient (a j : ι) :
    oneFormCoefficient g X (coefficientRepresenter g X 1 (fun _ => a)) j =
      ContMDiffMap.const (if a = j then (1 : ℝ) else 0) := by
  ext x
  simp only [oneFormCoefficient_apply, coefficientRepresenter_apply, horth, Matrix.det_fin_one]
  rfl

omit [T2Space M] [I.Boundaryless] [Fintype ι] [DecidableEq ι] [FiniteDimensional ℝ E] in
private theorem derivative_const (Z : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (c : ℝ) (x : M) : directionalDerivative Z (ContMDiffMap.const c) x = 0 := by
  change mfderiv I 𝓘(ℝ) (fun _ : M => c) x (Z x) = 0
  rw [mfderiv_const]
  rfl

omit [Fintype ι] in
include horth in
/-- The smooth component is the negative bracket coefficient of the actual frame. -/
theorem frameTorsionForm_apply (a i j : ι) (x : M) :
    formCoefficient X (frameTorsionForm g X a) ![i, j] x =
      -g.inner x (VectorField.mlieBracket I (X i) (X j) x) (X a x) := by
  change exteriorDerivative (coefficientRepresenter g X 1 (fun _ => a)) x
    (fun z => X (![i, j] z) x) = _
  have hv : (fun z => X (![i, j] z) x) = ![X i x, X j x] := by
    ext z; fin_cases z <;> rfl
  rw [hv, exteriorDerivative_one_apply_frame g X]
  simp only [coframe_coefficient g X horth, derivative_const, sub_self, zero_sub,
    toCotangent_apply, coefficientRepresenter_apply, Matrix.det_fin_one]
  rw [g.symm]
  rfl

omit [Fintype ι] in
include horth in
/-- The smooth component is precisely the actual torsion in a parallel frame. -/
theorem frameTorsionForm_apply_parallel
    (D : CovariantDerivative I E (TangentSpace I : M → Type _))
    (hD : ∀ i x, D (X i) x = 0) (a i j : ι) (x : M) :
    formCoefficient X (frameTorsionForm g X a) ![i, j] x =
      g.inner x (D.torsion x (X i x) (X j x)) (X a x) := by
  rw [frameTorsionForm_apply g X horth,
    bracket_eq_neg_torsion_of_parallel D X hD, map_neg, _root_.neg_apply, neg_neg]

include hframe horth in
/-- The actual torsion trace is the geometric divergence of the frame. -/
theorem sum_frameTorsionForm_eq_divergence (i : ι) (x : M) :
    ∑ j, formCoefficient X (frameTorsionForm g X j) ![i, j] x = divergence g (X i) x := by
  simp only [frameTorsionForm_apply g X horth,
    divergence_eq_neg_sum_bracket g X hframe horth, Finset.sum_neg_distrib]

omit [Fintype ι] in
include hframe horth in
/-- The ordinary codifferential of each metric coframe component is negative divergence. -/
theorem codifferential_coframe_eq_neg_divergence [Finite ι] (a : ι) (x : M) :
    toFunction (codifferential g (coefficientRepresenter g X 1 (fun _ => a))) x =
      -divergence g (X a) x := by
  let : Fintype ι := Fintype.ofFinite ι
  rw [codifferential_one_apply_frame g X hframe horth]
  simp only [coframe_coefficient g X horth]
  simp only [derivative_const, Finset.sum_const_zero, neg_zero, zero_sub]
  change -(∑ j, (if a = j then (1 : ℝ) else 0) * divergence g (X j) x) = _
  simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

variable [CompactSpace M]

include hframe horth in
/-- The parallel mean of the actual torsion forms has zero trace. -/
theorem sum_frameMeanProjection_torsionForm_eq_zero (i : ι) (x : M) :
    ∑ j, formCoefficient X
      (frameMeanProjection g X hframe horth 2 (toFormL2 g 2 (frameTorsionForm g X j)))
      ![i, j] x = 0 := by
  have hs : (∑ j, formCoefficient X (frameTorsionForm g X j) ![i, j]) =
      divergence g (X i) := by
    ext y
    change (ContMDiffMap.evalRingHom y) (∑ j,
      formCoefficient X (frameTorsionForm g X j) ![i, j]) = _
    rw [map_sum]
    exact sum_frameTorsionForm_eq_divergence g X hframe horth i y
  have hz : integralSmooth g (divergence g (X i)) = 0 :=
    integral_divergence_eq_zero_of_hasCompactSupport g (X i)
      (HasCompactSupport.of_compactSpace _)
  simp only [formCoefficient_frameMeanProjection_smooth]
  rw [← Finset.mul_sum, ← map_sum, hs, hz, mul_zero]

include hframe horth in
/-- Geometric divergence is the trace of the actual torsion fluctuation alone. -/
theorem sum_frameMeanComplement_torsionForm_eq_divergence (i : ι) (x : M) :
    ∑ j, formCoefficient X (frameMeanComplement g X hframe horth 2
      (frameTorsionForm g X j)) ![i, j] x = divergence g (X i) x := by
  have hc (j : ι) :
      formCoefficient X (frameMeanComplement g X hframe horth 2
        (frameTorsionForm g X j)) ![i, j] x =
      formCoefficient X (frameTorsionForm g X j) ![i, j] x -
        formCoefficient X (frameMeanProjection g X hframe horth 2
          (toFormL2 g 2 (frameTorsionForm g X j))) ![i, j] x := by
    change (formCoefficientLinear X 2 ![i, j]
      (frameTorsionForm g X j - frameMeanProjection g X hframe horth 2
        (toFormL2 g 2 (frameTorsionForm g X j)))) x = _
    rw [map_sub]
    rfl
  simp only [hc, Finset.sum_sub_distrib,
    sum_frameMeanProjection_torsionForm_eq_zero g X hframe horth, sub_zero]
  exact sum_frameTorsionForm_eq_divergence g X hframe horth i x


end DifferentialGeometry.Geometry.Hodge.Frame
