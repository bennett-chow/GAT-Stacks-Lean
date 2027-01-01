/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeForwardSharpEvolution
import RicciFlow.Geometry.Flow.RicciFlow.NativeCanonicalWeightedL2

/-! # Identify the ambient earlier datum of forward sharp evolution -/
noncomputable section
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Analysis.Sobolev DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open scoped Manifold ContDiff Topology InnerProductSpace NNReal
namespace DifferentialGeometry.PDE.RicciFlow
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [T2Space M] [SigmaCompactSpace M] {D : RealTimeInterval}


/-- On nested carriers the observation identity specifies the exact zero extension
of the earlier datum. The metric h allows an equal but differently written clock. -/
def nativeForwardSharpInitialContract (q g : SmoothRiemannianMetric I M) : Prop :=
  ∀ {V U : TopologicalSpace.Opens M}, V ≤ U →
    ∀ [SigmaCompactSpace V] [SigmaCompactSpace U] {CV CU : ℝ}
      (hbV : MetricUniformEquivalentOn (univ : Set V) (q.restrictOpen V) (g.restrictOpen V) CV)
      (hbU : MetricUniformEquivalentOn (univ : Set U) (q.restrictOpen U) (g.restrictOpen U) CU),
    let R := (exists_unique_native_vector_open_L2_restriction q V).choose
    let J := (exists_unique_native_vector_open_extension q U).choose
    let EV := (exists_unique_native_vector_open_extension g V).choose
    let EU := (exists_unique_native_vector_open_extension g U).choose
    let L := vectorL2MetricEquiv (q.restrictOpen V) (g.restrictOpen V) hbV
    let G := vectorL2MetricEquiv (q.restrictOpen U) (g.restrictOpen U) hbU
    ∀ (h : SmoothRiemannianMetric I M), h = g → ∀
      (hb : MetricUniformEquivalentOn (univ : Set U) (q.restrictOpen U) (h.restrictOpen U) CU),
      let B := vectorL2MetricEquiv (q.restrictOpen U) (h.restrictOpen U) hb
      ∀ (y : TensorL2 1 0 (g.restrictOpen V)) (f : TensorL2 1 0 (q.restrictOpen U)),
        (∀ w, ⟪B w, B f⟫_ℝ = ⟪L (R (J w)), y⟫_ℝ) ↔ EU (G f) = EV y

open private vector_nested_extension from
  RicciFlow.Geometry.Flow.RicciFlow.NativeLocalVectorRowLimit
open private restrict_extended_metric from
  RicciFlow.Geometry.Flow.RicciFlow.NativeCanonicalWeightedL2

private lemma lift_nested (g : SmoothRiemannianMetric I M) {V U : TopologicalSpace.Opens M}
    (hv : V ≤ U) [SigmaCompactSpace U] [SigmaCompactSpace V]
    (y : TensorL2 1 0 (g.restrictOpen V)) :
    ∃ z, (exists_unique_native_vector_open_extension g U).choose z =
      (exists_unique_native_vector_open_extension g V).choose y := by
  let W := nestedOpen (U := U) (V := V)
  let : SigmaCompactSpace W := isSigmaCompact_iff_sigmaCompactSpace.mp
    (Geometry.isSigmaCompact_of_isOpen I W.isOpen)
  let J := (exists_unique_native_nested_vector_transport g hv).choose
  let L := (exists_unique_native_vector_open_extension (g.restrictOpen U) W).choose
  refine ⟨L (J.symm y), ?_⟩
  have h := (vector_nested_extension g hv (J.symm y)).symm
  exact h.trans (congrArg _ (J.apply_symm_apply y))

private lemma test_range {X Y Z : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]
    (G : X ≃L[ℝ] Y) (J : Y →ₗᵢ[ℝ] Z) (y : Z) (hy : ∃ z, J z = y) (f : X) :
    (∀ w, ⟪G w, G f⟫_ℝ = ⟪J (G w), y⟫_ℝ) ↔ J (G f) = y := by
  obtain ⟨z, rfl⟩ := hy
  constructor
  · intro h
    apply congrArg J
    apply ext_inner_left ℝ
    intro v
    simpa only [G.apply_symm_apply, J.inner_map_map] using h (G.symm v)
  · intro h w
    rw [← h, J.inner_map_map]

/-- The earlier mass functional is exactly the raised datum, extended in the earlier metric. -/
theorem native_forward_sharp_initial (q g : SmoothRiemannianMetric I M) :
    nativeForwardSharpInitialContract q g := by
  intro V U hv iV iU CV CU hbV hbU R J EV EU L G h he hb B y f
  subst h
  have hp (w) : ⟪L (R (J w)), y⟫_ℝ = ⟪EU (G w), EV y⟫_ℝ := by
    let Rg := (exists_unique_native_vector_open_L2_restriction g V).choose
    have h : Rg (EU (G w)) = L (R (J w)) := restrict_extended_metric q g hv hbU hbV w
    rw [← h]
    exact (exists_unique_native_vector_open_L2_restriction g V).choose_spec.1.2.2.1 _ _
  simp only [hp]
  exact test_range G EU (EV y) (lift_nested g hv y) f

end DifferentialGeometry.PDE.RicciFlow
end
