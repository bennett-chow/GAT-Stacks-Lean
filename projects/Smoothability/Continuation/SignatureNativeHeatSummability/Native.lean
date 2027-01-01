import Continuation.SignatureNativeHeatSummability.Mass
import Continuation.SignatureSmoothTensorRepresentation.Modes
import Continuation.SignatureHodgeSpectrum.Heat
import Continuation.SignatureAlternatingL2.TwoFormNorm
import Continuation.SignatureResidualIntegral.MetricIntegral

/-! Summability of the native two-form heat weights from continuous scalar heat observations. -/
noncomputable section
open Bundle Set MeasureTheory Module.End DifferentialGeometry
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Integral.L2
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff BigOperators InnerProductSpace
namespace IndexTheory.Analysis
variable {ι : Type*} [Fintype ι]
local notation "Eucl[" t "]" => EuclideanSpace ℝ t
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ Eucl[ι] H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [T2Space M] [BoundarylessManifold I M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance (x : M) : NormedAddCommGroup (TangentSpace I x) :=
  tangentSpaceNormedAddCommGroup x
private local instance (x : M) : NormedSpace ℝ (TangentSpace I x) := tangentSpaceNormedSpace x

omit [BoundarylessManifold I M] in
private theorem summable_smooth_eigenfamily (g : SmoothRiemannianMetric I M)
    {κ : Type*} (b : κ → (tensorL2AlternatingProjection g 2).range) (hb : Orthonormal ℝ b)
    (w : κ → ℝ) (S : (tensorL2AlternatingProjection g 2).range →L[ℝ]
      (tensorL2AlternatingProjection g 2).range)
    (hs : ∀ i, S (b i) = w i • b i)
    (hrep : ∀ i, ∃ α : DifferentialForm I M 2, smoothFormToAlternatingL2 g 2 α = b i)
    (heval : ∀ B : Tensor0SField ∞ 2 (I := I) (M := M),
      ∃ T : (tensorL2AlternatingProjection g 2).range →L[ℝ] C(M, ℝ),
        ∀ (u : (tensorL2AlternatingProjection g 2).range) (α : DifferentialForm I M 2),
          smoothFormToAlternatingL2 g 2 α = S u →
          ∀ x : M, T u x = inner0S g x 2 (α x).toContinuousMultilinearMap (B x)) :
    Summable (fun i => w i ^ 2) := by
  classical
  choose α hα using hrep
  let β := fun i => w i • α i
  have hβ (i : κ) : smoothFormToAlternatingL2 g 2 (β i) = w i • b i :=
    ((smoothFormToAlternatingL2 g 2).map_smul (w i) (α i)).trans
      (congrArg (w i • ·) (hα i))
  apply summable_sq_weights_of_smooth_twoForm_observations g b hb w β hβ
  intro B
  exact (heval B).imp (fun _ hT i => hT (b i) (β i) ((hβ i).trans (hs i).symm))

/-- Bounded scalar evaluation of the actual half-time heat suffices for absolute summability
of the original heat weights, including every eigenvalue with its full multiplicity. -/
theorem summable_twoFormHeat_weights_of_scalar_evaluation (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M 4) (t : ℝ) (ht : 0 < t)
    (hEval : ∀ B : Tensor0SField ∞ 2 (I := I) (M := M),
      ∃ T : (tensorL2AlternatingProjection g 2).range →L[ℝ] C(M, ℝ),
        ∀ (u : (tensorL2AlternatingProjection g 2).range) (α : DifferentialForm I M 2),
          smoothFormToAlternatingL2 g 2 α = twoFormHeatSemigroup g o (t / 2) u →
          ∀ x : M, T u x = inner0S g x 2 (α x).toContinuousMultilinearMap (B x)) :
    Summable (fun i : Σ μ : Eigenvalues (twoFormCurvatureShiftedResolvent g).toLinearMap,
      Fin (Module.finrank ℝ (eigenspace (twoFormCurvatureShiftedResolvent g).toLinearMap μ)) =>
        Real.exp (-((i.1 : ℝ)⁻¹ - (‖alternatingL2TwoFormCurvaturePotential g‖ + 1)) * t)) := by
  classical
  let mode := Σ r : Eigenvalues (twoFormCurvatureShiftedResolvent g).toLinearMap,
    Fin (Module.finrank ℝ (eigenspace (twoFormCurvatureShiftedResolvent g).toLinearMap r))
  let b := twoFormCurvatureShiftedResolventEigenbasis g
  let rate := fun i : mode => (i.1 : ℝ)⁻¹ - (‖alternatingL2TwoFormCurvaturePotential g‖ + 1)
  let w := fun i : mode => Real.exp (-rate i * (t / 2))
  have hα (i : mode) : ∃ α : DifferentialForm I M 2, smoothFormToAlternatingL2 g 2 α = b i :=
    exists_smoothForm_of_hodgeMode g
      ⟨b i, twoFormCurvatureShiftedResolventEigenbasis_mem_hodgeLaplacianTwoFormL2_domain g i⟩
      (rate i) (hodgeLaplacianTwoFormL2_apply_eigenbasis g i)
  have hs := summable_smooth_eigenfamily g (fun i : mode => b i) b.orthonormal w
    (twoFormHeatSemigroup g o (t / 2))
    (fun i => twoFormHeatSemigroup_apply_basis g o (half_pos ht).le i) hα hEval
  refine hs.congr (fun i => ?_)
  change Real.exp (-rate i * (t / 2)) ^ 2 = Real.exp (-rate i * t)
  rw [pow_two, ← Real.exp_add]
  congr 1
  ring

end IndexTheory.Analysis
