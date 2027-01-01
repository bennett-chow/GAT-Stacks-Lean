import Continuation.SpinCCompatibility.CoefficientCompatibility
import Smoothability.Topology.TangentSpinorDirac

/-! # Canonical donor formula for the actual original native Dirac operator

The coefficient is the donor's explicit spin lift of the original Levi-Civita
frame coefficient, with determinant coefficient zero. The theorem compares
actual operators in each original smooth frame chart, on differentiable sections.
-/

noncomputable section
open Bundle
open scoped Manifold ContDiff Matrix
open IndexTheory.Index

namespace Smoothability.SpinSpinCCompatibility

local notation "S" => Fin 4 → ℂ

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ F H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  (s : TangentSpinLift I M)

local instance NativeLocalCompatibility_local_1
    (x : M) : IsTopologicalAddGroup (s.spinorCore.Fiber x) :=
  inferInstanceAs (IsTopologicalAddGroup S)
local instance NativeLocalCompatibility_local_2
    (x : M) : ContinuousSMul ℝ (s.spinorCore.Fiber x) :=
  inferInstanceAs (ContinuousSMul ℝ S)
local instance NativeLocalCompatibility_local_3
    : FiberBundle S s.spinorCore.Fiber := s.spinorSmoothAtlas
local instance NativeLocalCompatibility_local_4
    : VectorBundle ℝ S s.spinorCore.Fiber := s.spinorSmoothAtlas_realVectorBundle
local instance NativeLocalCompatibility_local_5
    : VectorBundle ℂ S s.spinorCore.Fiber := s.spinorSmoothAtlas_vectorBundle
local instance NativeLocalCompatibility_local_6
    : ContMDiffVectorBundle ∞ S s.spinorCore.Fiber I :=
  s.spinorSmoothAtlas_contMDiffVectorBundle
local instance NativeLocalCompatibility_local_7
    (a : M) : MemTrivializationAtlas (s.spinorConnectionChart a) := by
  unfold TangentSpinLift.spinorConnectionChart
  infer_instance

/-- Coordinates in the actual section chart, retaining its complex linearity. -/
def originalCoordinates (a x : M) : s.spinorCore.Fiber x →L[ℂ] S :=
  (s.spinorConnectionChart a).continuousLinearMapAt ℂ x

theorem originalCoordinates_real (a x : M) (ψ : s.spinorCore.Fiber x) :
    originalCoordinates s a x ψ =
      (s.spinorConnectionChart a).continuousLinearMapAt ℝ x ψ := by
  change (s.spinorConnectionChart a).linearMapAt ℂ x ψ =
    (s.spinorConnectionChart a).linearMapAt ℝ x ψ
  simp only [Bundle.Trivialization.linearMapAt_apply]

/-- The six independent entries of the original Levi-Civita frame connection. -/
def originalRotationCoefficients (a x : M) (v : TangentSpace I x) : Fin 6 → ℝ :=
  fun p => s.smoothFrameLiftCover.frameConnectionMatrix a x v
    (TwoFormRepresentation4.pairFirst p) (TwoFormRepresentation4.pairSecond p)

/-- The canonical donor coefficient has no determinant connection term. -/
def canonicalSpinCMatrix (a x : M) (v : TangentSpace I x) : Spin4.SpinMatrix :=
  Spin4.spinCMatrix (originalRotationCoefficients s a x v, 0)

/-- The actual local coefficient is identified with the canonical donor coefficient. -/
theorem original_coefficient_eq (a x : M) (hx : x ∈ s.smoothFrameLiftCover.cover a)
    (v : TangentSpace I x) (ψ : S) :
    modelEquiv (s.smoothFrameLiftCover.spinConnectionLocal a x hx v ψ) =
      Spin4.matrixAction (canonicalSpinCMatrix s a x v) (modelEquiv ψ) :=
  model_connection_coefficient (s.smoothFrameLiftCover.frameConnectionSkew a x hx v) ψ

/-- The actual native Clifford map agrees in every original smooth section chart. -/
theorem original_clifford_coordinates (a x : M)
    (hx : x ∈ s.smoothFrameLiftCover.cover a) (v : TangentSpace I x)
    (ψ : s.spinorCore.Fiber x) :
    modelEquiv (originalCoordinates s a x (s.tangentCliffordFiber x v ψ)) =
      Spin4.fiberSymbol
        (WithLp.toLp 2 (fun i => s.metric.inner x (s.smoothFrameLiftCover.frameColumn a i x) v))
        (modelEquiv (originalCoordinates s a x ψ)) := by
  change modelEquiv (originalCoordinates s a x
    ((-Complex.I) • s.tangentSymbolFiber x v ψ)) = _
  rw [map_smul]
  have hs : originalCoordinates s a x (s.tangentSymbolFiber x v ψ) =
      PositiveCliffordQuaternionic.symbol
        (fun i => s.metric.inner x (s.smoothFrameLiftCover.frameColumn a i x) v) *ᵥ
          originalCoordinates s a x ψ := by
    simpa only [originalCoordinates_real] using s.spinorConnectionChart_symbol a x hx v ψ
  rw [hs]
  simpa only [Matrix.smul_mulVec] using (model_clifford
    (fun i => s.metric.inner x (s.smoothFrameLiftCover.frameColumn a i x) v)
    (originalCoordinates s a x ψ)).symm

/-- Differentiability is derived from the section's actual original smooth atlas. -/
theorem mdifferentiable_originalCoordinates (a x : M)
    (hx : x ∈ s.smoothFrameLiftCover.cover a) (ψ : ∀ y, s.spinorCore.Fiber y)
    (hψ : MDifferentiableAt I (I.prod 𝓘(ℝ, S))
      (fun y => TotalSpace.mk' S y (ψ y)) x) :
    MDifferentiableAt I 𝓘(ℝ, S) (fun y => originalCoordinates s a y (ψ y)) x := by
  let e := s.spinorConnectionChart a
  apply ((e.mdifferentiableAt_section_iff I ψ hx).mp hψ).congr_of_eventuallyEq
  filter_upwards [e.open_baseSet.mem_nhds hx] with y hy
  exact Bundle.Trivialization.continuousLinearMapAt_apply_of_mem (R := ℂ) e hy (ψ y)

/-- The actual connection has the donor's canonical `d + spinLift(ω)` expression. -/
theorem original_connection_coordinates (a x : M)
    (hx : x ∈ s.smoothFrameLiftCover.cover a) (ψ : ∀ y, s.spinorCore.Fiber y)
    (hψ : MDifferentiableAt I (I.prod 𝓘(ℝ, S))
      (fun y => TotalSpace.mk' S y (ψ y)) x) (v : TangentSpace I x) :
    modelEquiv (originalCoordinates s a x (s.spinConnection ψ x v)) =
      mvfderiv I (fun y => modelEquiv (originalCoordinates s a y (ψ y))) x v +
        Spin4.matrixAction (canonicalSpinCMatrix s a x v)
          (modelEquiv (originalCoordinates s a x (ψ x))) := by
  have hc := s.spinConnectionInChart_apply a x hx ψ hψ v
  rw [← s.spinConnection_eq_inChart a x hx ψ hψ] at hc
  have hcoords := congrArg ((s.spinorConnectionChart a).continuousLinearMapAt ℝ x) hc
  rw [Bundle.Trivialization.continuousLinearMapAt_symmL _ hx] at hcoords
  have hD := mdifferentiable_originalCoordinates s a x hx ψ hψ
  let U := modelEquiv.toContinuousLinearMap.restrictScalars ℝ
  have hchain : mvfderiv I (fun y => modelEquiv (originalCoordinates s a y (ψ y))) x v =
      modelEquiv (mvfderiv I (fun y => originalCoordinates s a y (ψ y)) x v) := by
    have h := TauCeti.mvfderiv_comp_apply_of_differentiableAt U.differentiableAt hD v
    rw [ContinuousLinearMap.fderiv] at h
    simpa only [U, Function.comp_def, ContinuousLinearMap.coe_restrictScalars',
      ContinuousLinearEquiv.coe_coe] using h
  rw [hchain]
  have hcoords' : originalCoordinates s a x (s.spinConnection ψ x v) =
      mvfderiv I (fun y => originalCoordinates s a y (ψ y)) x v +
        s.smoothFrameLiftCover.spinConnectionLocal a x hx v
          (originalCoordinates s a x (ψ x)) := by
    simpa only [originalCoordinates_real] using hcoords
  rw [hcoords', map_add, original_coefficient_eq s a x hx v]

/-- In every actual smooth frame the original full native Dirac operator has
exactly the donor's canonical Clifford contraction and zero determinant connection. -/
theorem original_dirac_canonical_formula (a x : M)
    (hx : x ∈ s.smoothFrameLiftCover.cover a) (ψ : ∀ y, s.spinorCore.Fiber y)
    (hψ : MDifferentiableAt I (I.prod 𝓘(ℝ, S))
      (fun y => TotalSpace.mk' S y (ψ y)) x) :
    modelEquiv (originalCoordinates s a x (s.spinorDirac ψ x)) =
      ∑ i : Fin 4, Spin4.matrixAction (Spin4.clifford i)
        (mvfderiv I (fun y => modelEquiv (originalCoordinates s a y (ψ y))) x
            (s.smoothFrameLiftCover.frameColumn a i x) +
          Spin4.matrixAction
            (canonicalSpinCMatrix s a x (s.smoothFrameLiftCover.frameColumn a i x))
            (modelEquiv (originalCoordinates s a x (ψ x)))) := by
  rw [s.spinorDirac_inChart a x hx ψ, map_sum, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [original_clifford_coordinates s a x hx]
  have hv : (fun j => s.metric.inner x (s.smoothFrameLiftCover.frameColumn a j x)
      (s.smoothFrameLiftCover.frameColumn a i x)) = Pi.single i 1 := by
    funext j
    exact s.smoothFrameLiftCover.frameColumn_inner a x hx j i
  rw [hv, original_connection_coordinates s a x hx ψ hψ]
  have he : WithLp.toLp 2 (Pi.single i (1 : ℝ)) = EuclideanSpace.single i 1 := by
    ext j
    simp [Pi.single_apply, eq_comm]
  rw [he, Spin4.fiberSymbol_eq, ← Spin4.representation_symbol, Spin4.representation_basis]
  rfl

end Smoothability.SpinSpinCCompatibility
