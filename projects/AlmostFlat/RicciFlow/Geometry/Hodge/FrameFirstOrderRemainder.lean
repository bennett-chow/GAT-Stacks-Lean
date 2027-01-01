/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Hodge.FrameCoefficientDerivatives
import RicciFlow.Geometry.Hodge.FrameBilinearEnergy
import RicciFlow.Geometry.Hodge.ScalarMultiplyL2
/-!
# The actual first-order Gaffney remainder on the frame H1 completion

Actual distributional coefficient derivatives along frame fields and their
smooth Lie brackets, together with actual bounded scalar multiplication, define
the bracket/divergence remainder as a continuous map into scalar geometric L2.
Its smooth value is exactly the first-order coefficient in the bilinear Gaffney
identity. No derivative of the test or second derivative of the unknown is
introduced. These are fixed-geometry bounded maps, not collapse-uniform bounds.
-/

noncomputable section
open Bundle MeasureTheory
open scoped Manifold ContDiff BigOperators InnerProductSpace
namespace DifferentialGeometry.Geometry.Hodge.Frame
open DifferentialForm Integral.Measure Geometry.Connection.Realization
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [I.Boundaryless] {ι : Type*} [Fintype ι]
private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The actual first-order bracket/divergence remainder as a bounded H1-to-L2 map. -/
def firstOrderRemainderL2 (g : SmoothRiemannianMetric I M)
    (X : ι → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (k : ℕ) (v : Fin k → ι) (j : ι) : FrameH1 g X (k + 1) →L[ℝ] FormL2 g 0 :=
  let Q := (zeroFormL2LpEquiv g).symm.toLinearIsometry.toContinuousLinearMap
  ∑ i, (Q.comp (coefficientVectorDerivativeLp g X (mlieBracketSection I M (X i) (X j))
      (k + 1) (Fin.cons i v)) +
    (scalarMultiplyL2 g (zeroFormLinearEquiv.symm (divergence g (X i)))).comp
      (Q.comp (coefficientDerivativeLp g X (k + 1) j (Fin.cons i v))) -
    (scalarMultiplyL2 g (zeroFormLinearEquiv.symm (divergence g (X j)))).comp
      (Q.comp (coefficientDerivativeLp g X (k + 1) i (Fin.cons i v))))

/-- The completed remainder agrees with the actual smooth Gaffney coefficient. -/
theorem firstOrderRemainderL2_smooth [DecidableEq ι] (g : SmoothRiemannianMetric I M)
    (X : ι → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hframe : IsLocalFrameOn I E ∞ (fun i x => X i x) Set.univ)
    (horth : ∀ x i j, g.inner x (X i x) (X j x) = if i = j then 1 else 0)
    {k : ℕ} (α : DifferentialForm I M (k + 1)) (v : Fin k → ι) (j : ι) :
    firstOrderRemainderL2 g X k v j (toFrameH1 g X (k + 1) α) =
      toFormL2 g 0 (zeroFormLinearEquiv.symm
        (firstOrderRemainderCoefficient g X (fun i => formCoefficient X α (Fin.cons i v)) j)) := by
  have hQ (f : C^∞⟮I, M; ℝ⟯) :
      (zeroFormL2LpEquiv g).symm (zeroFormLpLinear g (zeroFormLinearEquiv.symm f)) =
        toFormL2 g 0 (zeroFormLinearEquiv.symm f) := by
    rw [← zeroFormL2ToLp_smooth]
    exact (zeroFormL2LpEquiv g).symm_apply_apply _
  have hmul (f h : C^∞⟮I, M; ℝ⟯) :
      scalarMultiply f (zeroFormLinearEquiv.symm h) = zeroFormLinearEquiv.symm (f*h) := by
    apply zeroFormLinearEquiv.injective
    ext x
    rfl
  simp only [firstOrderRemainderL2, _root_.sum_apply, _root_.add_apply, _root_.sub_apply,
    ContinuousLinearMap.comp_apply, coefficientVectorDerivativeLp_smooth g X hframe horth,
    coefficientDerivativeLp_smooth]
  change (∑ i, ((zeroFormL2LpEquiv g).symm
      (zeroFormLpLinear g (zeroFormLinearEquiv.symm
        (directionalDerivative (mlieBracketSection I M (X i) (X j))
          (formCoefficient X α (Fin.cons i v))))) +
    scalarMultiplyL2 g (zeroFormLinearEquiv.symm (divergence g (X i)))
      ((zeroFormL2LpEquiv g).symm (zeroFormLpLinear g (zeroFormLinearEquiv.symm
        (directionalDerivative (X j) (formCoefficient X α (Fin.cons i v)))))) -
    scalarMultiplyL2 g (zeroFormLinearEquiv.symm (divergence g (X j)))
      ((zeroFormL2LpEquiv g).symm (zeroFormLpLinear g (zeroFormLinearEquiv.symm
        (directionalDerivative (X i) (formCoefficient X α (Fin.cons i v)))))))) = _
  simp only [hQ, scalarMultiplyL2_smooth, hmul, firstOrderRemainderCoefficient,
    _root_.map_sum, map_add, map_sub]
end DifferentialGeometry.Geometry.Hodge.Frame
