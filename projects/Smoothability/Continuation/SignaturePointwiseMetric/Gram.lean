import Continuation.SignatureTensorFibers.TensorFibers
import Continuation.SpinCCompatibility.Donor.VolumeData
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.LinearAlgebra.Multilinear.Basis

/-! Original metric in the canonical model coordinates and its actual Gram matrix. -/
noncomputable section
open Manifold Set Filter Bundle DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Tensor.Coordinates
open scoped Manifold Topology ContDiff BigOperators Matrix
namespace DifferentialGeometry.TensorMetric
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Module.Finite ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

def modelInnerAt
    (g : SmoothRiemannianMetric I M) (x : M) :
    E →L[ℝ] E →L[ℝ] ℝ :=
  let e := tangentSpaceModelContinuousLinearEquiv (I := I) x
  e.arrowCongr (e.arrowCongr (ContinuousLinearEquiv.refl ℝ ℝ)) (g.inner x)

omit [Module.Finite ℝ E] in
@[simp] lemma modelInnerAt_apply
    (g : SmoothRiemannianMetric I M) (x : M) (v w : E) :
    modelInnerAt (I := I) (M := M) g x v w =
      g.inner x
        ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm v)
        ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm w) := rfl

omit [Module.Finite ℝ E] in
lemma modelInnerAt_symm
    (g : SmoothRiemannianMetric I M) (x : M) (v w : E) :
    modelInnerAt (I := I) (M := M) g x v w =
      modelInnerAt (I := I) (M := M) g x w v :=
  g.symm x _ _

omit [Module.Finite ℝ E] in
lemma modelInnerAt_pos_of_ne_zero
    (g : SmoothRiemannianMetric I M) (x : M)
    {v : E} (hv : v ≠ 0) :
    0 < modelInnerAt (I := I) (M := M) g x v v :=
  g.pos x _ ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm.injective.ne hv)

omit [Module.Finite ℝ E] in
lemma modelInnerAt_nonneg
    (g : SmoothRiemannianMetric I M) (x : M) (v : E) :
    0 ≤ modelInnerAt (I := I) (M := M) g x v v := by
  rcases eq_or_ne v 0 with rfl | hv
  · simp [modelInnerAt, map_zero]
  · exact le_of_lt (modelInnerAt_pos_of_ne_zero (I := I) (M := M) g x hv)

omit [Module.Finite ℝ E] in
lemma modelInnerAt_eq_zero_iff
    (g : SmoothRiemannianMetric I M) (x : M) (v : E) :
    modelInnerAt (I := I) (M := M) g x v v = 0 ↔ v = 0 := by
  refine ⟨fun h => ?_, fun h => by simp [modelInnerAt, h]⟩
  by_contra hv
  have hpos := modelInnerAt_pos_of_ne_zero (I := I) (M := M) g x hv
  exact absurd h (ne_of_gt hpos)

def gramMatrixAt (g : SmoothRiemannianMetric I M) (x : M) :
    Matrix (Fin (Module.finrank ℝ E)) (Fin (Module.finrank ℝ E)) ℝ :=
  Matrix.of fun i j =>
    modelInnerAt (I := I) (M := M) g x (chartModelBasis E i) (chartModelBasis E j)

@[simp] lemma gramMatrixAt_apply (g : SmoothRiemannianMetric I M) (x : M)
    (i j : Fin (Module.finrank ℝ E)) :
    gramMatrixAt (I := I) (M := M) g x i j =
      modelInnerAt (I := I) (M := M) g x (chartModelBasis E i) (chartModelBasis E j) := rfl

lemma gramMatrixAt_isHermitian
    (g : SmoothRiemannianMetric I M) (x : M) :
    (gramMatrixAt (I := I) (M := M) g x).IsHermitian := by
  refine Matrix.IsHermitian.ext ?_
  intro i j
  show star (gramMatrixAt (I := I) (M := M) g x j i) =
    gramMatrixAt (I := I) (M := M) g x i j
  rw [gramMatrixAt_apply, gramMatrixAt_apply, star_trivial]
  exact g.symm x _ _

lemma gramMatrixAt_inv_isHermitian
    (g : SmoothRiemannianMetric I M) (x : M) :
    ((gramMatrixAt (I := I) (M := M) g x)⁻¹).IsHermitian :=
  (gramMatrixAt_isHermitian (I := I) (M := M) g x).inv

lemma gramMatrixAt_posDef
    (g : SmoothRiemannianMetric I M) (x : M) :
    (gramMatrixAt (I := I) (M := M) g x).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (gramMatrixAt_isHermitian (I := I) (M := M) g x) ?_
  intro v hv
  let w : E := ∑ i : Fin (Module.finrank ℝ E),
    v i • (chartModelBasis E) i
  have hw_ne : w ≠ 0 := by
    intro h
    have hlin : LinearIndependent ℝ ((chartModelBasis E) : Fin _ → E) :=
      (chartModelBasis E).linearIndependent
    rw [Fintype.linearIndependent_iff] at hlin
    exact hv (funext (hlin v h))
  have hquad : star v ⬝ᵥ (gramMatrixAt (I := I) (M := M) g x) *ᵥ v =
      modelInnerAt (I := I) (M := M) g x w w := by
    have hbilin :
        modelInnerAt (I := I) (M := M) g x w w =
          ∑ j : Fin (Module.finrank ℝ E),
            v j * ∑ i : Fin (Module.finrank ℝ E),
              v i * modelInnerAt (I := I) (M := M) g x (chartModelBasis E i)
                (chartModelBasis E j) := by
      change modelInnerAt (I := I) (M := M) g x (∑ i, v i • (chartModelBasis E) i)
          (∑ j, v j • (chartModelBasis E) j) = _
      rw [map_sum]
      refine Finset.sum_congr rfl ?_
      intro j _
      have hsm1 :
          (modelInnerAt (I := I) (M := M) g x (∑ i, v i • (chartModelBasis E) i))
              (v j • (chartModelBasis E) j)
            = v j * (modelInnerAt (I := I) (M := M) g x (∑ i, v i • (chartModelBasis E) i))
              (chartModelBasis E j) := by
        have hh : (modelInnerAt (I := I) (M := M) g x (∑ i, v i • (chartModelBasis E) i))
              (v j • (chartModelBasis E) j)
            = v j • (modelInnerAt (I := I) (M := M) g x (∑ i, v i • (chartModelBasis E) i))
              (chartModelBasis E j) :=
          ContinuousLinearMap.map_smul
            (modelInnerAt (I := I) (M := M) g x (∑ i, v i • (chartModelBasis E) i))
            (v j) (chartModelBasis E j)
        rw [hh, smul_eq_mul]
      rw [hsm1]
      congr 1
      rw [map_sum, sum_apply]
      refine Finset.sum_congr rfl ?_
      intro i _
      have hsm2 :
          (modelInnerAt (I := I) (M := M) g x (v i • (chartModelBasis E) i))
              (chartModelBasis E j) =
            v i * (modelInnerAt (I := I) (M := M) g x (chartModelBasis E i))
              (chartModelBasis E j) := by
        have hh : modelInnerAt (I := I) (M := M) g x (v i • (chartModelBasis E) i) =
            v i • modelInnerAt (I := I) (M := M) g x (chartModelBasis E i) :=
          ContinuousLinearMap.map_smul (modelInnerAt (I := I) (M := M) g x)
            (v i) (chartModelBasis E i)
        rw [hh, smul_apply, smul_eq_mul]
      exact hsm2
    rw [hbilin]
    have hLHS :
        ∑ i : Fin (Module.finrank ℝ E),
            star (v i) * (gramMatrixAt (I := I) (M := M) g x *ᵥ v) i =
          ∑ i : Fin (Module.finrank ℝ E),
            ∑ j : Fin (Module.finrank ℝ E),
              v i * v j * modelInnerAt (I := I) (M := M) g x (chartModelBasis E i)
                (chartModelBasis E j) := by
      refine Finset.sum_congr rfl ?_
      intro i _
      rw [star_trivial]
      change v i * (∑ j : Fin (Module.finrank ℝ E),
          gramMatrixAt (I := I) (M := M) g x i j * v j) = _
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl ?_
      intro j _
      rw [gramMatrixAt_apply]
      ring
    change ∑ i : Fin (Module.finrank ℝ E),
        star (v i) * (gramMatrixAt (I := I) (M := M) g x *ᵥ v) i = _
    rw [hLHS]
    have hRHS :
        ∑ j : Fin (Module.finrank ℝ E),
            v j * ∑ i : Fin (Module.finrank ℝ E),
              v i * modelInnerAt (I := I) (M := M) g x (chartModelBasis E i)
                (chartModelBasis E j) =
          ∑ i : Fin (Module.finrank ℝ E),
            ∑ j : Fin (Module.finrank ℝ E),
              v i * v j * modelInnerAt (I := I) (M := M) g x (chartModelBasis E i)
                (chartModelBasis E j) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl ?_
      intro i _
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl ?_
      intro j _
      ring
    rw [hRHS]
  rw [hquad]
  exact g.pos x w hw_ne

lemma gramMatrixAt_inv_posSemidef
    (g : SmoothRiemannianMetric I M) (x : M) :
    ((gramMatrixAt (I := I) (M := M) g x)⁻¹).PosSemidef :=
  (gramMatrixAt_posDef (I := I) (M := M) g x).inv.posSemidef

lemma gramMatrixAt_inv_eigenvalues_pos
    (g : SmoothRiemannianMetric I M) (x : M) (k : Fin (Module.finrank ℝ E)) :
    0 < (gramMatrixAt_inv_isHermitian (I := I) (M := M) g x).eigenvalues k := by
  have hpd : ((gramMatrixAt (I := I) (M := M) g x)⁻¹).PosDef :=
    (gramMatrixAt_posDef (I := I) (M := M) g x).inv
  exact hpd.eigenvalues_pos k

lemma gramMatrixAt_isUnit
    (g : SmoothRiemannianMetric I M) (x : M) :
    IsUnit (gramMatrixAt (I := I) (M := M) g x) :=
  (gramMatrixAt_posDef (I := I) (M := M) g x).isUnit

lemma gramMatrixAt_inv_mul_self
    (g : SmoothRiemannianMetric I M) (x : M) :
    (gramMatrixAt (I := I) (M := M) g x)⁻¹ *
        gramMatrixAt (I := I) (M := M) g x = 1 := by
  refine Matrix.nonsing_inv_mul _ ?_
  exact Matrix.isUnit_iff_isUnit_det _ |>.mp
    (gramMatrixAt_isUnit (I := I) (M := M) g x)

end DifferentialGeometry.TensorMetric
