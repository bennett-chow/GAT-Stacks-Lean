/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Integration.Measure.EuclideanSlicing
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! # Actual Euclidean slice maps and exact Tonelli integration -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold
open scoped ContDiff Manifold ENNReal
namespace RicciFlow.Analysis.Integration.Measure

/-- Insert the level coordinate into a Euclidean parameter vector. -/
def euclideanSlice {n : ℕ} (s : ℝ) (z : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin (n + 1)) := WithLp.toLp 2 (Fin.cons s z)

/-- The actual linear differential of insertion of a fixed level. -/
def euclideanSliceLinear (n : ℕ) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) :=
  (euclideanHeadTail n).symm.toContinuousLinearMap.comp
    ((ContinuousLinearMap.inr ℝ ℝ (Fin n → ℝ)).comp
      (EuclideanSpace.equiv (Fin n) ℝ).toContinuousLinearMap)

theorem euclideanSliceLinear_apply {n : ℕ} (z : EuclideanSpace ℝ (Fin n)) :
    euclideanSliceLinear n z = euclideanSlice 0 z := rfl

/-- The slice insertion is affine and smooth. -/
theorem contDiff_euclideanSlice {n : ℕ} (s : ℝ) : ContDiff ℝ ∞ (@euclideanSlice n s) := by
  have he : euclideanSlice s = fun z => euclideanSlice s 0 + euclideanSliceLinear n z := by
    funext z
    ext i
    refine Fin.cases ?_ (fun j => ?_) i <;> simp [euclideanSlice, euclideanSliceLinear]
  rw [he]
  exact contDiff_const.add (euclideanSliceLinear n).contDiff

/-- Its derivative inserts a zero head coordinate. -/
theorem hasFDerivAt_euclideanSlice {n : ℕ} (s : ℝ) (z : EuclideanSpace ℝ (Fin n)) :
    HasFDerivAt (euclideanSlice s) (euclideanSliceLinear n) z := by
  have he : euclideanSlice s = fun z => euclideanSlice s 0 + euclideanSliceLinear n z := by
    funext z
    ext i
    refine Fin.cases ?_ (fun j => ?_) i <;> simp [euclideanSlice, euclideanSliceLinear]
  rw [he]
  convert (hasFDerivAt_const (euclideanSlice s 0) z).add
    (euclideanSliceLinear n).hasFDerivAt using 1
  simp

/-- The slice insertion is a topological embedding, with continuous tail inverse. -/
theorem isEmbedding_euclideanSlice {n : ℕ} (s : ℝ) :
    Topology.IsEmbedding (@euclideanSlice n s) := by
  let tail : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin n) :=
    fun y => (EuclideanSpace.equiv (Fin n) ℝ).symm ((euclideanHeadTail n y).2)
  have hi : Function.LeftInverse tail (euclideanSlice s) := by
    intro z
    rfl
  apply hi.isEmbedding
  · exact (EuclideanSpace.equiv (Fin n) ℝ).symm.continuous.comp
      (continuous_snd.comp (euclideanHeadTail n).continuous)
  · exact (contDiff_euclideanSlice s).continuous

@[simp]
theorem euclideanSliceLinear_single {n : ℕ} (i : Fin n) :
    euclideanSliceLinear n (EuclideanSpace.single i 1) = EuclideanSpace.single i.succ 1 := by
  ext j
  refine Fin.cases ?_ (fun k => ?_) j <;>
    simp [euclideanSliceLinear_apply, euclideanSlice, Pi.single_apply]


/-- Open parameter domain of a fixed coordinate slice. -/
def sliceDomain {n : ℕ} (U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin (n + 1))))
    (s : ℝ) : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)) :=
  ⟨euclideanSlice s ⁻¹' U, U.isOpen.preimage (contDiff_euclideanSlice s).continuous⟩

/-- The fixed-level linear inclusion is injective. -/
theorem euclideanSliceLinear_injective (n : ℕ) :
    Function.Injective (euclideanSliceLinear n) :=
  (isEmbedding_euclideanSlice (n := n) 0).injective

/-- Joint continuity of level and slice coordinates. -/
theorem continuous_euclideanSlice_uncurry (n : ℕ) :
    Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin n) => euclideanSlice p.1 p.2) := by
  exact (euclideanHeadTail n).symm.continuous.comp
    (continuous_fst.prodMk ((EuclideanSpace.equiv (Fin n) ℝ).continuous.comp continuous_snd))

private local instance (n : ℕ) : MeasurableSpace (EuclideanSpace ℝ (Fin n)) := borel _
private local instance (n : ℕ) : BorelSpace (EuclideanSpace ℝ (Fin n)) := ⟨rfl⟩

/-- Euclidean coordinates preserve exactly Lebesgue volume in every dimension. -/
theorem measurePreserving_euclidean_coordinates (n : ℕ) :
    MeasurePreserving (EuclideanSpace.equiv (Fin n) ℝ) volume
      (volume : Measure (Fin n → ℝ)) := by
  refine ⟨(EuclideanSpace.equiv (Fin n) ℝ).continuous.measurable, ?_⟩
  rw [← (EuclideanSpace.basisFun (Fin n) ℝ).addHaar_eq_volume, Module.Basis.map_addHaar]
  have hb : (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.map
      (EuclideanSpace.equiv (Fin n) ℝ).toLinearEquiv = Pi.basisFun ℝ (Fin n) := by
    apply Module.Basis.eq_of_apply_eq
    intro i
    ext j
    simp [Pi.single_apply]
  rw [hb, Module.Basis.addHaar_def, Module.Basis.parallelepiped_basisFun,
    addHaarMeasure_eq_volume_pi]

/-- Exact nonnegative slicing with Euclidean, rather than sup-norm, slice parameters. -/
theorem lintegral_eq_euclideanSlice {n : ℕ}
    {F : EuclideanSpace ℝ (Fin (n + 1)) → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ y, F y) = ∫⁻ s : ℝ, ∫⁻ z : EuclideanSpace ℝ (Fin n), F (euclideanSlice s z) := by
  rw [lintegral_eq_euclidean_slices hF]
  apply lintegral_congr
  intro s
  rw [← (measurePreserving_euclidean_coordinates n).map_eq]
  have he : MeasurableEmbedding (EuclideanSpace.equiv (Fin n) ℝ) :=
    (EuclideanSpace.equiv (Fin n) ℝ).toHomeomorph.isClosedEmbedding.measurableEmbedding
  exact he.lintegral_map (fun y => F (WithLp.toLp 2 (Fin.cons s y)))

end RicciFlow.Analysis.Integration.Measure
