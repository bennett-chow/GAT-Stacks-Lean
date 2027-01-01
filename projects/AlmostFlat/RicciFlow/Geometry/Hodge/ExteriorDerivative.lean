/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Hodge.Codifferential
import DifferentialGeometry.Geometry.Connection.ExteriorDerivative
import DifferentialGeometry.Tensor.Multilinear.Bundle.Evaluation

/-!
# Exterior derivative as alternation of a torsion-free covariant derivative

We identify the existing chart-defined exterior derivative with the unnormalized
alternating sum of the induced covariant derivative. Coordinate-extension helper
proofs are adapted from the degree-one private helpers in pinned
`DifferentialGeometry.Geometry.Connection.ExteriorDerivative`.
-/

noncomputable section

open Bundle Set ContinuousAlternatingMap Function Filter FiberBundle Finset
open DifferentialGeometry.Tensor0SBundle
open scoped Topology Manifold ContDiff Bundle BigOperators

namespace DifferentialGeometry.DifferentialForm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

private theorem extend_eq_symmL
    (x : M) (v : TangentSpace I x) {y : M}
    (hy : y ∈ (trivializationAt E (TangentSpace I) x).baseSet) :
    FiberBundle.extend E v y =
      (trivializationAt E (TangentSpace I) x).symmL Real y
        ((trivializationAt E (TangentSpace I) x).continuousLinearMapAt Real x v) := by
  let e := trivializationAt E (TangentSpace I) x
  have hx : x ∈ e.baseSet := mem_baseSet_trivializationAt E (TangentSpace I) x
  unfold FiberBundle.extend
  rw [e.symmL_apply hy, e.apply_eq_prod_continuousLinearEquivAt Real x hx v]
  apply congrArg (e.symm y)
  exact congrFun (e.coe_continuousLinearEquivAt_eq (R := Real) hx) v

private theorem mlieBracket_extend_extend_eq_zero
    (x : M) (v w : TangentSpace I x) :
    VectorField.mlieBracket I (FiberBundle.extend E v) (FiberBundle.extend E w) x = 0 := by
  rw [← VectorField.mlieBracketWithin_univ, VectorField.mlieBracketWithin_apply]
  let e := trivializationAt E (TangentSpace I) x
  let vE := e.continuousLinearMapAt Real x v
  let wE := e.continuousLinearMapAt Real x w
  have hleft :
      VectorField.mpullbackWithin 𝓘(Real, E) I (extChartAt I x).symm
          (FiberBundle.extend E v) (Set.range I) =ᶠ[nhdsWithin (extChartAt I x x) (Set.range I)]
        fun _ : E => vE := by
    filter_upwards [extChartAt_target_mem_nhdsWithin (I := I) x] with y hy
    simp only [VectorField.mpullbackWithin_apply]
    have hysrc : (extChartAt I x).symm y ∈ (chartAt H x).source := by
      rw [← extChartAt_source (I := I)]
      exact (extChartAt I x).map_target hy
    have hybase : (extChartAt I x).symm y ∈ e.baseSet := by
      rw [TangentBundle.trivializationAt_baseSet]
      exact hysrc
    rw [extend_eq_symmL (I := I) x v hybase]
    rw [TangentBundle.symmL_trivializationAt hysrc]
    rw [(extChartAt I x).right_inv hy]
    exact ContinuousLinearMap.IsInvertible.inverse_apply_self
      (isInvertible_mfderivWithin_extChartAt_symm (I := I) hy) vE
  have hright :
      VectorField.mpullbackWithin 𝓘(Real, E) I (extChartAt I x).symm
          (FiberBundle.extend E w) (Set.range I) =ᶠ[nhdsWithin (extChartAt I x x) (Set.range I)]
        fun _ : E => wE := by
    filter_upwards [extChartAt_target_mem_nhdsWithin (I := I) x] with y hy
    simp only [VectorField.mpullbackWithin_apply]
    have hysrc : (extChartAt I x).symm y ∈ (chartAt H x).source := by
      rw [← extChartAt_source (I := I)]
      exact (extChartAt I x).map_target hy
    have hybase : (extChartAt I x).symm y ∈ e.baseSet := by
      rw [TangentBundle.trivializationAt_baseSet]
      exact hysrc
    rw [extend_eq_symmL (I := I) x w hybase]
    rw [TangentBundle.symmL_trivializationAt hysrc]
    rw [(extChartAt I x).right_inv hy]
    exact ContinuousLinearMap.IsInvertible.inverse_apply_self
      (isInvertible_mfderivWithin_extChartAt_symm (I := I) hy) wE
  have hleft' :
      VectorField.mpullbackWithin 𝓘(Real, E) I (extChartAt I x).symm
          (FiberBundle.extend E v) (Set.range I) =ᶠ[
            nhdsWithin (extChartAt I x x)
              ((extChartAt I x).symm ⁻¹' Set.univ ∩ Set.range I)]
        fun _ : E => vE := by
    simpa using hleft
  have hright' :
      VectorField.mpullbackWithin 𝓘(Real, E) I (extChartAt I x).symm
          (FiberBundle.extend E w) (Set.range I) =ᶠ[
            nhdsWithin (extChartAt I x x)
              ((extChartAt I x).symm ⁻¹' Set.univ ∩ Set.range I)]
        fun _ : E => wE := by
    simpa using hright
  rw [Filter.EventuallyEq.lieBracketWithin_vectorField_eq_of_mem hleft' hright' (by simp)]
  change (mfderiv I 𝓘(Real, E) (extChartAt I x) x).inverse
    (VectorField.lieBracketWithin Real (fun _ : E => vE) (fun _ : E => wE)
      ((extChartAt I x).symm ⁻¹' Set.univ ∩ Set.range I) (extChartAt I x x)) = 0
  exact (congrArg (mfderiv I 𝓘(ℝ, E) (extChartAt I x) x).inverse
    (show VectorField.lieBracketWithin ℝ (fun _ : E => vE) (fun _ : E => wE)
      ((extChartAt I x).symm ⁻¹' Set.univ ∩ Set.range I) (extChartAt I x x) = 0 by
      simp [VectorField.lieBracketWithin])).trans (ContinuousLinearMap.map_zero _)


omit [IsManifold I ∞ M] in
private theorem mvfderiv_eq_fderiv_of_writtenInExtChartAt_eventuallyEq
    [BoundarylessManifold I M]
    {f : M → Real} {φ : E → Real} {x : M}
    (hf : MDifferentiableAt I 𝓘(Real, Real) f x)
    (hφ : writtenInExtChartAt I 𝓘(Real, Real) x f =ᶠ[nhds (extChartAt I x x)] φ)
    (v : TangentSpace I x) :
    mvfderiv (I := I) f x v = fderiv Real φ (extChartAt I x x) v := by
  rw [mvfderiv_apply_eq_fderivWithin_writtenInExtChartAt (I := I) hf]
  have hzint : extChartAt I x x ∈ interior (Set.range I) := by
    exact interior_mono (extChartAt_target_subset_range x)
      ((ModelWithCorners.isInteriorPoint_iff (I := I)).mp
        (BoundarylessManifold.isInteriorPoint (I := I) (M := M) (x := x)))
  rw [fderivWithin_of_mem_nhds (mem_interior_iff_mem_nhds.mp hzint)]
  rw [hφ.fderiv_eq]
  rfl

private def localFormRep {k : ℕ} (α : DifferentialForm I M k) (x : M) :
    E → E [⋀^Fin k]→L[ℝ] ℝ := fun z =>
  (trivializationAt (E [⋀^Fin k]→L[ℝ] ℝ)
    (Bundle.continuousAlternatingMap ℝ (Fin k) E (TangentSpace I) ℝ
      (Bundle.Trivial M ℝ)) x ⟨(extChartAt I x).symm z, α ((extChartAt I x).symm z)⟩).2

private theorem localFormRep_apply_eventuallyEq [BoundarylessManifold I M]
    {k : ℕ} (α : DifferentialForm I M k) (x : M) (v : Fin k → TangentSpace I x) :
    writtenInExtChartAt I 𝓘(ℝ, ℝ) x
        (fun y => α y (fun i => FiberBundle.extend E (v i) y)) =ᶠ[𝓝 (extChartAt I x x)]
      fun z => localFormRep α x z
        (fun i => (trivializationAt E (TangentSpace I) x).continuousLinearMapAt ℝ x (v i)) := by
  have hzint : extChartAt I x x ∈ interior ((extChartAt I x).target) :=
    (ModelWithCorners.isInteriorPoint_iff (I := I)).mp
      (BoundarylessManifold.isInteriorPoint (I := I) (M := M) (x := x))
  filter_upwards [mem_interior_iff_mem_nhds.mp hzint] with z hz
  have hybase : (extChartAt I x).symm z ∈
      (trivializationAt E (TangentSpace I) x).baseSet := by
    rw [TangentBundle.trivializationAt_baseSet]
    simpa [extChartAt_source] using (extChartAt I x).map_target hz
  simp only [writtenInExtChartAt, Function.comp_apply, localFormRep,
    continuousAlternatingMap_trivializationAt_apply]
  apply congrArg (α ((extChartAt I x).symm z))
  funext i
  exact extend_eq_symmL x (v i) hybase

private theorem correction_sum_zero {k : ℕ} (a : E [⋀^Fin k]→L[ℝ] ℝ)
    (v : Fin (k + 1) → E) (b : Fin (k + 1) → Fin (k + 1) → E)
    (hb : ∀ i j, b i j = b j i) :
    ∑ i : Fin (k + 1), (-1 : ℤ) ^ i.val •
      ∑ j : Fin k, a (Function.update (i.removeNth v) j (b i (i.succAbove j))) = 0 := by
  cases k with
  | zero => simp
  | succ n =>
    simp only [smul_sum]
    rw [Fin.sum_sum_eq_sum_triangle_add]
    refine Fintype.sum_eq_zero _ fun i => Finset.sum_eq_zero fun j hj => ?_
    rw [Finset.mem_Ici] at hj
    simp only [← Fin.insertNth_removeNth, map_insertNth]
    rw [Fin.removeNth_removeNth_eq_swap]
    have H₁ : i.castSucc.succAbove j = j.succ := by
      simp [Fin.succAbove_of_le_castSucc, hj]
    have H₂ : j.predAbove i.castSucc = i := by
      simp [Fin.predAbove_of_le_castSucc, hj]
    have H₃ : j.succ.succAbove i = i.castSucc := by
      simp [Fin.succAbove_of_castSucc_lt, hj]
    simp +unfoldPartialApp only [
      H₁, H₂, H₃, hb i.castSucc j.succ]
    simp
    ring

variable [FiniteDimensional ℝ E]

private theorem form_extend_eval_mdifferentiableAt {k : ℕ}
    (α : DifferentialForm I M k) (x : M) (v : Fin k → TangentSpace I x) :
    MDifferentiableAt I 𝓘(ℝ, ℝ)
      (fun y => α y (fun i => FiberBundle.extend E (v i) y)) x := by
  exact (TensorMultilinear.contMDiffAt_section_apply
    (fun y => (α y).toContinuousMultilinearMap)
    (α.contMDiff_toFun x).alternating_bundle_toMultilinear
    (fun i => FiberBundle.extend E (v i))
    (fun i => FiberBundle.contMDiffAt_extend I E (v i))).mdifferentiableAt (by simp)

/-- The actual exterior derivative evaluated on coordinate extensions of arbitrary
vectors. These extensions commute at their common base point. -/
theorem exteriorDerivative_apply_extend [BoundarylessManifold I M]
    {k : ℕ} (α : DifferentialForm I M k) (x : M)
    (v : Fin (k + 1) → TangentSpace I x) :
    exteriorDerivative α x v = ∑ i, (-1 : ℤ) ^ i.val •
      mvfderiv I (fun y => α y (fun j => FiberBundle.extend E (v (i.succAbove j)) y))
        x (v i) := by
  let e := trivializationAt E (TangentSpace I) x
  let ed := trivializationAt (E [⋀^Fin (k + 1)]→L[ℝ] ℝ)
    (Bundle.continuousAlternatingMap ℝ (Fin (k + 1)) E (TangentSpace I) ℝ
      (Bundle.Trivial M ℝ)) x
  have he : e.continuousLinearMapAt ℝ x = ContinuousLinearMap.id ℝ E := by
    rw [TangentBundle.continuousLinearMapAt_trivializationAt_eq_core (by simp)]
    apply ContinuousLinearMap.ext
    intro u
    exact tangentCoordChange_self (I := I) (x := x) (z := x) (by simp)
  let vE : Fin (k + 1) → E := fun i => e.continuousLinearMapAt ℝ x (v i)
  have hvE (i) : vE i = v i := by
    change e.continuousLinearMapAt ℝ x (v i) = v i
    rw [he]
    rfl
  have hstep : exteriorDerivativeAt α x v =
      (ed ⟨x, exteriorDerivativeAt α x⟩).2 vE := by
    rw [continuousAlternatingMap_trivializationAt_apply]
    apply congrArg (exteriorDerivativeAt α x)
    funext i
    exact (Trivialization.symmL_continuousLinearMapAt
      (R := ℝ) e (mem_baseSet_trivializationAt E (TangentSpace I) x) (v i)).symm
  have hloc := exteriorDerivative_localRepresentation (IM := I) (M := M)
    (α := α) (x₀ := x) (x := x) (mem_extChartAt_source x)
    (BoundarylessManifold.isInteriorPoint (I := I) (M := M) (x := x))
  have hloc' : (ed ⟨x, exteriorDerivativeAt α x⟩).2 =
      extDeriv (localFormRep α x) (extChartAt I x x) := hloc
  have hzint : extChartAt I x x ∈ interior (extChartAt I x).target :=
    (ModelWithCorners.isInteriorPoint_iff (I := I)).mp
      (BoundarylessManifold.isInteriorPoint (I := I) (M := M) (x := x))
  have hrep : DifferentiableAt ℝ (localFormRep α x) (extChartAt I x x) :=
    ((localRep_contDiffOn α x).contDiffAt
      (mem_interior_iff_mem_nhds.mp hzint)).differentiableAt (by simp)
  rw [exteriorDerivative_apply, hstep, hloc', extDeriv_apply hrep]
  apply Finset.sum_congr rfl
  intro i _
  apply congrArg ((-1 : ℤ) ^ i.val • ·)
  have hderiv := mvfderiv_eq_fderiv_of_writtenInExtChartAt_eventuallyEq
    (form_extend_eval_mdifferentiableAt α x (i.removeNth v))
    (localFormRep_apply_eventuallyEq α x (i.removeNth v)) (v i)
  rw [hvE i]
  exact hderiv.symm

/-- For a torsion-free connection the actual exterior derivative is the
unnormalized alternation of its induced covariant derivative. -/
theorem exteriorDerivative_eq_uncurryFin_of_torsion_eq_zero
    [BoundarylessManifold I M] [T2Space M]
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (htorsion : cov.torsion = 0) {k : ℕ} (α : DifferentialForm I M k) (x : M) :
    exteriorDerivative α x = ContinuousAlternatingMap.uncurryFin (cov.alternating k α x) := by
  classical
  apply ContinuousAlternatingMap.ext
  intro v
  rw [exteriorDerivative_apply_extend, ContinuousAlternatingMap.uncurryFin_apply]
  have hc (i : Fin (k + 1)) :
      cov.alternating k α x (v i) (i.removeNth v) =
        mvfderiv I (fun y => α y (fun j => FiberBundle.extend E (v (i.succAbove j)) y))
          x (v i) - ∑ j : Fin k, α x (Function.update (i.removeNth v) j
            (cov (FiberBundle.extend E (v (i.succAbove j))) x (v i))) := by
    have h := CovariantDerivative.alternating_apply_of_mdifferentiableAt cov k
        (fun j => FiberBundle.extend E (v (i.succAbove j))) α.mdifferentiableAt
        (fun j => FiberBundle.mdifferentiableAt_extend I E (v (i.succAbove j))) (v i)
    simp only [FiberBundle.extend_apply_self] at h
    exact h
  simp_rw [hc, smul_sub]
  rw [Finset.sum_sub_distrib]
  have hb (i j : Fin (k + 1)) :
      cov (FiberBundle.extend E (v j)) x (v i) =
        cov (FiberBundle.extend E (v i)) x (v j) := by
    have ht := cov.torsion_apply_eq_extend (v i) (v j)
    rw [mlieBracket_extend_extend_eq_zero] at ht
    simp only [FiberBundle.extend_apply_self, sub_zero] at ht
    have hzero : cov.torsion x (v i) (v j) = 0 := by rw [htorsion]; rfl
    exact sub_eq_zero.mp (ht.symm.trans hzero)
  rw [correction_sum_zero (α x) v
    (fun i j => cov (FiberBundle.extend E (v j)) x (v i)) hb, sub_zero]

/-- The exterior derivative of an actual form is alternation of its actual
Levi-Civita derivative, with no averaging factor. -/
theorem exteriorDerivative_eq_uncurryFin_leviCivita
    [BoundarylessManifold I M] [T2Space M]
    (g : SmoothRiemannianMetric I M) {k : ℕ} (α : DifferentialForm I M k) (x : M) :
    exteriorDerivative α x = ContinuousAlternatingMap.uncurryFin
      ((Geometry.Connection.leviCivitaConnectionOfMetric g).alternating k α x) := by
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  exact exteriorDerivative_eq_uncurryFin_of_torsion_eq_zero _
    (Geometry.Connection.LeviCivita_torsion_eq_zero g) α x

end DifferentialGeometry.DifferentialForm
