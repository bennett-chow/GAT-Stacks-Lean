import DifferentialGeometry.Geometry.Connection.TensorNabla.Alternating
import DifferentialGeometry.Geometry.Connection.LeviCivita.Defs
import DifferentialGeometry.Tensor.Exterior.Cotangent
import DifferentialGeometry.Tensor.Exterior.Exact
import DifferentialGeometry.Geometry.Connection.TensorNabla.Differentiability.Cotangent
import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Torsion
import Mathlib.Analysis.Calculus.DifferentialForm.VectorField

noncomputable section

open Bundle Set ContinuousAlternatingMap Function Filter FiberBundle
open scoped Topology Manifold ContDiff Bundle

namespace DifferentialGeometry
namespace DifferentialForm


variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners Real E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-! Covariant formula for the actual exterior derivative. The local-coordinate
argument extends the pinned upstream cotangent calculation to differential forms. -/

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

set_option backward.isDefEq.respectTransparency false in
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
  rw [show VectorField.lieBracketWithin Real (fun _ : E => vE) (fun _ : E => wE)
      ((extChartAt I x).symm ⁻¹' Set.univ ∩ Set.range I) (extChartAt I x x) = 0 by
    simp [VectorField.lieBracketWithin]]
  exact ContinuousLinearMap.map_zero _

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

private theorem multilinear_eval_mdifferentiableAt (k : ℕ)
    {T : ∀ y : M, Bundle.continuousMultilinearMap ℝ k E (TangentSpace I) y}
    (Y : Fin k → ∀ y : M, TangentSpace I y) {x : M}
    (hT : MDifferentiableAt I
      (I.prod 𝓘(ℝ, ContinuousMultilinearMap ℝ (fun _ : Fin k => E) ℝ))
      (fun y => (⟨y, T y⟩ : TotalSpace
        (ContinuousMultilinearMap ℝ (fun _ : Fin k => E) ℝ)
        (Bundle.continuousMultilinearMap ℝ k E (TangentSpace I)))) x)
    (hY : ∀ i, MDifferentiableAt I (I.prod 𝓘(ℝ, E))
      (fun y => (⟨y, Y i y⟩ : TotalSpace E (TangentSpace I))) x) :
    MDifferentiableAt I 𝓘(ℝ, ℝ) (fun y => T y (fun i => Y i y)) x := by
  induction k with
  | zero =>
    simpa only [show (fun y : M => T y (fun i => Y i y)) =
      (fun y => T y Fin.elim0) from funext fun y => congrArg (T y) (Subsingleton.elim _ _)]
      using (mdifferentiableAt_multilinear_bundle_zero.mp hT).2
  | succ k ih =>
    let S (y : M) := Bundle.continuousMultilinearMap.curryLeftEquiv
      (𝕜 := ℝ) (F := E) (E := TangentSpace I) k y (T y) (Y 0 y)
    have hS : MDifferentiableAt I
        (I.prod 𝓘(ℝ, ContinuousMultilinearMap ℝ (fun _ : Fin k => E) ℝ))
        (fun y => (⟨y, S y⟩ : TotalSpace
          (ContinuousMultilinearMap ℝ (fun _ : Fin k => E) ℝ)
          (Bundle.continuousMultilinearMap ℝ k E (TangentSpace I)))) x :=
      hT.multilinear_bundle_curry_left.clm_bundle_apply (hY 0)
    have hcons (y : M) : Fin.cons (Y 0 y) (fun i => Y i.succ y) = (fun i => Y i y) :=
      Fin.cons_self_tail (fun i => Y i y)
    simpa only [S, Bundle.continuousMultilinearMap.curryLeftEquiv_apply,
      hcons] using ih (fun i => Y i.succ) hS (fun i => hY i.succ)

private def formLocalRep {k : ℕ} (α : DifferentialForm I M k) (x : M) :
    E → E [⋀^Fin k]→L[ℝ] ℝ := fun z =>
  (trivializationAt (E [⋀^Fin k]→L[ℝ] ℝ)
    (Bundle.continuousAlternatingMap ℝ (Fin k) E (TangentSpace I) ℝ
      (Bundle.Trivial M ℝ)) x
      ⟨(extChartAt I x).symm z, α ((extChartAt I x).symm z)⟩).2

private theorem formLocalRep_eval_eventuallyEq [BoundarylessManifold I M]
    {k : ℕ} (α : DifferentialForm I M k) (x : M) (v : Fin k → TangentSpace I x) :
    writtenInExtChartAt I 𝓘(ℝ, ℝ) x
      (fun y : M => α y (fun i => FiberBundle.extend E (v i) y)) =ᶠ[
        nhds (extChartAt I x x)]
      fun z => formLocalRep α x z
        (fun i => (trivializationAt E (TangentSpace I) x).continuousLinearMapAt ℝ x (v i)) := by
  have hzint : extChartAt I x x ∈ interior ((extChartAt I x).target) :=
    (ModelWithCorners.isInteriorPoint_iff (I := I)).mp
      (BoundarylessManifold.isInteriorPoint (I := I) (M := M) (x := x))
  filter_upwards [mem_interior_iff_mem_nhds.mp hzint] with z hz
  have hybase : (extChartAt I x).symm z ∈
      (trivializationAt E (TangentSpace I) x).baseSet := by
    rw [TangentBundle.trivializationAt_baseSet]
    simpa [extChartAt_source] using (extChartAt I x).map_target hz
  simp only [writtenInExtChartAt, Function.comp_apply]
  unfold formLocalRep
  rw [continuousAlternatingMap_trivializationAt_apply]
  apply congrArg (α ((extChartAt I x).symm z))
  funext i
  exact extend_eq_symmL x (v i) hybase

private theorem exteriorDerivative_apply_extend [BoundarylessManifold I M]
    {k : ℕ} (α : DifferentialForm I M k) (x : M) (v : Fin (k+1) → TangentSpace I x) :
    exteriorDerivative α x v =
      ∑ i : Fin (k+1), (-1 : ℝ) ^ (i : ℕ) *
        mvfderiv (I := I)
          (fun y : M => α y (fun j => FiberBundle.extend E (i.removeNth v j) y)) x (v i) := by
  let e := trivializationAt E (TangentSpace I) x
  let ed := trivializationAt (E [⋀^Fin (k+1)]→L[ℝ] ℝ)
    (Bundle.continuousAlternatingMap ℝ (Fin (k+1)) E (TangentSpace I) ℝ
      (Bundle.Trivial M ℝ)) x
  have he : e.continuousLinearMapAt ℝ x = ContinuousLinearMap.id ℝ E := by
    rw [TangentBundle.continuousLinearMapAt_trivializationAt_eq_core (by simp)]
    apply ContinuousLinearMap.ext
    intro u
    exact tangentCoordChange_self (I := I) (x := x) (z := x) (by simp)
  have hstep : exteriorDerivativeAt α x v = (ed ⟨x, exteriorDerivativeAt α x⟩).2 v := by
    rw [continuousAlternatingMap_trivializationAt_apply]
    apply congrArg (exteriorDerivativeAt α x)
    funext i
    have h := Trivialization.symmL_continuousLinearMapAt (R := ℝ) e
      (mem_baseSet_trivializationAt E (TangentSpace I) x) (v i)
    rw [he] at h
    exact h.symm
  have hloc := exteriorDerivative_localRepresentation (IM := I) (M := M)
    (α := α) (x₀ := x) (x := x) (mem_extChartAt_source x)
    (BoundarylessManifold.isInteriorPoint (I := I) (M := M) (x := x))
  have hloc' : (ed ⟨x, exteriorDerivativeAt α x⟩).2 =
      extDeriv (formLocalRep α x) (extChartAt I x x) := hloc
  have hzint : extChartAt I x x ∈ interior (extChartAt I x).target :=
    (ModelWithCorners.isInteriorPoint_iff (I := I)).mp
      (BoundarylessManifold.isInteriorPoint (I := I) (M := M) (x := x))
  have hrep : DifferentiableAt ℝ (formLocalRep α x) (extChartAt I x x) :=
    ((localRep_contDiffOn α x).contDiffAt
      (mem_interior_iff_mem_nhds.mp hzint)).differentiableAt (by simp)
  rw [exteriorDerivative_apply, hstep, hloc', extDeriv_apply hrep v]
  apply Finset.sum_congr rfl
  intro i _
  let vE : Fin (k+1) → E := v
  change ((-1 : ℤ) ^ (i : ℕ)) •
    (fderiv ℝ (fun z => formLocalRep α x z (i.removeNth vE)) (extChartAt I x x)) (vE i) = _
  rw [zsmul_eq_mul, Int.cast_pow, Int.cast_neg, Int.cast_one]
  apply congrArg (fun t : ℝ => (-1 : ℝ) ^ (i : ℕ) * t)
  have hp := multilinear_eval_mdifferentiableAt k
    (fun j y => FiberBundle.extend E (i.removeNth v j) y)
    α.mdifferentiableAt.alternating_bundle_toMultilinear
    (fun j => mdifferentiableAt_extend I E (i.removeNth v j))
  have hev := formLocalRep_eval_eventuallyEq α x (i.removeNth v)
  change writtenInExtChartAt I 𝓘(ℝ, ℝ) x
      (fun y : M => α y (fun j => FiberBundle.extend E (i.removeNth v j) y)) =ᶠ[
        nhds (extChartAt I x x)]
      fun z => formLocalRep α x z (fun j => e.continuousLinearMapAt ℝ x (i.removeNth v j)) at hev
  simp only [he] at hev
  exact (mvfderiv_eq_fderiv_of_writtenInExtChartAt_eventuallyEq hp hev (v i)).symm

variable [BoundarylessManifold I M] [FiniteDimensional ℝ E] [T2Space M]

omit [BoundarylessManifold I M] in
private theorem alternating_two_apply_extend
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (α : DifferentialForm I M 2) (x : M) (u v w : TangentSpace I x) :
    cov.alternating 2 (fun y => α y) x u ![v, w] =
      mvfderiv (I := I)
        (fun y => α y ![FiberBundle.extend E v y, FiberBundle.extend E w y]) x u -
      α x ![cov (FiberBundle.extend E v) x u, w] -
      α x ![v, cov (FiberBundle.extend E w) x u] := by
  have h := CovariantDerivative.alternating_apply_of_mdifferentiableAt cov 2
    (fun i y => FiberBundle.extend E (![v, w] i) y)
    α.mdifferentiableAt (fun i => mdifferentiableAt_extend I E (![v, w] i)) u
  simp only [FiberBundle.extend_apply_self, Fin.sum_univ_two] at h
  have hvec (y : M) : (fun i => FiberBundle.extend E (![v, w] i) y) =
      ![FiberBundle.extend E v y, FiberBundle.extend E w y] := by
    ext i
    fin_cases i <;> rfl
  have hu0 (a : TangentSpace I x) :
      Function.update (fun i => ![v, w] i) 0 a = ![a, w] := by
    ext i
    fin_cases i <;> simp
  have hu1 (a : TangentSpace I x) :
      Function.update (fun i => ![v, w] i) 1 a = ![v, a] := by
    ext i
    fin_cases i <;> simp
  simpa only [hvec, Matrix.cons_val_zero, Matrix.cons_val_one, hu0, hu1,
    sub_add_eq_sub_sub] using h

omit [BoundarylessManifold I M] [FiniteDimensional ℝ E] [T2Space M] in
private theorem alternating_two_swap (α : DifferentialForm I M 2) (x : M)
    (v w : TangentSpace I x) : α x ![w, v] = -α x ![v, w] := by
  have h := (α x).toAlternatingMap.map_swap ![v, w]
    (show (0 : Fin 2) ≠ 1 by decide)
  have hs : ![v, w] ∘ Equiv.swap (0 : Fin 2) 1 = ![w, v] := by
    ext i
    fin_cases i <;> simp
  simpa only [hs, ContinuousAlternatingMap.coe_toAlternatingMap] using h

/-- On a torsion-free connection, the actual exterior derivative of a two-form
is the alternating sum of its induced covariant derivative. -/
theorem exteriorDerivative_two_eq_covariant_of_torsion_eq_zero
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (htorsion : cov.torsion = 0) (α : DifferentialForm I M 2)
    (x : M) (u v w : TangentSpace I x) :
    exteriorDerivative α x ![u, v, w] =
      cov.alternating 2 (fun y => α y) x u ![v, w] -
      cov.alternating 2 (fun y => α y) x v ![u, w] +
      cov.alternating 2 (fun y => α y) x w ![u, v] := by
  have hc (a b : TangentSpace I x) :
      cov (FiberBundle.extend E a) x b = cov (FiberBundle.extend E b) x a := by
    have h := cov.torsion_apply_eq_extend a b
    rw [htorsion, mlieBracket_extend_extend_eq_zero] at h
    simp only [FiberBundle.extend_apply_self, sub_zero] at h
    exact (sub_eq_zero.mp h.symm).symm
  have hd := exteriorDerivative_apply_extend α x ![u, v, w]
  have hr0 : (0 : Fin 3).removeNth ![u, v, w] = ![v, w] := by
    ext i
    fin_cases i <;> rfl
  have hr1 : (1 : Fin 3).removeNth ![u, v, w] = ![u, w] := by
    ext i
    fin_cases i <;> rfl
  have hr2 : (2 : Fin 3).removeNth ![u, v, w] = ![u, v] := by
    ext i
    fin_cases i <;> rfl
  have hext (a b : TangentSpace I x) (y : M) :
      (fun i => FiberBundle.extend E (![a, b] i) y) =
        ![FiberBundle.extend E a y, FiberBundle.extend E b y] := by
    ext i
    fin_cases i <;> rfl
  rw [Fin.sum_univ_three] at hd
  simp only [
    hr0, hr1, hr2, hext, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two] at hd
  norm_num [Matrix.vecHead, Matrix.vecTail] at hd
  rw [exteriorDerivative_apply, hd, alternating_two_apply_extend, alternating_two_apply_extend,
    alternating_two_apply_extend]
  rw [hc v u, hc w u, hc w v,
    alternating_two_swap α x (cov (FiberBundle.extend E u) x w) v]
  ring

/-- The Levi–Civita specialization needs only the metric and the actual two-form. -/
theorem exteriorDerivative_two_eq_leviCivita
    (g : SmoothRiemannianMetric I M) (α : DifferentialForm I M 2)
    (x : M) (u v w : TangentSpace I x) :
    exteriorDerivative α x ![u, v, w] =
      (Geometry.Connection.LeviCivita (I := I) g).alternating 2
        (fun y => α y) x u ![v, w] -
      (Geometry.Connection.LeviCivita (I := I) g).alternating 2
        (fun y => α y) x v ![u, w] +
      (Geometry.Connection.LeviCivita (I := I) g).alternating 2
        (fun y => α y) x w ![u, v] :=
  exteriorDerivative_two_eq_covariant_of_torsion_eq_zero
    (Geometry.Connection.LeviCivita (I := I) g)
    (Geometry.Connection.LeviCivita_torsion_eq_zero (I := I) g) α x u v w

omit [BoundarylessManifold I M] in
private theorem alternating_one_apply_extend
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (α : DifferentialForm I M 1) (x : M) (u v : TangentSpace I x) :
    cov.alternating 1 (fun y => α y) x u ![v] =
      mvfderiv (I := I) (fun y => α y ![FiberBundle.extend E v y]) x u -
      α x ![cov (FiberBundle.extend E v) x u] := by
  have h := CovariantDerivative.alternating_apply_of_mdifferentiableAt cov 1
    (fun i y => FiberBundle.extend E (![v] i) y)
    α.mdifferentiableAt (fun i => mdifferentiableAt_extend I E (![v] i)) u
  have hvec (y : M) : (fun i => FiberBundle.extend E (![v] i) y) =
      ![FiberBundle.extend E v y] := by
    ext i
    fin_cases i
    rfl
  have hu (a : TangentSpace I x) : Function.update (fun i => ![v] i) 0 a = ![a] := by
    ext i
    fin_cases i
    simp
  simpa only [FiberBundle.extend_apply_self, Fin.sum_univ_one,
    hvec, Matrix.cons_val_zero, hu] using h

/-- The exterior derivative of a one-form is the antisymmetrization of its
covariant derivative for any torsion-free connection. -/
theorem exteriorDerivative_one_eq_covariant_of_torsion_eq_zero
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (htorsion : cov.torsion = 0) (α : DifferentialForm I M 1)
    (x : M) (u v : TangentSpace I x) :
    exteriorDerivative α x ![u, v] =
      cov.alternating 1 (fun y => α y) x u ![v] -
      cov.alternating 1 (fun y => α y) x v ![u] := by
  have hc : cov (FiberBundle.extend E v) x u = cov (FiberBundle.extend E u) x v := by
    have h := cov.torsion_apply_eq_extend v u
    rw [htorsion, mlieBracket_extend_extend_eq_zero] at h
    simp only [FiberBundle.extend_apply_self, sub_zero] at h
    exact (sub_eq_zero.mp h.symm).symm
  have hd := exteriorDerivative_apply_extend α x ![u, v]
  have hr0 : (0 : Fin 2).removeNth ![u, v] = ![v] := by
    ext i
    fin_cases i
    rfl
  have hr1 : (1 : Fin 2).removeNth ![u, v] = ![u] := by
    ext i
    fin_cases i
    rfl
  have hext (a : TangentSpace I x) (y : M) :
      (fun i => FiberBundle.extend E (![a] i) y) = ![FiberBundle.extend E a y] := by
    ext i
    fin_cases i
    rfl
  rw [Fin.sum_univ_two] at hd
  simp only [hr0, hr1, hext, Matrix.cons_val_zero, Matrix.cons_val_one] at hd
  norm_num [Matrix.vecHead, Matrix.vecTail] at hd
  rw [exteriorDerivative_apply, hd, alternating_one_apply_extend, alternating_one_apply_extend, hc]
  ring

/-- On one-forms the Levi–Civita derivative determines the exterior derivative. -/
theorem exteriorDerivative_one_eq_leviCivita
    (g : SmoothRiemannianMetric I M) (α : DifferentialForm I M 1)
    (x : M) (u v : TangentSpace I x) :
    exteriorDerivative α x ![u, v] =
      (Geometry.Connection.LeviCivita (I := I) g).alternating 1
        (fun y => α y) x u ![v] -
      (Geometry.Connection.LeviCivita (I := I) g).alternating 1
        (fun y => α y) x v ![u] :=
  exteriorDerivative_one_eq_covariant_of_torsion_eq_zero
    (Geometry.Connection.LeviCivita (I := I) g)
    (Geometry.Connection.LeviCivita_torsion_eq_zero (I := I) g) α x u v

/-- The connection correction in the alternating covariant derivative cancels
when its two vector inputs are symmetric. -/
private theorem alternating_connection_correction_eq_zero
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {k : ℕ}
    (α : V [⋀^Fin (k + 1)]→L[ℝ] ℝ) (v : Fin (k + 2) → V)
    (C : V → V → V) (hC : ∀ u w, C u w = C w u) :
    (∑ i : Fin (k + 2), ∑ j : Fin (k + 1),
      (-1 : ℝ) ^ (i : ℕ) *
        α (Function.update (i.removeNth v) j (C (v i) (v (i.succAbove j))))) = 0 := by
  rw [Fin.sum_sum_eq_sum_triangle_add]
  apply Fintype.sum_eq_zero
  intro i
  apply Finset.sum_eq_zero
  intro j hj
  rw [Finset.mem_Ici] at hj
  simp only [← Fin.insertNth_removeNth, map_insertNth]
  rw [Fin.removeNth_removeNth_eq_swap]
  have H₁ : i.castSucc.succAbove j = j.succ := by
    simp [Fin.succAbove_of_le_castSucc, hj]
  have H₂ : j.predAbove i.castSucc = i := by
    simp [Fin.predAbove_of_le_castSucc, hj]
  have H₃ : j.succ.succAbove i = i.castSucc := by
    simp [Fin.succAbove_of_castSucc_lt, hj]
  simp only [H₁, H₂, H₃, hC (v j.succ) (v i.castSucc),
    Fin.val_castSucc, Fin.val_succ, pow_succ, zsmul_eq_mul,
    Int.cast_pow, Int.cast_neg, Int.cast_one]
  ring


/-- On a torsion-free connection, exterior differentiation is the alternating
sum of the induced covariant derivative, in every form degree. -/
theorem exteriorDerivative_eq_covariant_of_torsion_eq_zero {k : ℕ}
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (htorsion : cov.torsion = 0) (α : DifferentialForm I M k)
    (x : M) (v : Fin (k + 1) → TangentSpace I x) :
    exteriorDerivative α x v =
      ∑ i : Fin (k + 1), (-1 : ℝ) ^ (i : ℕ) *
        cov.alternating k (fun y => α y) x (v i) (i.removeNth v) := by
  have hc (a b : TangentSpace I x) :
      cov (FiberBundle.extend E a) x b = cov (FiberBundle.extend E b) x a := by
    have h := cov.torsion_apply_eq_extend a b
    rw [htorsion, mlieBracket_extend_extend_eq_zero] at h
    simp only [FiberBundle.extend_apply_self, sub_zero] at h
    exact (sub_eq_zero.mp h.symm).symm
  have hcov (i : Fin (k + 1)) :
      cov.alternating k (fun y => α y) x (v i) (i.removeNth v) =
        mvfderiv (I := I)
          (fun y : M => α y (fun j => FiberBundle.extend E (i.removeNth v j) y)) x (v i) -
        ∑ j : Fin k, α x (Function.update (i.removeNth v) j
          (cov (FiberBundle.extend E (v (i.succAbove j))) x (v i))) := by
    have h := CovariantDerivative.alternating_apply_of_mdifferentiableAt cov k
      (fun j y => FiberBundle.extend E (i.removeNth v j) y)
      α.mdifferentiableAt (fun j => mdifferentiableAt_extend I E (i.removeNth v j)) (v i)
    convert h using 1 <;> simp only [FiberBundle.extend_apply_self]
    rfl
  rw [exteriorDerivative_apply_extend]
  simp_rw [hcov, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
  symm
  apply sub_eq_self.mpr
  cases k with
  | zero => simp
  | succ k =>
    exact alternating_connection_correction_eq_zero (α x) v
      (fun u w => cov (FiberBundle.extend E w) x u) (fun u w => hc w u)

/-- The all-degree covariant formula for the metric exterior derivative. -/
theorem exteriorDerivative_eq_leviCivita {k : ℕ}
    (g : SmoothRiemannianMetric I M) (α : DifferentialForm I M k)
    (x : M) (v : Fin (k + 1) → TangentSpace I x) :
    exteriorDerivative α x v =
      ∑ i : Fin (k + 1), (-1 : ℝ) ^ (i : ℕ) *
        (Geometry.Connection.LeviCivita g).alternating k
          (fun y => α y) x (v i) (i.removeNth v) :=
  exteriorDerivative_eq_covariant_of_torsion_eq_zero
    (Geometry.Connection.LeviCivita g) (Geometry.Connection.LeviCivita_torsion_eq_zero g) α x v

end DifferentialForm
end DifferentialGeometry
