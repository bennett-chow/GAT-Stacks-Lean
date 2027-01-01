/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Hodge.Pairing
import RicciFlow.Geometry.Hodge.ExteriorDerivative

/-!
# The normalized metric on actual differential forms

The supplied smooth Riemannian metric induces a positive smooth metric on every
differential-form bundle with the ordinary exterior-power normalization. The
local metric-induced tangent norm preserves the tangent topology; the existing
continuous-alternating-map operator norm is not redefined.

We prove its coefficient formula, scalar degree-zero value, smoothness of the
pairing, covariant Leibniz rule, and the all-degree exterior-derivative pairing.
The contraction pairing is an actual smooth cotangent section, ready for the
metric-sharp and divergence operations. No integral adjoint identity is asserted
by this module.
-/

noncomputable section
open Bundle
open scoped Manifold ContDiff Bundle

namespace DifferentialGeometry.DifferentialForm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- The positive smooth exterior-normalized form metric induced by `g`. -/
def normalizedMetric (g : SmoothRiemannianMetric I M) (k : ℕ) :
    ContMDiffRiemannianMetric I ∞ (E [⋀^Fin k]→L[ℝ] ℝ)
      (Bundle.continuousAlternatingMap ℝ (Fin k) E (TangentSpace I) ℝ
        (Bundle.Trivial M ℝ)) := by
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  let : ∀ x : M, NormedAddCommGroup (TangentSpace I x) := fun x =>
    instNormedAddCommGroupOfRiemannianBundleOfIsTopologicalAddGroupOfContinuousConstSMulReal x
  let : ∀ x : M, InnerProductSpace ℝ (TangentSpace I x) := fun x =>
    Bundle.instInnerProductSpaceReal x
  exact normalizedAlternatingContMDiffRiemannianMetric (IB := I) (n := ∞)
    (F := E) (TangentSpace I) k

/-- Exact identification with the exterior-power metric induced by the supplied `g`. -/
theorem normalizedMetric_inner_exterior (g : SmoothRiemannianMetric I M) (k : ℕ) (x : M)
    (a b : TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ) :
    letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
    letI : ∀ x : M, NormedAddCommGroup (TangentSpace I x) := fun x =>
      instNormedAddCommGroupOfRiemannianBundleOfIsTopologicalAddGroupOfContinuousConstSMulReal x
    letI : ∀ x : M, InnerProductSpace ℝ (TangentSpace I x) := fun x =>
      Bundle.instInnerProductSpaceReal x
    letI : FiniteDimensional ℝ (TangentSpace I x) := VectorBundle.finiteDimensional ℝ E _ x
    (normalizedMetric g k).inner x a b =
      inner ℝ ((exteriorPower.musicalEquiv k).symm a) ((exteriorPower.musicalEquiv k).symm b) := by
  rfl


/-- The normalized ordered-coefficient formula in any basis orthonormal for `g`. -/
theorem normalizedMetric_inner_eq_sum (g : SmoothRiemannianMetric I M) (k : ℕ) (x : M)
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (e : Module.Basis ι ℝ (TangentSpace I x))
    (he : ∀ i j, g.inner x (e i) (e j) = if i = j then 1 else 0)
    (a b : TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ) :
    (normalizedMetric g k).inner x a b =
      (k.factorial : ℝ)⁻¹ * ∑ j : Fin k → ι, a (fun i => e (j i)) * b (fun i => e (j i)) := by
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  let : ∀ x : M, NormedAddCommGroup (TangentSpace I x) := fun x =>
    instNormedAddCommGroupOfRiemannianBundleOfIsTopologicalAddGroupOfContinuousConstSMulReal x
  let : ∀ x : M, InnerProductSpace ℝ (TangentSpace I x) := fun x =>
    Bundle.instInnerProductSpaceReal x
  have ho : Orthonormal ℝ e := orthonormal_iff_ite.mpr he
  exact (normalizedAlternatingRiemannianMetric_inner_eq_sum (TangentSpace I) k x
    (e.toOrthonormalBasis ho) a b).trans (by simp)

/-- Pairing with insertion in the second form, as an actual smooth cotangent section. -/
def contractionPairing (g : SmoothRiemannianMetric I M) {k : ℕ}
    (α : DifferentialForm I M k) (β : DifferentialForm I M (k + 1)) :
    Cₛ^∞⟮I; E →L[ℝ] ℝ, (fun x : M => TangentSpace I x →L[ℝ] ℝ)⟯ where
  toFun x := ((normalizedMetric g k).inner x (α x)).comp (β x).curryLeft
  contMDiff_toFun := by
    have hm := ((normalizedMetric g k).contMDiff.clm_bundle_apply α.contMDiff_toFun)
    have hb := ContinuousAlternatingMap.contMDiffOn_curryLeft
      (W := Set.univ) (form := fun x => β x) β.contMDiff_toFun.contMDiffOn
    exact hm.clm_bundle_comp (contMDiffOn_univ.mp hb)


@[simp]
theorem contractionPairing_apply (g : SmoothRiemannianMetric I M) {k : ℕ}
    (α : DifferentialForm I M k) (β : DifferentialForm I M (k + 1)) (x : M)
    (v : TangentSpace I x) : contractionPairing g α β x v =
      (normalizedMetric g k).inner x (α x) ((β x).curryLeft v) := rfl

/-- The actual exterior derivative pairs with first-slot contraction, with no extra factor. -/
theorem normalizedMetric_inner_exteriorDerivative [BoundarylessManifold I M] [T2Space M]
    (g : SmoothRiemannianMetric I M) {k : ℕ}
    (α : DifferentialForm I M k) (β : DifferentialForm I M (k + 1)) (x : M)
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (e : Module.Basis ι ℝ (TangentSpace I x))
    (he : ∀ i j, g.inner x (e i) (e j) = if i = j then 1 else 0) :
    (normalizedMetric g (k + 1)).inner x (exteriorDerivative α x) (β x) =
      ∑ i, (normalizedMetric g k).inner x
        ((Geometry.Connection.leviCivitaConnectionOfMetric g).alternating k α x (e i))
        ((β x).curryLeft (e i)) := by
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  let : ∀ x : M, NormedAddCommGroup (TangentSpace I x) := fun x =>
    instNormedAddCommGroupOfRiemannianBundleOfIsTopologicalAddGroupOfContinuousConstSMulReal x
  let : ∀ x : M, InnerProductSpace ℝ (TangentSpace I x) := fun x =>
    Bundle.instInnerProductSpaceReal x
  have ho : Orthonormal ℝ e := orthonormal_iff_ite.mpr he
  rw [exteriorDerivative_eq_uncurryFin_leviCivita g α x]
  exact (normalizedAlternatingRiemannianMetric_inner_uncurryFin (TangentSpace I) k x
    (e.toOrthonormalBasis ho) _ (β x)).trans (by
      simp only [Module.Basis.coe_toOrthonormalBasis]
      rfl)

/-- The normalized form metric is compatible with the induced alternating connection. -/
theorem normalizedMetric_mvfderiv_inner [T2Space M]
    (g : SmoothRiemannianMetric I M)
    (cov : CovariantDerivative I E (TangentSpace I))
    (hcov : Geometry.Connection.IsMetricCompatible cov g) {k : ℕ}
    (α β : DifferentialForm I M k) (x : M) (v : TangentSpace I x) :
    mfderiv I 𝓘(ℝ, ℝ)
        (fun y => (normalizedMetric g k).inner y (α y) (β y)) x v =
      (normalizedMetric g k).inner x (cov.alternating k α x v) (β x) +
        (normalizedMetric g k).inner x (α x) (cov.alternating k β x v) := by
  -- Preserve the ambient construction before introducing the metric norm.
  -- The induced connections need not be definitionally equal for the two norms.
  let D := cov.alternating k
  have hDold (η : DifferentialForm I M k)
      (Z : Fin k → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
      D η x v (fun i => Z i x) =
        mvfderiv I (fun y => η y (fun i => Z i y)) x v -
          ∑ i, η x (Function.update (fun j => Z j x) i (cov (Z i) x v)) :=
    CovariantDerivative.alternating_apply_of_mdifferentiableAt cov k
      (fun i y => Z i y) η.mdifferentiableAt (fun i => (Z i).mdifferentiableAt) v
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  let tn : ∀ x : M, NormedAddCommGroup (TangentSpace I x) := fun x =>
    instNormedAddCommGroupOfRiemannianBundleOfIsTopologicalAddGroupOfContinuousConstSMulReal x
  let ti : ∀ x : M, InnerProductSpace ℝ (TangentSpace I x) := fun x =>
    Bundle.instInnerProductSpaceReal x
  have hmetric : @CovariantDerivative.IsMetricCompatible E _ _ H _ I M _ _ E _ _
      (TangentSpace I) _ tn ti _ cov _ _ _ _ := by
    apply (@CovariantDerivative.isMetricCompatible_iff E _ _ H _ I M _ _ E _ _
      (TangentSpace I) _ tn ti _ cov _ _ _ _ _).mpr
    intro y X a b _ ha hb
    exact hcov.apply ha hb (X y)
  let Dg := @CovariantDerivative.alternating E _ _ _ H _ I M _ _ _ _ E _ _ _
    (TangentSpace I) _ tn (fun x => (ti x).toNormedSpace) _ _ _ cov k
  -- Their defining evaluation formulas prove equality on smooth forms.
  have hD (η : DifferentialForm I M k) : Dg η x v = D η x v := by
    classical
    ext u
    choose Z hZ using fun i : Fin k => ContMDiffSection.exists_eq_at
      (I := I) (F := E) (V := TangentSpace I) (n := (⊤ : ℕ∞)) x (u i)
    have hg := @CovariantDerivative.alternating_apply_of_mdifferentiableAt
      E _ _ _ H _ I M _ _ _ _ E _ _ _ (TangentSpace I) _ tn
      (fun x => (ti x).toNormedSpace) _ _ _ cov k η (fun i y => Z i y) x
      η.mdifferentiableAt (fun i => (Z i).mdifferentiableAt) v
    have ho := hDold η Z
    simp only [hZ] at hg ho
    exact hg.trans ho.symm
  have h := hmetric.normalizedAlternating_mvfderiv_inner k
    α.mdifferentiableAt β.mdifferentiableAt v
  have hr : (normalizedMetric g k).inner x (Dg α x v) (β x) +
      (normalizedMetric g k).inner x (α x) (Dg β x v) =
      (normalizedMetric g k).inner x (D α x v) (β x) +
        (normalizedMetric g k).inner x (α x) (D β x v) := by
    rw [hD α, hD β]
  exact h.trans hr


/-- Pairing two smooth forms gives a smooth scalar function. -/
theorem contMDiff_normalizedMetric_inner (g : SmoothRiemannianMetric I M) {k : ℕ}
    (α β : DifferentialForm I M k) :
    ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun x => (normalizedMetric g k).inner x (α x) (β x)) := by
  have h := ((normalizedMetric g k).contMDiff.clm_bundle_apply α.contMDiff_toFun).clm_bundle_apply
    β.contMDiff_toFun
  intro x
  have hx := h x
  simp only [contMDiffAt_totalSpace] at hx
  exact hx.2

/-- At degree zero the form pairing is ordinary multiplication. -/
theorem normalizedMetric_inner_zero (g : SmoothRiemannianMetric I M) (x : M)
    (a b : TangentSpace I x [⋀^Fin 0]→L[ℝ] ℝ) :
    (normalizedMetric g 0).inner x a b = a 0 * b 0 := by
  classical
  obtain ⟨e, he⟩ := Tensor0SBundle.exists_orthonormal_basis g x
  rw [normalizedMetric_inner_eq_sum g 0 x e he]
  simp only [Nat.factorial_zero, Nat.cast_one, inv_one, Finset.univ_unique,
    Finset.sum_singleton, one_mul, Matrix.zero_empty]
  congr 2 <;> exact Subsingleton.elim _ _

end DifferentialGeometry.DifferentialForm
