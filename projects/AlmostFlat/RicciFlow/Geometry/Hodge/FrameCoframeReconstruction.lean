/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Hodge.ScalarMultiply
import RicciFlow.Geometry.Hodge.FrameMeanRepresenters
/-!
# Exact reconstruction from ordered orthonormal-frame coefficients

The actual metric coframe wedges reconstruct every smooth form from its ordered
coefficients with the exact reciprocal degree factorial. This is an identity
of smooth sections, including degree zero and degrees above the dimension;
it does not assert independence of the redundant ordered coefficient arrays.

Scalar tests against these coframes recover the individual ordered coefficients.
For a connection making the frame parallel, the covariant derivative of such
a test is exactly its scalar differential tensored with the coframe. All pairings
use the explicit normalized metric; the ambient alternating-map norm is unchanged.
-/

noncomputable section
open Bundle
open scoped Manifold ContDiff BigOperators
namespace DifferentialGeometry.Geometry.Hodge.Frame
open DifferentialForm
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {ι : Type*}

/-- Frame coefficients commute with actual smooth scalar multiplication. -/
theorem formCoefficient_scalarMultiply
    (X : ι → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    {k : ℕ} (f : C^∞⟮I, M; ℝ⟯) (α : DifferentialForm I M k) (v : Fin k → ι) :
    formCoefficient X (scalarMultiply f α) v = f * formCoefficient X α v := by
  ext x
  rfl

variable [FiniteDimensional ℝ E] [Fintype ι] [DecidableEq ι]

/-- Exact all-degree coframe reconstruction, with the ordered-slot factorial. -/
theorem sum_coefficients_coframe (g : SmoothRiemannianMetric I M)
    (X : ι → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hframe : IsLocalFrameOn I E ∞ (fun i x => X i x) Set.univ)
    (horth : ∀ x i j, g.inner x (X i x) (X j x) = if i = j then 1 else 0)
    {k : ℕ} (α : DifferentialForm I M k) :
    (k.factorial : ℝ)⁻¹ • ∑ v : Fin k → ι,
      scalarMultiply (formCoefficient X α v) (coefficientRepresenter g X k v) = α := by
  apply ContMDiffSection.ext
  intro x
  let L : DifferentialForm I M k →ₗ[ℝ] TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ :=
    { toFun α := α x
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  change L ((k.factorial : ℝ)⁻¹ • ∑ v : Fin k → ι,
    scalarMultiply (formCoefficient X α v) (coefficientRepresenter g X k v)) = α x
  rw [map_smul, map_sum]
  change (k.factorial : ℝ)⁻¹ • ∑ v : Fin k → ι,
    formCoefficient X α v x • coefficientRepresenter g X k v x = α x
  let A := (k.factorial : ℝ)⁻¹ • ∑ v : Fin k → ι,
    formCoefficient X α v x • coefficientRepresenter g X k v x
  let b := hframe.toBasisAt (x := x) (Set.mem_univ x)
  have hb (j : ι) : b j = X j x := IsLocalFrameOn.toBasisAt_coe ..
  have hbo : ∀ i j, g.inner x (b i) (b j) = if i = j then 1 else 0 := by
    simpa only [hb] using horth x
  have hp (z : TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ) :
      (normalizedMetric g k).inner x A z = (normalizedMetric g k).inner x (α x) z := by
    simp only [A, map_smul, map_sum, _root_.sum_apply, _root_.smul_apply, smul_eq_mul,
      normalizedMetric_inner_coefficientRepresenter g X hframe horth]
    rw [normalizedMetric_inner_eq_sum g k x b hbo]
    simp only [hb, formCoefficient_apply]
  change A = α x
  apply sub_eq_zero.mp
  by_contra hn
  have hz : (normalizedMetric g k).inner x (A - α x) (A - α x) = 0 := by
    rw [map_sub ((normalizedMetric g k).inner x), _root_.sub_apply, hp, sub_self]
  exact ((normalizedMetric g k).pos x (A - α x) hn).ne' hz

omit [Fintype ι] in
/-- A scalar coframe test extracts the actual ordered coefficient in the metric pairing. -/
theorem normalizedMetric_inner_scalarMultiply_coefficientRepresenter [Finite ι]
    (g : SmoothRiemannianMetric I M)
    (X : ι → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hframe : IsLocalFrameOn I E ∞ (fun i x => X i x) Set.univ)
    (horth : ∀ x i j, g.inner x (X i x) (X j x) = if i = j then 1 else 0)
    (k : ℕ) (v : Fin k → ι) (f : C^∞⟮I, M; ℝ⟯) (x : M)
    (a : TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ) :
    (normalizedMetric g k).inner x (scalarMultiply f (coefficientRepresenter g X k v) x) a =
      f x * a (fun i => X (v i) x) := by
  rw [scalarMultiply_apply, map_smul, _root_.smul_apply, smul_eq_mul,
    normalizedMetric_inner_coefficientRepresenter g X hframe horth]

variable [T2Space M]
omit [Fintype ι] in
/-- A scalar multiple of a parallel coframe has exactly its scalar first derivative. -/
theorem alternating_scalarMultiply_coefficientRepresenter
    (g : SmoothRiemannianMetric I M)
    (D : CovariantDerivative I E (TangentSpace I))
    (X : ι → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hframe : IsLocalFrameOn I E ∞ (fun i x => X i x) Set.univ)
    (horth : ∀ x i j, g.inner x (X i x) (X j x) = if i = j then 1 else 0)
    (hD : ∀ i x, D (X i) x = 0) (k : ℕ) (v : Fin k → ι)
    (f : C^∞⟮I, M; ℝ⟯) (x : M) :
    D.alternating k (scalarMultiply f (coefficientRepresenter g X k v)) x =
      (mvfderiv I f x).smulRight (coefficientRepresenter g X k v x) := by
  rw [alternating_scalarMultiply,
    alternating_coefficientRepresenter_eq_zero g D X hframe horth hD]
  ext Y w
  change f x * 0 + _ = _
  simp only [mul_zero, zero_add]
  rfl
end DifferentialGeometry.Geometry.Hodge.Frame
