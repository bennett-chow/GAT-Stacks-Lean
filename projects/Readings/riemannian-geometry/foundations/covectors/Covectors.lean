import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
import Mathlib.LinearAlgebra.Dual.Basis
import Mathlib.Tactic.Ring
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# A covector at one point

Companion to Foundations of Riemannian Geometry, “Covectors and pullbacks”
Lean 4.35.0-rc3, Mathlib c55e6e786f49471c72fbddbec5415808896aec1e.
The linear algebra uses arbitrary finite bases. The chart results use an arbitrary
smooth chart around the point. No metric on the manifold is assumed.
-/

noncomputable section
open Module
open scoped ContDiff Manifold Matrix

namespace PointCovectors

section Algebra

variable {V W Z : Type*} [AddCommGroup V] [Module ℝ V]
  [AddCommGroup W] [Module ℝ W] [AddCommGroup Z] [Module ℝ Z]
variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable (b : Basis ι ℝ V) (c : Basis κ ℝ W)

theorem dual_expansion (α : Dual ℝ V) :
    ∑ i, α (b i) • b.dualBasis i = α := by
  simpa only [Basis.dualBasis_repr] using b.dualBasis.sum_repr α

theorem evaluation (α : Dual ℝ V) (v : V) :
    α v = ∑ i, α (b i) * b.repr v i := by
  conv_lhs => rw [← dual_expansion b α]
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, Basis.dualBasis_apply, smul_eq_mul]

theorem pullback_transpose (A : V →ₗ[ℝ] W) :
    LinearMap.toMatrix c.dualBasis b.dualBasis A.dualMap =
      (LinearMap.toMatrix b c A)ᵀ := by
  ext i j
  simp only [LinearMap.toMatrix_apply, Basis.dualBasis_repr, LinearMap.dualMap_apply,
    Basis.dualBasis_apply, Matrix.transpose_apply]

theorem pullback_components (A : V →ₗ[ℝ] W) (β : Dual ℝ W) (i : ι) :
    A.dualMap β (b i) = ∑ j, β (c j) * LinearMap.toMatrix b c A j i := by
  simpa only [LinearMap.dualMap_apply, LinearMap.toMatrix_apply] using
    evaluation c β (A (b i))

theorem pullback_composition (A : V →ₗ[ℝ] W) (B : W →ₗ[ℝ] Z) (γ : Dual ℝ Z) :
    (B.comp A).dualMap γ = A.dualMap (B.dualMap γ) := rfl

theorem pullback_zero_iff (A : V →ₗ[ℝ] W) (β : Dual ℝ W) :
    A.dualMap β = 0 ↔ LinearMap.range A ≤ LinearMap.ker β := by
  constructor
  · rintro h _ ⟨v, rfl⟩
    exact LinearMap.congr_fun h v
  · intro h
    exact LinearMap.ext fun v => h (LinearMap.mem_range_self A v)

/-- Once the zero level and one unit reading are known, every reading is fixed. -/
theorem recover_from_kernel (α β : Dual ℝ V) (u : V) (hu : α u = 1)
    (h : LinearMap.ker α ≤ LinearMap.ker β) : β = β u • α := by
  apply LinearMap.ext
  intro v
  have h₀ : v - α v • u ∈ LinearMap.ker α := by
    rw [LinearMap.mem_ker, map_sub, map_smul, smul_eq_mul, hu, mul_one, sub_self]
  have h₁ := LinearMap.mem_ker.mp (h h₀)
  rw [map_sub, map_smul, smul_eq_mul, sub_eq_zero] at h₁
  rw [LinearMap.smul_apply, smul_eq_mul, mul_comm]
  exact h₁

/-- In the bent grid example, changing the input by (s, -4s) is invisible
to the product reading at the marked point. -/
theorem bent_grid_rates (a b s : ℝ) :
    2 * a + (2 * a + b) = 4 * a + b ∧
    2 * (a + s) + (2 * (a + s) + (b - 4 * s)) = 4 * a + b := by
  constructor <;> ring

end Algebra

/-- The Euclidean model space for an n-dimensional manifold. -/
abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

variable {n k : ℕ} {M N : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]
  [TopologicalSpace N] [ChartedSpace (E k) N]
local notation "I" => 𝓘(ℝ, E n)
local notation "J" => 𝓘(ℝ, E k)

/-- The scalar differential, using the canonical identification of T at f(p) with ℝ.
As with mfderiv, statements about rates require differentiability. -/
def scalarD (f : M → ℝ) (p : M) : Dual ℝ (TangentSpace I p) :=
  (NormedSpace.fromTangentSpace (𝕜 := ℝ) (f p)).toLinearEquiv.toLinearMap.comp
    (mfderiv I 𝓘(ℝ) f p).toLinearMap

theorem scalar_chain (p : M) {F : M → N} {g : N → ℝ}
    (hg : MDifferentiableAt J 𝓘(ℝ) g (F p)) (hF : MDifferentiableAt I J F p) :
    scalarD (g ∘ F) p = (mfderiv I J F p).toLinearMap.dualMap (scalarD g (F p)) := by
  unfold scalarD
  rw [mfderiv_comp p hg hF]
  rfl

section Chart

variable {p : M} {x : OpenPartialHomeomorph M (E n)}
variable (hx : x ∈ IsManifold.maximalAtlas 𝓘(ℝ, E n) ∞ M) (hp : p ∈ x.source)

include hx hp in
theorem chart_rate (L : E n →L[ℝ] ℝ) (v : TangentSpace I p) :
    scalarD (L ∘ x) p v =
      L (NormedSpace.fromTangentSpace (𝕜 := ℝ) (x p) (mfderiv I I x p v)) := by
  have h := (contMDiffAt_of_mem_maximalAtlas hx hp).mdifferentiableAt (by simp)
  unfold scalarD
  rw [mfderiv_comp p L.hasMFDerivAt.mdifferentiableAt h, L.hasMFDerivAt.mfderiv]
  rfl

include hx hp in
theorem coordinate_duality :
    ∃ b : Basis (Fin n) ℝ (TangentSpace I p), ∀ i : Fin n,
      scalarD (fun q => x q i) p = b.dualBasis i := by
  have h1 : x ∈ IsManifold.maximalAtlas I 1 M :=
    IsManifold.maximalAtlas_subset_of_le (by simp) hx
  have hi : (mfderiv I I x p).IsInvertible := isInvertible_mfderiv_extend h1 hp
  obtain ⟨D, hD⟩ := hi
  let A := D.trans (NormedSpace.fromTangentSpace (𝕜 := ℝ) (x p))
  let b := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.map A.symm.toLinearEquiv
  refine ⟨b, fun i => ?_⟩
  apply LinearMap.ext
  intro v
  rw [Basis.dualBasis_apply]
  change scalarD (EuclideanSpace.proj i ∘ x) p v = _
  rw [chart_rate hx hp, ← hD]
  change A v i = ((EuclideanSpace.basisFun (Fin n) ℝ).toBasis.repr (A v)) i
  rfl

include hx hp in
theorem prescribed_rate (α : Dual ℝ (TangentSpace I p)) :
    ∃ f : M → ℝ, ContMDiffOn I 𝓘(ℝ) ∞ f x.source ∧ scalarD f p = α := by
  have h1 : x ∈ IsManifold.maximalAtlas I 1 M :=
    IsManifold.maximalAtlas_subset_of_le (by simp) hx
  have hi : (mfderiv I I x p).IsInvertible := isInvertible_mfderiv_extend h1 hp
  obtain ⟨D, hD⟩ := hi
  let A := D.trans (NormedSpace.fromTangentSpace (𝕜 := ℝ) (x p))
  let L := (α.comp A.symm.toLinearEquiv.toLinearMap).toContinuousLinearMap
  refine ⟨L ∘ x, ?_, ?_⟩
  · intro q hq
    exact (L.contMDiff.contMDiffAt.comp q (contMDiffAt_of_mem_maximalAtlas hx hq)).contMDiffWithinAt
  · apply LinearMap.ext
    intro v
    rw [chart_rate hx hp, ← hD]
    change α (A.symm (A v)) = _
    rw [A.symm_apply_apply]

end Chart
end PointCovectors
