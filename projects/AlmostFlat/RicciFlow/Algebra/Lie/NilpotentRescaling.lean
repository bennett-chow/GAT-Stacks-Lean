/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Algebra.Lie.FilteredNorm
import RicciFlow.Analysis.InnerProductSpace.OrthogonalFiltration
import RicciFlow.Algebra.Representation.InvariantInnerProduct

/-! # Invariant small-bracket inner products on nilpotent Lie algebras

For a finite group acting on a finite-dimensional real nilpotent Lie algebra by
bracket-preserving linear maps, construct invariant positive inner products in
which the bracket is arbitrarily small. The quadratic forms remain bounded above
by one fixed averaged inner product.

The proof uses genuine orthogonal differences of the lower central series. It
does not assume that the Lie algebra is graded, or that the group permutes a
chosen basis. Scalar rescaling on each invariant orthogonal difference commutes
with the group action. The lower central series starts at degree zero.

Inner-product cores are explicit data: the theorem never changes an ambient
normed-space instance or assumes that an already specified norm is compatible.
-/

noncomputable section
open Module
namespace OrthonormalBasis
variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Rescaling an orthonormal basis by degree preserves any linear isometry
whose matrix is block diagonal with respect to those degrees. -/
theorem filteredRescale_inner_map (b : OrthonormalBasis ι ℝ E) (d : ι → ℕ)
    (δ : ℝ) (hδ : δ ≠ 0) (f : E ≃ₗᵢ[ℝ] E)
    (hf : ∀ i j, d j ≠ d i → b.repr (f (b i)) j = 0) (x y : E) :
    (b.toBasis.filteredRescale d δ hδ).euclideanInnerProductCore.inner (f x) (f y) =
      (b.toBasis.filteredRescale d δ hδ).euclideanInnerProductCore.inner x y := by
  classical
  let T : E →ₗ[ℝ] E := b.toBasis.constr ℝ (fun i => δ ^ d i • b i)
  have hT (v : E) (i : ι) : b.repr (T v) i = δ ^ d i * b.repr v i := by
    simp [T, Basis.constr_apply_fintype, map_sum, map_smul,
      OrthonormalBasis.repr_self, Pi.single_apply, mul_comm]
  have hTf (i : ι) : T (f (b i)) = δ ^ d i • f (b i) := by
    apply b.repr.injective
    ext j
    rw [hT, map_smul]
    change δ ^ d j * b.repr (f (b i)) j = δ ^ d i * b.repr (f (b i)) j
    by_cases h : d j = d i
    · rw [h]
    · rw [hf i j h, mul_zero, mul_zero]
  have hc : T.comp f.toLinearEquiv.toLinearMap = f.toLinearEquiv.toLinearMap.comp T := by
    apply b.toBasis.ext
    intro i
    simpa [T, LinearMap.comp_apply] using hTf i
  have heq (v w : E) :
      (b.toBasis.filteredRescale d δ hδ).euclideanInnerProductCore.inner v w =
        inner ℝ (T v) (T w) := by
    rw [← b.repr.inner_map_map]
    change _ = ∑ i, b.repr (T w) i * b.repr (T v) i
    rw [Basis.filteredRescale_inner]
    apply Finset.sum_congr rfl
    intro i hi
    rw [hT, hT, b.coe_toBasis_repr_apply, b.coe_toBasis_repr_apply]
    ring
  rw [heq, heq]
  have hc' (v : E) : T (f v) = f (T v) := LinearMap.congr_fun hc v
  rw [hc', hc', f.inner_map_map]

/-- An isometry preserving a descending filtration also preserves the weighted
inner product formed from a basis of its orthogonal differences. -/
theorem filteredRescale_inner_map_of_filtration
    (b : OrthonormalBasis ι ℝ E) (d : ι → ℕ)
    (C : ℕ → Submodule ℝ E) (hC : Antitone C)
    (hb : ∀ i, b i ∈ C (d i) ∧ b i ∈ (C (d i + 1))ᗮ)
    (δ : ℝ) (hδ : δ ≠ 0) (f : E ≃ₗᵢ[ℝ] E)
    (hf : ∀ n, (C n).map f.toLinearEquiv.toLinearMap = C n) (x y : E) :
    (b.toBasis.filteredRescale d δ hδ).euclideanInnerProductCore.inner (f x) (f y) =
      (b.toBasis.filteredRescale d δ hδ).euclideanInnerProductCore.inner x y := by
  apply b.filteredRescale_inner_map d δ hδ f _ x y
  intro i j hij
  rw [b.repr_apply_apply]
  have hfi : f (b i) ∈ C (d i) := by
    rw [← hf (d i)]
    exact Submodule.mem_map_of_mem (hb i).1
  have hfo : f (b i) ∈ (C (d i + 1))ᗮ := by
    rw [← hf (d i + 1), ← Submodule.map_orthogonal_equiv]
    exact Submodule.mem_map_of_mem (hb i).2
  rcases lt_or_gt_of_ne hij with h | h
  · exact Submodule.inner_left_of_mem_orthogonal
      (hC (by omega : d j + 1 ≤ d i) hfi) (hb j).2
  · exact Submodule.inner_right_of_mem_orthogonal
      (hC (by omega : d i + 1 ≤ d j) (hb j).1) hfo
end OrthonormalBasis

namespace Representation
variable {G L : Type*} [Group G] [LieRing L] [LieAlgebra ℝ L]

/-- A bracket-preserving group representation preserves every term of the lower
central series, expressed as an equality of ordinary linear submodule images. -/
theorem map_lowerCentralSeries (ρ : Representation ℝ G L)
    (hρ : ∀ g x y, ρ g ⁅x, y⁆ = ⁅ρ g x, ρ g y⁆) (g : G) (n : ℕ) :
    (LieModule.lowerCentralSeries ℝ L L n).toSubmodule.map (ρ g) =
      (LieModule.lowerCentralSeries ℝ L L n).toSubmodule := by
  let f : L →ₗ⁅ℝ⁆ L := { ρ g with map_lie' := fun {x y} => hρ g x y }
  have hs : Function.Surjective f := (ρ.apply_bijective g).surjective
  change (LieModule.lowerCentralSeries ℝ L L n).toSubmodule.map f.toLinearMap = _
  rw [← LieIdeal.coe_map_of_surjective hs,
    LieIdeal.lowerCentralSeries_map_eq n hs]

variable [Fintype G] [FiniteDimensional ℝ L] [LieRing.IsNilpotent L]

/-- A finite-dimensional nilpotent Lie algebra admits invariant inner products
with bracket bound `δ * K`, where `K` is independent of `δ`. Each constructed
quadratic form is bounded above by the fixed averaged starting inner product.
The square roots are exactly the norms induced by the respective cores. -/
theorem exists_invariant_innerProductCore_small_lie
    (ρ : Representation ℝ G L) (c : InnerProductSpace.Core ℝ L)
    (hρ : ∀ g x y, ρ g ⁅x, y⁆ = ⁅ρ g x, ρ g y⁆) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
      ∃ cδ : InnerProductSpace.Core ℝ L,
        (∀ g x y, cδ.inner (ρ g x) (ρ g y) = cδ.inner x y) ∧
        (∀ x, cδ.inner x x ≤ (ρ.averageInnerProductCore c).inner x x) ∧
        (∀ x y, Real.sqrt (cδ.inner ⁅x, y⁆ ⁅x, y⁆) ≤
          δ * K * Real.sqrt (cδ.inner x x) * Real.sqrt (cδ.inner y y)) := by
  let a := ρ.averageInnerProductCore c
  let _ := a.toNormedAddCommGroup
  let _ := InnerProductSpace.ofCore (inferInstance : PreInnerProductSpace.Core ℝ L)
  let C (n : ℕ) := (LieModule.lowerCentralSeries ℝ L L n).toSubmodule
  have hC : Antitone C := fun i j hij => LieModule.antitone_lowerCentralSeries ℝ L L hij
  obtain ⟨r, hr⟩ := LieModule.IsNilpotent.nilpotent ℝ L L
  obtain ⟨b, d, hb⟩ := Submodule.exists_orthonormalBasis_antitone C hC (r := r)
    (by simp [C]) (by simp [C, hr])
  have hmem (i) : b.toBasis i ∈ LieModule.lowerCentralSeries ℝ L L (d i) := (hb i).2.1
  have hvanish (i) (v : L) (hv : v ∈ LieModule.lowerCentralSeries ℝ L L (d i + 1)) :
      b.toBasis.repr v i = 0 := by
    rw [b.coe_toBasis_repr_apply, b.repr_apply_apply]
    exact Submodule.inner_left_of_mem_orthogonal hv (hb i).2.2
  have hinner (x y : L) : b.toBasis.euclideanInnerProductCore.inner x y = a.inner x y := by
    change inner ℝ (b.repr x) (b.repr y) = inner ℝ x y
    exact b.repr.inner_map_map x y
  refine ⟨b.toBasis.bracketCoeffSum, b.toBasis.bracketCoeffSum_nonneg, ?_⟩
  intro δ hδ hδ1
  refine ⟨(b.toBasis.filteredRescale d δ hδ.ne').euclideanInnerProductCore, ?_, ?_, ?_⟩
  · intro g x y
    let u : L ≃ₗᵢ[ℝ] L :=
      (LinearEquiv.ofBijective (ρ g) (ρ.apply_bijective g)).isometryOfInner
        (ρ.averageInnerProductCore_invariant c g)
    exact b.filteredRescale_inner_map_of_filtration d C hC (fun i => (hb i).2)
      δ hδ.ne' u (fun n => ρ.map_lowerCentralSeries hρ g n) x y
  · intro x
    exact (b.toBasis.filteredRescale_inner_self_le d δ hδ hδ1 x).trans_eq (hinner x x)
  · intro x y
    simpa only [Basis.euclideanNorm_eq_sqrt_inner] using
      b.toBasis.euclideanNorm_filteredRescale_lie_le_of_lowerCentralSeries
        d hmem hvanish δ hδ hδ1 x y

/-- The invariant bracket operator bound can be made smaller than any prescribed
positive number while retaining a uniform upper bound on the quadratic forms. -/
theorem exists_invariant_innerProductCore_lie_le
    (ρ : Representation ℝ G L) (c : InnerProductSpace.Core ℝ L)
    (hρ : ∀ g x y, ρ g ⁅x, y⁆ = ⁅ρ g x, ρ g y⁆) {ε : ℝ} (hε : 0 < ε) :
    ∃ cε : InnerProductSpace.Core ℝ L,
      (∀ g x y, cε.inner (ρ g x) (ρ g y) = cε.inner x y) ∧
      (∀ x, cε.inner x x ≤ (ρ.averageInnerProductCore c).inner x x) ∧
      (∀ x y, Real.sqrt (cε.inner ⁅x, y⁆ ⁅x, y⁆) ≤
        ε * Real.sqrt (cε.inner x x) * Real.sqrt (cε.inner y y)) := by
  obtain ⟨K, hK, h⟩ := ρ.exists_invariant_innerProductCore_small_lie c hρ
  let δ := min 1 (ε / (K + 1))
  have hK1 : 0 < K + 1 := by positivity
  have hδ : 0 < δ := lt_min zero_lt_one (div_pos hε hK1)
  have hδK : δ * K ≤ ε := calc
    δ * K ≤ δ * (K + 1) :=
      mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) hδ.le
    _ ≤ (ε / (K + 1)) * (K + 1) :=
      mul_le_mul_of_nonneg_right (min_le_right _ _) hK1.le
    _ = ε := div_mul_cancel₀ ε hK1.ne'
  obtain ⟨cε, hinv, hbound, hlie⟩ := h δ hδ (min_le_left _ _)
  refine ⟨cε, hinv, hbound, fun x y => (hlie x y).trans ?_⟩
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hδK (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
end Representation
