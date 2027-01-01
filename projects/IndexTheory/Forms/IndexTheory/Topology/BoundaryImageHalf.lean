import IndexTheory.Topology.LefschetzDualityPerfect
import IndexTheory.DeRham.SSetRelativeCohomologySequence
import IndexTheory.Topology.SingularRelativeFiniteDimension

/-!
# The image of `H*(K) → H*(∂K)` is half of `H*(∂K)` (topological half of `h_∞`)

For a compact oriented four-manifold `K` with boundary `Y = ∂K` and `i_k : Hᵏ(K; ℝ) → Hᵏ(Y; ℝ)`:

* `finrank_range_eq_of_adjoint`: linear algebra; two maps adjoint to each other under a perfect
  pairing and a pairing with zero right radical have the same rank.
* `ssetLefschetzPairing_toAbsolute_comm`: `⟨x ⌣ j y, c⟩ = (-1)^{pq} ⟨y ⌣ j x, c⟩` for relative
  classes `x, y` (`j` = relative-to-absolute), by graded commutativity.
* `finrank_boundaryCohomology_eq` (main): `b_k(Y) = rank i_k + rank i_{3-k}`; it uses the long exact
  sequence of `(K, Y)`, the perfect Lefschetz pairing and `rank j_p = rank j_{4-p}`.
* `finrank_boundaryCohomology_symm`: `b_k(Y) = b_{3-k}(Y)`;
  `sum_finrank_range_restrict`: `Σ_{k ≤ 3} rank i_k = b₀(Y) + b₂(Y)`.
-/

noncomputable section

open CategoryTheory
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.SingularPair
open scoped Manifold ContDiff

namespace IndexTheory

section AdjointRank

variable {A B A' B' : Type*} [AddCommGroup A] [Module ℝ A] [AddCommGroup B] [Module ℝ B]
  [AddCommGroup A'] [Module ℝ A'] [AddCommGroup B'] [Module ℝ B']
  [FiniteDimensional ℝ A] [FiniteDimensional ℝ B] [FiniteDimensional ℝ A'] [FiniteDimensional ℝ B']

omit [FiniteDimensional ℝ A] [FiniteDimensional ℝ B] in
/-- **Adjoint maps have equal rank.** If `L(x, j' y) = ε L'(y, j x)` with `ε ≠ 0`, `L` has zero
right radical and `L'` is perfect, then `rank j' = rank j`. -/
theorem finrank_range_eq_of_adjoint (L : A →ₗ[ℝ] B →ₗ[ℝ] ℝ) (L' : A' →ₗ[ℝ] B' →ₗ[ℝ] ℝ)
    (hL : LinearMap.ker L.flip = ⊥) (hL₁ : LinearMap.ker L' = ⊥)
    (hL₂ : LinearMap.ker L'.flip = ⊥) (j : A →ₗ[ℝ] B') (j' : A' →ₗ[ℝ] B) {ε : ℝ} (hε : ε ≠ 0)
    (h : ∀ x y, L x (j' y) = ε * L' y (j x)) :
    Module.finrank ℝ (LinearMap.range j') = Module.finrank ℝ (LinearMap.range j) := by
  have hΦ : Function.Injective L.flip := LinearMap.ker_eq_bot.mp hL
  have h1 : Module.finrank ℝ A' ≤ Module.finrank ℝ B' := by
    have := LinearMap.finrank_le_finrank_of_injective (LinearMap.ker_eq_bot.mp hL₁)
    rwa [Subspace.dual_finrank_eq] at this
  have h2 : Module.finrank ℝ B' ≤ Module.finrank ℝ A' := by
    have := LinearMap.finrank_le_finrank_of_injective (LinearMap.ker_eq_bot.mp hL₂)
    rwa [Subspace.dual_finrank_eq] at this
  have hsurj : Function.Surjective L' := by
    refine (LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).mp
      (LinearMap.ker_eq_bot.mp hL₁)
    rw [Subspace.dual_finrank_eq]
    omega
  have hcomp : L.flip ∘ₗ j' = ε • (j.dualMap ∘ₗ L') := by
    ext y x
    simp only [LinearMap.comp_apply, LinearMap.flip_apply, LinearMap.smul_apply,
      LinearMap.dualMap_apply, smul_eq_mul]
    exact h x y
  have e1 : Module.finrank ℝ (LinearMap.range j') =
      Module.finrank ℝ (LinearMap.range (L.flip ∘ₗ j')) := by
    rw [LinearMap.range_comp]
    exact LinearEquiv.finrank_eq (Submodule.equivMapOfInjective _ hΦ _)
  rw [e1, hcomp, LinearMap.range_smul _ _ hε,
    LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.mpr hsurj),
    LinearMap.finrank_range_dualMap_eq_finrank_range]

/-- A perfect pairing between finite-dimensional spaces forces equal dimensions. -/
theorem finrank_eq_of_perfect (L : A →ₗ[ℝ] B →ₗ[ℝ] ℝ) (hL₁ : LinearMap.ker L = ⊥)
    (hL₂ : LinearMap.ker L.flip = ⊥) : Module.finrank ℝ A = Module.finrank ℝ B := by
  have h1 := LinearMap.finrank_le_finrank_of_injective (LinearMap.ker_eq_bot.mp hL₁)
  have h2 := LinearMap.finrank_le_finrank_of_injective (LinearMap.ker_eq_bot.mp hL₂)
  rw [Subspace.dual_finrank_eq] at h1 h2
  omega

end AdjointRank

namespace DeRham

/-- **Graded symmetry of the Lefschetz pairing on relative classes**:
`⟨x ⌣ j y, c⟩ = (-1)^{pq} ⟨y ⌣ j x, c⟩` for `x ∈ Hᵖ(T, A)`, `y ∈ Hᑫ(T, A)`. -/
theorem ssetLefschetzPairing_toAbsolute_comm {T : Type} [TopologicalSpace T] (A : Set T)
    (p q N : ℕ) (hN : p + q = N) (hN' : q + p = N)
    (c : (pair (TopCat.of T) A).homology (C := ModuleCat.{0} ℝ) (ModuleCat.of ℝ (ULift.{0} ℝ)) N)
    (x : ssetRelativeCohomology (pair (TopCat.of T) A) p)
    (y : ssetRelativeCohomology (pair (TopCat.of T) A) q) :
    ssetLefschetzPairing (pair (TopCat.of T) A) p q N hN c x
        (ssetRelativeToAbsoluteCohomology _ q y) =
      (-1 : ℝ) ^ (p * q) * ssetLefschetzPairing (pair (TopCat.of T) A) q p N hN' c y
        (ssetRelativeToAbsoluteCohomology _ p x) := by
  obtain ⟨α, rfl⟩ := ssetRelativeCocycleClass_surjective _ p x
  obtain ⟨β, rfl⟩ := ssetRelativeCocycleClass_surjective _ q y
  rw [ssetLefschetzPairing_apply, ssetLefschetzPairing_apply,
    ssetRelativeToAbsoluteCohomology_class, ssetRelativeToAbsoluteCohomology_class,
    ssetRelativeCohomologyCup_comm A p q N hN hN' α, ssetRelativeCohomologyCup_class, map_smul,
    LinearMap.smul_apply, smul_eq_mul]
  rfl

end DeRham

section BoundaryHalf

open DeRham

variable {K : Type} [TopologicalSpace K] [ChartedSpace (EuclideanHalfSpace 4) K]
  [IsManifold (𝓡∂ 4) ∞ K] [T2Space K] [CompactSpace K]

/-- `Hᵐ(K; ℝ)` is finite-dimensional for `m ≤ 4` (Lefschetz duality). -/
theorem finiteDimensional_ssetCohomology_le_four (o : ManifoldOrientation (𝓡∂ 4) K 4) (m : ℕ)
    (hm : m ≤ 4) : FiniteDimensional ℝ (ssetCohomology (pair (TopCat.of K) ((𝓡∂ 4).boundary K)).right m) := by
  obtain ⟨-, h2⟩ := ssetLefschetzPairing_realRelativeFundamentalClass_radicals_eq_bot_of_add_eq
    (n := 3) (M := K) o (by norm_num) (4 - m) m (by omega)
  have := DifferentialGeometry.Homology.finiteDimensional_singularRelativeCohomology_boundary
    (n := 4) (M := K) (4 - m)
  exact FiniteDimensional.of_injective _ (LinearMap.ker_eq_bot.mp h2)

/-- `Hᵏ(∂K; ℝ)` is finite-dimensional for `k ≤ 3` (long exact sequence). -/
theorem finiteDimensional_boundaryCohomology (o : ManifoldOrientation (𝓡∂ 4) K 4) (k : ℕ)
    (hk : k ≤ 3) : FiniteDimensional ℝ (ssetCohomology (pair (TopCat.of K) ((𝓡∂ 4).boundary K)).left k) := by
  have : FiniteDimensional ℝ (ssetCohomology ((𝟭 SSet).obj (pair (TopCat.of K) ((𝓡∂ 4).boundary K)).right) k) :=
    finiteDimensional_ssetCohomology_le_four o k (by omega)
  have := DifferentialGeometry.Homology.finiteDimensional_singularRelativeCohomology_boundary
    (n := 4) (M := K) (k + 1)
  have hex := ssetRelativeCohomology_exact_subspace (pair (TopCat.of K) ((𝓡∂ 4).boundary K)) k
  refine Module.Finite.of_exact (f := ssetCohomologyPullback (pair (TopCat.of K) ((𝓡∂ 4).boundary K)).hom k)
    (g := (ssetRelativeCohomologyConnecting (pair (TopCat.of K) ((𝓡∂ 4).boundary K)) k).rangeRestrict) ?_
    (LinearMap.surjective_rangeRestrict _)
  intro y
  rw [← hex y]
  exact ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩

/-- **The image of `H*(K) → H*(∂K)` is Lagrangian (dimension count).** For `k + l = 3`,
`b_k(∂K) = rank(Hᵏ(K) → Hᵏ(∂K)) + rank(Hˡ(K) → Hˡ(∂K))`. -/
theorem finrank_boundaryCohomology_eq (o : ManifoldOrientation (𝓡∂ 4) K 4) (k l : ℕ)
    (hkl : k + l = 3) :
    Module.finrank ℝ (ssetCohomology (pair (TopCat.of K) ((𝓡∂ 4).boundary K)).left k) =
      Module.finrank ℝ (LinearMap.range (ssetCohomologyPullback (pair (TopCat.of K) ((𝓡∂ 4).boundary K)).hom k)) +
        Module.finrank ℝ (LinearMap.range (ssetCohomologyPullback (pair (TopCat.of K) ((𝓡∂ 4).boundary K)).hom l)) := by
  have fK : ∀ m, m ≤ 4 → FiniteDimensional ℝ (ssetCohomology (pair (TopCat.of K) ((𝓡∂ 4).boundary K)).right m) :=
    fun m hm => finiteDimensional_ssetCohomology_le_four o m hm
  have fR : ∀ m, FiniteDimensional ℝ (ssetRelativeCohomology (pair (TopCat.of K) ((𝓡∂ 4).boundary K)) m) := fun m =>
    DifferentialGeometry.Homology.finiteDimensional_singularRelativeCohomology_boundary
      (n := 4) (M := K) m
  have : FiniteDimensional ℝ (ssetCohomology ((𝟭 SSet).obj (pair (TopCat.of K) ((𝓡∂ 4).boundary K)).right) k) := fK k (by omega)
  have : FiniteDimensional ℝ (ssetCohomology ((𝟭 SSet).obj (pair (TopCat.of K) ((𝓡∂ 4).boundary K)).right) l) := fK l (by omega)
  have : FiniteDimensional ℝ (ssetCohomology ((𝟭 SSet).obj (pair (TopCat.of K) ((𝓡∂ 4).boundary K)).right) (k + 1)) :=
    fK (k + 1) (by omega)
  have := fK k (by omega)
  have := fK l (by omega)
  have := fK (k + 1) (by omega)
  have := fR (k + 1)
  have := fR k
  have := fR l
  have := finiteDimensional_boundaryCohomology o k (by omega)
  -- exactness and rank–nullity
  have r1 : Module.finrank ℝ (LinearMap.range (ssetRelativeCohomologyConnecting (pair (TopCat.of K) ((𝓡∂ 4).boundary K)) k)) +
      Module.finrank ℝ (LinearMap.range (ssetCohomologyPullback (pair (TopCat.of K) ((𝓡∂ 4).boundary K)).hom k)) =
      Module.finrank ℝ (ssetCohomology (pair (TopCat.of K) ((𝓡∂ 4).boundary K)).left k) := by
    have h := LinearMap.finrank_range_add_finrank_ker (ssetRelativeCohomologyConnecting (pair (TopCat.of K) ((𝓡∂ 4).boundary K)) k)
    rw [LinearMap.exact_iff.mp (ssetRelativeCohomology_exact_subspace (pair (TopCat.of K) ((𝓡∂ 4).boundary K)) k)] at h
    exact h
  have r2 : Module.finrank ℝ (LinearMap.range (ssetRelativeToAbsoluteCohomology (pair (TopCat.of K) ((𝓡∂ 4).boundary K)) (k + 1))) +
      Module.finrank ℝ (LinearMap.range (ssetRelativeCohomologyConnecting (pair (TopCat.of K) ((𝓡∂ 4).boundary K)) k)) =
      Module.finrank ℝ (ssetRelativeCohomology (pair (TopCat.of K) ((𝓡∂ 4).boundary K)) (k + 1)) := by
    have h := LinearMap.finrank_range_add_finrank_ker (ssetRelativeToAbsoluteCohomology (pair (TopCat.of K) ((𝓡∂ 4).boundary K)) (k + 1))
    rw [LinearMap.exact_iff.mp (ssetRelativeCohomology_exact_relative (pair (TopCat.of K) ((𝓡∂ 4).boundary K)) k)] at h
    exact h
  have r4 : Module.finrank ℝ (LinearMap.range (ssetCohomologyPullback (pair (TopCat.of K) ((𝓡∂ 4).boundary K)).hom l)) +
      Module.finrank ℝ (LinearMap.range (ssetRelativeToAbsoluteCohomology (pair (TopCat.of K) ((𝓡∂ 4).boundary K)) l)) =
      Module.finrank ℝ (ssetCohomology ((𝟭 SSet).obj (pair (TopCat.of K) ((𝓡∂ 4).boundary K)).right) l) := by
    have h := LinearMap.finrank_range_add_finrank_ker (ssetCohomologyPullback (pair (TopCat.of K) ((𝓡∂ 4).boundary K)).hom l)
    rw [LinearMap.exact_iff.mp (ssetRelativeCohomology_exact_absolute (pair (TopCat.of K) ((𝓡∂ 4).boundary K)) l)] at h
    exact h
  -- Lefschetz duality: `dim Hᵏ⁺¹(K, ∂K) = dim Hˡ(K)` and `rank j_{k+1} = rank j_l`
  obtain ⟨hA1, hA2⟩ := ssetLefschetzPairing_realRelativeFundamentalClass_radicals_eq_bot_of_add_eq
    (n := 3) (M := K) o (by norm_num) (k + 1) l (by omega)
  obtain ⟨hB1, hB2⟩ := ssetLefschetzPairing_realRelativeFundamentalClass_radicals_eq_bot_of_add_eq
    (n := 3) (M := K) o (by norm_num) l (k + 1) (by omega)
  have hdim : Module.finrank ℝ (ssetRelativeCohomology (pair (TopCat.of K) ((𝓡∂ 4).boundary K)) (k + 1)) =
      Module.finrank ℝ (ssetCohomology ((𝟭 SSet).obj (pair (TopCat.of K) ((𝓡∂ 4).boundary K)).right) l) := finrank_eq_of_perfect _ hA1 hA2
  have hrank : Module.finrank ℝ (LinearMap.range (ssetRelativeToAbsoluteCohomology (pair (TopCat.of K) ((𝓡∂ 4).boundary K)) l)) =
      Module.finrank ℝ (LinearMap.range (ssetRelativeToAbsoluteCohomology (pair (TopCat.of K) ((𝓡∂ 4).boundary K)) (k + 1))) :=
    finrank_range_eq_of_adjoint _ _ hA2 hB1 hB2
      (ssetRelativeToAbsoluteCohomology (pair (TopCat.of K) ((𝓡∂ 4).boundary K)) (k + 1)) (ssetRelativeToAbsoluteCohomology (pair (TopCat.of K) ((𝓡∂ 4).boundary K)) l)
      (pow_ne_zero ((k + 1) * l) (by norm_num : (-1 : ℝ) ≠ 0))
      (fun x y => ssetLefschetzPairing_toAbsolute_comm _ (k + 1) l (3 + 1) (by omega) (by omega)
        _ x y)
  omega

/-- **Poincaré duality of Betti numbers of `∂K`**: `b_k(∂K) = b_l(∂K)` for `k + l = 3`. -/
theorem finrank_boundaryCohomology_symm (o : ManifoldOrientation (𝓡∂ 4) K 4) (k l : ℕ)
    (hkl : k + l = 3) :
    Module.finrank ℝ (ssetCohomology (pair (TopCat.of K) ((𝓡∂ 4).boundary K)).left k) =
      Module.finrank ℝ (ssetCohomology (pair (TopCat.of K) ((𝓡∂ 4).boundary K)).left l) := by
  rw [finrank_boundaryCohomology_eq o k l hkl, finrank_boundaryCohomology_eq o l k (by omega),
    add_comm]

/-- **Topological half of `h_∞`**: `Σ_{k ≤ 3} rank(Hᵏ(K) → Hᵏ(∂K)) = b₀(∂K) + b₂(∂K)`. -/
theorem sum_finrank_range_restrict (o : ManifoldOrientation (𝓡∂ 4) K 4) :
    ∑ k ∈ Finset.range 4,
        Module.finrank ℝ (LinearMap.range (ssetCohomologyPullback (pair (TopCat.of K) ((𝓡∂ 4).boundary K)).hom k)) =
      Module.finrank ℝ (ssetCohomology (pair (TopCat.of K) ((𝓡∂ 4).boundary K)).left 0) +
        Module.finrank ℝ (ssetCohomology (pair (TopCat.of K) ((𝓡∂ 4).boundary K)).left 2) := by
  rw [finrank_boundaryCohomology_eq o 0 3 rfl, finrank_boundaryCohomology_eq o 2 1 rfl]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  ring

end BoundaryHalf

end IndexTheory
