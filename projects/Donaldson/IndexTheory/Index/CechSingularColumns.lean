import IndexTheory.Index.CechSingularDouble
import IndexTheory.Index.CechSmallComparison
import DifferentialGeometry.External.CanonicalTopology.Topology.Homology.PathChains
import DifferentialGeometry.External.CanonicalTopology.Topology.Homology.CohomologyVanishing
import Mathlib.Tactic.Linter

/-!
# S00a, G4 (part 2): exactness of the columns and of the small complex

Integer functions on ambient singular simplices are turned into integral singular cochains by
`toCochain` (the linear extension along the simplex basis), which intertwines the combinatorial
coboundary `simplexCoboundary` with the singular boundary (`toCochain_boundary`).

* `exists_eq_simplexCoboundary_small`: if `H^(q+1)(X; ℤ) = 0` and `U` is an open cover, a function
  whose coboundary vanishes on `U`-small simplices is a coboundary on `U`-small simplices (via the
  quasi-isomorphism `SmallComparison.comparison_quasiIso`);
* `exists_eq_simplexCoboundary_of_subset`: if `H^(q+1)(V; ℤ) = 0`, the same holds for ambient
  simplices carried by `V` (transfer along the simplices of the subspace `V`);
* `exists_const_of_subset`: on a path-connected `V`, a `0`-cocycle is constant on vertices in `V`;
* `exists_eq_vertD`, `exists_eq_const`: the corresponding statements for the columns of the
  Čech–singular double complex.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits DifferentialGeometry.Topology Set Module
open scoped Simplicial

namespace IndexTheory.Index.CechSingular

universe u v

variable {X : Type u} [TopologicalSpace X]

/-- The integer-valued functional on chains determined by a function on simplices. -/
def toCochain (n : ℕ) (f : integralSingularSimplex n X → ℤ) :
    (integralSingularChains X).X n →ₗ[ℤ] ℤ :=
  (integralSingularChainBasis n X).constr ℤ f

/-- `toCochain` evaluates on a simplex by the function. -/
theorem toCochain_simplex (n : ℕ) (f : integralSingularSimplex n X → ℤ)
    (s : integralSingularSimplex n X) : toCochain n f (integralSimplexChain n s) = f s := by
  rw [← integralSingularChainBasis_apply, toCochain, Basis.constr_basis]

/-- `toCochain` intertwines the singular boundary with `simplexCoboundary`. -/
theorem toCochain_boundary (n : ℕ) (f : integralSingularSimplex n X → ℤ)
    (c : (integralSingularChains X).X (n + 1)) :
    toCochain n f ((integralSingularChains X).d (n + 1) n c) =
      toCochain (n + 1) (simplexCoboundary n f) c := by
  have h : toCochain n f ∘ₗ ((integralSingularChains X).d (n + 1) n).hom =
      toCochain (n + 1) (simplexCoboundary n f) := by
    refine (integralSingularChainBasis (n + 1) X).ext fun s => ?_
    rw [LinearMap.comp_apply, integralSingularChainBasis_apply, toCochain_simplex]
    change toCochain n f ((integralSingularChains X).d (n + 1) n (integralSimplexChain (n + 1) s)) = _
    rw [integralSimplexChain_boundary, map_sum]
    simp only [map_zsmul, toCochain_simplex, smul_eq_mul, simplexCoboundary]
  exact LinearMap.congr_fun h c

/-- The chain of a small simplex is a small chain. -/
theorem simplexChain_mem_small {κ : Type v} (U : κ → Set X) (n : ℕ)
    {s : integralSingularSimplex n X} (hs : ∃ i, simplexImage n s ⊆ U i) :
    integralSimplexChain n s ∈ integralSingularSmallChains n U := by
  rw [integralSingularSmallChains_eq_span_basis]
  exact Submodule.subset_span ⟨s, hs, integralSingularChainBasis_apply n s⟩

/-- **Small exactness.** If `H^(q+1)(X; ℤ) = 0`, a function on `(q+1)`-simplices whose coboundary
vanishes on simplices small for an open cover is, on small simplices, a coboundary. -/
theorem exists_eq_simplexCoboundary_small {κ : Type v} (U : κ → Set X)
    (hU : ∀ i, IsOpen (U i)) (hcover : ∀ x, ∃ i, x ∈ U i) (q : ℕ)
    (hH : Subsingleton (integralSingularCohomology (q + 1) X))
    (f : integralSingularSimplex (q + 1) X → ℤ)
    (hf : ∀ s : integralSingularSimplex (q + 2) X, (∃ i, simplexImage (q + 2) s ⊆ U i) →
      simplexCoboundary (q + 1) f s = 0) :
    ∃ g : integralSingularSimplex q X → ℤ, ∀ s : integralSingularSimplex (q + 1) X,
      (∃ i, simplexImage (q + 1) s ⊆ U i) → f s = simplexCoboundary q g s := by
  classical
  let C := SmallComparison.smallCochains U
  have hzero : IsZero (C.homology (q + 1)) := by
    have hq := SmallComparison.comparison_quasiIso U hU hcover
    have hsrc : IsZero (integralSingularCohomology (q + 1) X) :=
      ModuleCat.isZero_of_subsingleton _
    exact hsrc.of_iso (asIso (HomologicalComplex.homologyMap
      (SmallComparison.comparison U) (q + 1))).symm
  have hex := (C.exactAt_iff' q (q + 1) (q + 2) (by simp) (by simp)).mp
    ((C.exactAt_iff_isZero_homology (q + 1)).mpr hzero)
  rw [ShortComplex.moduleCat_exact_iff] at hex
  let φ : C.X (q + 1) := ModuleCat.ofHom
    (((ULift.moduleEquiv (R := ℤ) (M := ℤ)).symm.toLinearMap ∘ₗ toCochain (q + 1) f) ∘ₗ
      (integralSingularSmallChains (q + 1) U).subtype)
  have hφ : C.d (q + 1) (q + 2) φ = 0 := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro c
    have hle : integralSingularSmallChains (q + 2) U ≤
        LinearMap.ker (toCochain (q + 2) (simplexCoboundary (q + 1) f)) := by
      rw [integralSingularSmallChains_eq_span_basis, Submodule.span_le]
      rintro _ ⟨s, hs, rfl⟩
      rw [SetLike.mem_coe, LinearMap.mem_ker, integralSingularChainBasis_apply,
        toCochain_simplex]
      exact hf s hs
    have hc := hle c.property
    rw [LinearMap.mem_ker] at hc
    change (ULift.moduleEquiv (R := ℤ) (M := ℤ)).symm (toCochain (q + 1) f
      ((integralSingularChains X).d (q + 2) (q + 1) c.val)) = 0
    rw [toCochain_boundary, hc, map_zero]
  obtain ⟨ψ, hψ⟩ := hex φ hφ
  let ψ' : integralSingularSmallChains q U →ₗ[ℤ] ℤ :=
    (ULift.moduleEquiv (R := ℤ) (M := ℤ)).toLinearMap ∘ₗ ψ.hom
  refine ⟨fun s => if h : ∃ i, simplexImage q s ⊆ U i then
    ψ' ⟨integralSimplexChain q s, simplexChain_mem_small U q h⟩ else 0, fun s hs => ?_⟩
  have h1 : f s = ULift.down (φ.hom ⟨integralSimplexChain (q + 1) s,
      simplexChain_mem_small U (q + 1) hs⟩) := by
    change f s = toCochain (q + 1) f (integralSimplexChain (q + 1) s)
    rw [toCochain_simplex]
  rw [h1, ← hψ]
  have hface : ∀ j : Fin (q + 2), ∃ i, simplexImage q (simplexFace q j s) ⊆ U i := fun j =>
    let ⟨i, hi⟩ := hs
    ⟨i, (simplexImage_face_subset q j s).trans hi⟩
  have hd : (integralSingularSmallComplex U).d (q + 1) q
      ⟨integralSimplexChain (q + 1) s, simplexChain_mem_small U (q + 1) hs⟩ =
      ∑ j : Fin (q + 2), (-1 : ℤ) ^ (j : ℕ) •
        (⟨integralSimplexChain q (simplexFace q j s), simplexChain_mem_small U q (hface j)⟩ :
          integralSingularSmallChains q U) := by
    apply Subtype.ext
    rw [Submodule.coe_sum]
    exact integralSimplexChain_boundary q s
  change ψ' ((integralSingularSmallComplex U).d (q + 1) q
      ⟨integralSimplexChain (q + 1) s, simplexChain_mem_small U (q + 1) hs⟩) = _
  rw [hd, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  dsimp only
  rw [map_zsmul, smul_eq_mul, dite_eq_left (hface j)]

/-- **Exactness on a space with vanishing cohomology**, for integer functions on simplices. -/
theorem exists_eq_simplexCoboundary (q : ℕ)
    (hH : Subsingleton (integralSingularCohomology (q + 1) X))
    (f : integralSingularSimplex (q + 1) X → ℤ)
    (hf : ∀ s, simplexCoboundary (q + 1) f s = 0) :
    ∃ g : integralSingularSimplex q X → ℤ, ∀ s, f s = simplexCoboundary q g s := by
  obtain ⟨g, hg⟩ := exists_eq_simplexCoboundary_small (fun _ : Unit => (univ : Set X))
    (fun _ => isOpen_univ) (fun x => ⟨(), mem_univ x⟩) q hH f (fun s _ => hf s)
  exact ⟨g, fun s => hg s ⟨(), subset_univ _⟩⟩

/-- On a path-connected space, a `0`-cocycle is constant. -/
theorem eq_of_simplexCoboundary_eq_zero [PathConnectedSpace X]
    (f : integralSingularSimplex 0 X → ℤ) (hf : ∀ e, simplexCoboundary 0 f e = 0)
    (a b : integralSingularSimplex 0 X) : f a = f b := by
  let x : X := TopCat.toSSetObj₀Equiv a
  let y : X := TopCat.toSSetObj₀Equiv b
  have hb := congrArg (toCochain 0 f) (integralPathChain_boundary (PathConnectedSpace.somePath x y))
  rw [toCochain_boundary, integralPathChain, toCochain_simplex, hf, map_sub,
    integralVertexChain, integralVertexChain, toCochain_simplex, toCochain_simplex] at hb
  have ha : TopCat.toSSetObj₀Equiv.symm x = a := Equiv.symm_apply_apply _ a
  have hb' : TopCat.toSSetObj₀Equiv.symm y = b := Equiv.symm_apply_apply _ b
  rw [ha, hb'] at hb
  linarith

/-- Simplex images are nonempty. -/
theorem simplexImage_nonempty (q : ℕ) (s : integralSingularSimplex q X) :
    (simplexImage q s).Nonempty :=
  range_nonempty _

/-- The image of the vertex at `x` is `{x}`. -/
theorem simplexImage_vertex (x : X) :
    simplexImage 0 (TopCat.toSSetObj₀Equiv.symm x : integralSingularSimplex 0 X) ⊆ {x} := by
  rintro _ ⟨z, rfl⟩
  rfl

/-! ### Simplices of a subspace -/

/-- A singular simplex of a subspace, viewed as an ambient simplex. -/
def subspaceSimplex (V : Set X) (q : ℕ) (t : integralSingularSimplex q V) :
    integralSingularSimplex q X :=
  integralSingularSimplexMap q (singularSubspaceInclusion V) t

/-- Subspace simplices are determined by their ambient simplex. -/
theorem subspaceSimplex_injective (V : Set X) (q : ℕ) :
    Function.Injective (subspaceSimplex V q) := by
  intro t t' h
  apply (integralSingularSimplexEquiv q V).injective
  refine ContinuousMap.ext fun z => Subtype.ext ?_
  have := congrArg (fun s => integralSingularSimplexEquiv q X s z) h
  exact this

/-- Subspace simplices are carried by the subspace. -/
theorem simplexImage_subspaceSimplex (V : Set X) (q : ℕ) (t : integralSingularSimplex q V) :
    simplexImage q (subspaceSimplex V q t) ⊆ V := by
  rintro _ ⟨z, rfl⟩
  exact (integralSingularSimplexEquiv q V t z).property

/-- Ambient simplices carried by `V` come from `V`. -/
theorem exists_subspaceSimplex (V : Set X) (q : ℕ) (s : integralSingularSimplex q X)
    (hs : simplexImage q s ⊆ V) : ∃ t, subspaceSimplex V q t = s :=
  ⟨integralSingularSimplexRestriction q V s hs,
    integralSingularSimplexRestriction_inclusion q V s hs⟩

/-- Faces commute with the inclusion of subspace simplices. -/
theorem simplexFace_subspaceSimplex (V : Set X) (q : ℕ) (j : Fin (q + 2))
    (t : integralSingularSimplex (q + 1) V) :
    simplexFace q j (subspaceSimplex V (q + 1) t) = subspaceSimplex V q (simplexFace q j t) :=
  rfl

/-- Restriction to subspace simplices commutes with the coboundary. -/
theorem simplexCoboundary_comp_subspaceSimplex (V : Set X) (q : ℕ)
    (f : integralSingularSimplex q X → ℤ) (t : integralSingularSimplex (q + 1) V) :
    simplexCoboundary q (f ∘ subspaceSimplex V q) t =
      simplexCoboundary q f (subspaceSimplex V (q + 1) t) := by
  simp only [simplexCoboundary, Function.comp_apply, simplexFace_subspaceSimplex]

open scoped Classical in
/-- Extension by zero of a function on the simplices of a subspace. -/
def extendSubspace (V : Set X) (q : ℕ) (g : integralSingularSimplex q V → ℤ) :
    integralSingularSimplex q X → ℤ :=
  fun s => if h : ∃ t, subspaceSimplex V q t = s then g h.choose else 0

/-- The extension by zero restricts back to the original function. -/
theorem extendSubspace_apply (V : Set X) (q : ℕ) (g : integralSingularSimplex q V → ℤ)
    (t : integralSingularSimplex q V) : extendSubspace V q g (subspaceSimplex V q t) = g t := by
  have h : ∃ t', subspaceSimplex V q t' = subspaceSimplex V q t := ⟨t, rfl⟩
  rw [extendSubspace, dite_eq_left h, subspaceSimplex_injective V q h.choose_spec]

/-- **Column exactness.** If `H^(q+1)(V; ℤ) = 0`, an ambient function whose coboundary vanishes on
simplices carried by `V` is, on simplices carried by `V`, a coboundary. -/
theorem exists_eq_simplexCoboundary_of_subset (V : Set X) (q : ℕ)
    (hH : Subsingleton (integralSingularCohomology (q + 1) V))
    (f : integralSingularSimplex (q + 1) X → ℤ)
    (hf : ∀ s : integralSingularSimplex (q + 2) X, simplexImage (q + 2) s ⊆ V →
      simplexCoboundary (q + 1) f s = 0) :
    ∃ g : integralSingularSimplex q X → ℤ, ∀ s : integralSingularSimplex (q + 1) X,
      simplexImage (q + 1) s ⊆ V → f s = simplexCoboundary q g s := by
  obtain ⟨g, hg⟩ := exists_eq_simplexCoboundary q hH (f ∘ subspaceSimplex V (q + 1))
    fun t => by
      rw [simplexCoboundary_comp_subspaceSimplex]
      exact hf _ (simplexImage_subspaceSimplex V (q + 2) t)
  refine ⟨extendSubspace V q g, fun s hs => ?_⟩
  obtain ⟨t, rfl⟩ := exists_subspaceSimplex V (q + 1) s hs
  have h := hg t
  rw [Function.comp_apply] at h
  rw [h]
  simp only [simplexCoboundary, simplexFace_subspaceSimplex, extendSubspace_apply]

/-- **Degree zero.** On a path-connected `V`, an ambient `0`-cochain whose coboundary vanishes on
edges carried by `V` is constant on vertices in `V`. -/
theorem exists_const_of_subset (V : Set X) (hV : V.Nonempty → PathConnectedSpace V)
    (f : integralSingularSimplex 0 X → ℤ)
    (hf : ∀ e : integralSingularSimplex 1 X, simplexImage 1 e ⊆ V →
      simplexCoboundary 0 f e = 0) :
    ∃ m : ℤ, ∀ s : integralSingularSimplex 0 X, simplexImage 0 s ⊆ V → f s = m := by
  by_cases hne : V.Nonempty
  · have := hV hne
    obtain ⟨x0, hx0⟩ := hne
    let t0 : integralSingularSimplex 0 V := TopCat.toSSetObj₀Equiv.symm (⟨x0, hx0⟩ : V)
    refine ⟨f (subspaceSimplex V 0 t0), fun s hs => ?_⟩
    obtain ⟨t, rfl⟩ := exists_subspaceSimplex V 0 s hs
    exact eq_of_simplexCoboundary_eq_zero (f ∘ subspaceSimplex V 0)
      (fun e => by
        rw [simplexCoboundary_comp_subspaceSimplex]
        exact hf _ (simplexImage_subspaceSimplex V 1 e)) t t0
  · exact ⟨0, fun s hs => absurd ((simplexImage_nonempty 0 s).mono hs) hne⟩

/-- Positive-degree cohomology of a set which is contractible when nonempty vanishes. -/
theorem cohomology_subsingleton_of_contractible (V : Set X)
    (hV : V.Nonempty → ContractibleSpace V) (k : ℕ) (hk : k ≠ 0) :
    Subsingleton (integralSingularCohomology k V) := by
  by_cases hne : V.Nonempty
  · have := hV hne
    exact integralSingularCohomology_subsingleton_of_contractibleSpace V k hk
  · have : IsEmpty V := ⟨fun x => hne ⟨x.1, x.2⟩⟩
    exact integralSingularCohomology_subsingleton_of_isEmpty V k

/-! ### Exactness of the columns of the double complex -/

variable {ι : Type v}

/-- **Column exactness** in positive degree, tuple by tuple. -/
theorem exists_eq_vertD (U : ι → Set X) {p q : ℕ}
    (hsub : ∀ σ : Fin (p + 1) → ι, Subsingleton (integralSingularCohomology (q + 1) (cov U σ)))
    (c : (Fin (p + 1) → ι) → integralSingularSimplex (q + 1) X → ℤ)
    (hc : ∀ σ s, simplexImage (q + 2) s ⊆ cov U σ → vertD c σ s = 0) :
    ∃ a : (Fin (p + 1) → ι) → integralSingularSimplex q X → ℤ,
      ∀ σ s, simplexImage (q + 1) s ⊆ cov U σ → c σ s = vertD a σ s := by
  have h : ∀ σ : Fin (p + 1) → ι, ∃ g : integralSingularSimplex q X → ℤ,
      ∀ s, simplexImage (q + 1) s ⊆ cov U σ → c σ s = simplexCoboundary q g s :=
    fun σ => exists_eq_simplexCoboundary_of_subset (cov U σ) q (hsub σ) (c σ) (hc σ)
  choose a ha using h
  exact ⟨a, ha⟩

/-- **Column exactness** in degree zero: on path-connected intersections, a `0`-cocycle is
constant on each intersection. -/
theorem exists_eq_const (U : ι → Set X) {p : ℕ}
    (hpc : ∀ σ : Fin (p + 1) → ι, (cov U σ).Nonempty → PathConnectedSpace (cov U σ))
    (c : (Fin (p + 1) → ι) → integralSingularSimplex 0 X → ℤ)
    (hc : ∀ σ s, simplexImage 1 s ⊆ cov U σ → vertD c σ s = 0) :
    ∃ m : (Fin (p + 1) → ι) → ℤ, ∀ σ s, simplexImage 0 s ⊆ cov U σ → c σ s = m σ := by
  have h : ∀ σ : Fin (p + 1) → ι, ∃ m : ℤ,
      ∀ s, simplexImage 0 s ⊆ cov U σ → c σ s = m :=
    fun σ => exists_const_of_subset (cov U σ) (hpc σ) (c σ) (hc σ)
  choose m hm using h
  exact ⟨m, hm⟩

end IndexTheory.Index.CechSingular

#lint- only unusedArguments simpNF checkType synTaut
