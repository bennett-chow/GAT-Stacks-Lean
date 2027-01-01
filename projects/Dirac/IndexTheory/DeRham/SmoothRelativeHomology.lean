import IndexTheory.DeRham.SmoothSingularHomology
import IndexTheory.DeRham.SmoothMayerVietoris
import Mathlib.Algebra.Homology.HomologySequence
import Mathlib.Algebra.Homology.HomologySequenceLemmas

/-! # Relative smooth singular homology and cohomology, the long exact sequence, excision

For a manifold `M` and a subset `A` (open in the applications):

* generic cycles/cocycles and their classes for chain/cochain complexes of real vector spaces
  (`complexCycles`, `complexCycleClass`, `cocomplexCycles`, `cocomplexCycleClass`,
  `homologyMap_complexCycleClass`, the bijectivity criterion `homologyMap_bijective_of`);
* chains carried by `A` (`chainsIn`), relative chains `RelChain I M A k = C_k(M) ⧸ C_k(A)`,
  the relative complex `relChainComplex`, relative homology `relHomology`;
* the short exact sequence `0 → C(A) → C(M) → C(M, A) → 0` (`relShortComplex_shortExact`) and
  the long exact sequence of the pair (`relConnecting`, `relHomology_exact_*`), also with
  `H_k(A)` of an open subset (`openChainsIso`, `relConnectingOpen`, `openPair_exact_*`);
* naturality for maps of pairs (`relChainHom`, `relHomologyMap`, `relConnecting_naturality`,
  `relCohomologyMap`, `relKroneckerPairing_relCohomologyMap`);
* the chain-level small-simplex homotopy (`smallChainHt`, dual to `smallHt`) and **excision**:
  for open `U, V` with `U ⊔ V = ⊤`, the inclusion `(V, U ∩ V) → (M, U)` induces isomorphisms on
  relative homology (`relHomologyMap_excision_bijective`) and cohomology
  (`relCohomologyMap_excision_bijective`);
* relative cochains (vanishing on simplices of `A`), relative cohomology `relCohomology`, the
  relative Kronecker pairing `relKroneckerPairing` and relative universal coefficients
  `relKroneckerPairingEquiv : H^k(M, A) ≃ₗ[ℝ] Module.Dual ℝ (H_k(M, A))`.
-/

noncomputable section

open Manifold DifferentialGeometry CategoryTheory TopologicalSpace
open scoped Manifold ContDiff

namespace IndexTheory.DeRham

/-! ### Cycles and classes in a chain complex of real vector spaces -/

section GenericHomology

universe u

variable (C : ChainComplex (ModuleCat.{u} ℝ) ℕ)

/-- The cycles of a chain complex in degree `k`: the kernel of the outgoing differential. -/
def complexCycles (k : ℕ) : Submodule ℝ (C.X k) :=
  LinearMap.ker (C.d k ((ComplexShape.down ℕ).next k)).hom

theorem complexCycles_zero : complexCycles C 0 = ⊤ := by
  refine eq_top_iff.mpr fun c _ => ?_
  change (C.d 0 ((ComplexShape.down ℕ).next 0)).hom c = 0
  rw [ChainComplex.next_nat_zero, C.shape 0 0 (by simp)]
  rfl

theorem mem_complexCycles_succ {k : ℕ} {c : C.X (k + 1)} :
    c ∈ complexCycles C (k + 1) ↔ (C.d (k + 1) k).hom c = 0 := by
  change (C.d (k + 1) ((ComplexShape.down ℕ).next (k + 1))).hom c = 0 ↔ _
  rw [ChainComplex.next_nat_succ]

theorem d_mem_complexCycles (k : ℕ) (c : C.X (k + 1)) :
    (C.d (k + 1) k).hom c ∈ complexCycles C k := by
  have h := congrArg (fun φ => φ.hom c) (C.d_comp_d (k + 1) k ((ComplexShape.down ℕ).next k))
  exact h

/-- The homology class of a cycle. -/
def complexCycleClass (k : ℕ) : complexCycles C k →ₗ[ℝ] C.homology k := by
  let incl : ModuleCat.of ℝ (complexCycles C k) ⟶ C.X k :=
    ModuleCat.ofHom (complexCycles C k).subtype
  have hi : incl ≫ C.d k ((ComplexShape.down ℕ).next k) = 0 := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro α
    exact α.property
  exact ((C.liftCycles incl _ rfl hi) ≫ C.homologyπ k).hom

theorem complexCycleClass_homologyι (k : ℕ) (α : complexCycles C k) :
    C.homologyι k (complexCycleClass C k α) = C.pOpcycles k (α : C.X k) := by
  let incl : ModuleCat.of ℝ (complexCycles C k) ⟶ C.X k :=
    ModuleCat.ofHom (complexCycles C k).subtype
  have hi : incl ≫ C.d k ((ComplexShape.down ℕ).next k) = 0 := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro β
    exact β.property
  have h : (C.liftCycles incl _ rfl hi) ≫
      C.homologyπ k ≫ C.homologyι k = incl ≫ C.pOpcycles k := by
    rw [HomologicalComplex.homology_π_ι, ← Category.assoc,
      HomologicalComplex.liftCycles_i]
  exact congrArg (fun f => f α) h

theorem complexCycleClass_surjective (k : ℕ) :
    Function.Surjective (complexCycleClass C k) := by
  intro η
  obtain ⟨z, hz⟩ := (ModuleCat.epi_iff_surjective (C.homologyπ k)).mp inferInstance η
  have hd : C.iCycles k z ∈ complexCycles C k := by
    have h := congrArg (fun f => f z) (C.iCycles_d k ((ComplexShape.down ℕ).next k))
    exact h
  refine ⟨⟨C.iCycles k z, hd⟩, ?_⟩
  apply (ModuleCat.mono_iff_injective (C.homologyι k)).mp inferInstance
  rw [complexCycleClass_homologyι, ← hz]
  exact (congrArg (fun f => f z) (C.homology_π_ι k)).symm

theorem complexCycleClass_eq_iff (k : ℕ) (z w : complexCycles C k) :
    complexCycleClass C k z = complexCycleClass C k w ↔
      (z : C.X k) - w ∈ LinearMap.range (C.d (k + 1) k).hom := by
  have hinj : Function.Injective (C.homologyι k) :=
    (ModuleCat.mono_iff_injective _).mp inferInstance
  refine hinj.eq_iff.symm.trans ?_
  rw [complexCycleClass_homologyι, complexCycleClass_homologyι]
  change (C.sc k).pOpcycles (z : C.X k) = (C.sc k).pOpcycles (w : C.X k) ↔ _
  refine (ShortComplex.moduleCat_pOpcycles_eq_iff (C.sc k) _ _).trans ?_
  change (z : C.X k) - w ∈ (C.d ((ComplexShape.down ℕ).prev k) k).hom.range ↔ _
  rw [ChainComplex.prev]

theorem complexCycleClass_eq_zero_iff (k : ℕ) (z : complexCycles C k) :
    complexCycleClass C k z = 0 ↔ (z : C.X k) ∈ LinearMap.range (C.d (k + 1) k).hom := by
  rw [← map_zero (complexCycleClass C k), complexCycleClass_eq_iff]
  simp

variable {C} in
theorem complexCycles_map {D : ChainComplex (ModuleCat.{u} ℝ) ℕ} (φ : C ⟶ D) (k : ℕ)
    {z : C.X k} (hz : z ∈ complexCycles C k) : (φ.f k).hom z ∈ complexCycles D k := by
  have h : (D.d k ((ComplexShape.down ℕ).next k)).hom ((φ.f k).hom z) =
      (φ.f ((ComplexShape.down ℕ).next k)).hom ((C.d k ((ComplexShape.down ℕ).next k)).hom z) :=
    congrArg (fun ψ => ψ.hom z) (φ.comm k ((ComplexShape.down ℕ).next k))
  have h2 : (C.d k ((ComplexShape.down ℕ).next k)).hom z = 0 := hz
  change (D.d k ((ComplexShape.down ℕ).next k)).hom ((φ.f k).hom z) = 0
  rw [h, h2, map_zero]

variable {C} in
/-- The map induced on homology sends the class of a cycle to the class of its image. -/
theorem homologyMap_complexCycleClass {D : ChainComplex (ModuleCat.{u} ℝ) ℕ} (φ : C ⟶ D)
    (k : ℕ) (z : complexCycles C k) :
    HomologicalComplex.homologyMap φ k (complexCycleClass C k z) =
      complexCycleClass D k ⟨(φ.f k).hom z, complexCycles_map φ k z.2⟩ := by
  apply (ModuleCat.mono_iff_injective (D.homologyι k)).mp inferInstance
  rw [complexCycleClass_homologyι]
  have h1 := congrArg (fun ψ => ψ.hom (complexCycleClass C k z))
    (HomologicalComplex.homologyι_naturality φ k)
  have h2 := congrArg (fun ψ => ψ.hom (z : C.X k)) (HomologicalComplex.p_opcyclesMap φ k)
  change (D.homologyι k) (HomologicalComplex.homologyMap φ k (complexCycleClass C k z)) =
    (HomologicalComplex.opcyclesMap φ k) (C.homologyι k (complexCycleClass C k z)) at h1
  change (HomologicalComplex.opcyclesMap φ k) (C.pOpcycles k (z : C.X k)) =
    D.pOpcycles k ((φ.f k).hom z) at h2
  rw [h1, complexCycleClass_homologyι, h2]

variable {C} in
/-- A chain map induces a bijection on homology in degree `k` when every cycle downstairs is
homologous to the image of a cycle, and a cycle whose image bounds already bounds. -/
theorem homologyMap_bijective_of {D : ChainComplex (ModuleCat.{u} ℝ) ℕ} (φ : C ⟶ D) (k : ℕ)
    (hS : ∀ d ∈ complexCycles D k, ∃ c ∈ complexCycles C k,
      (φ.f k).hom c - d ∈ LinearMap.range (D.d (k + 1) k).hom)
    (hI : ∀ c ∈ complexCycles C k, (φ.f k).hom c ∈ LinearMap.range (D.d (k + 1) k).hom →
      c ∈ LinearMap.range (C.d (k + 1) k).hom) :
    Function.Bijective (HomologicalComplex.homologyMap φ k) := by
  constructor
  · intro x y hxy
    obtain ⟨z, rfl⟩ := complexCycleClass_surjective C k x
    obtain ⟨w, rfl⟩ := complexCycleClass_surjective C k y
    rw [homologyMap_complexCycleClass, homologyMap_complexCycleClass,
      complexCycleClass_eq_iff] at hxy
    rw [complexCycleClass_eq_iff]
    have h1 := hI ((z : C.X k) - w) (Submodule.sub_mem _ z.2 w.2) (by rw [map_sub]; exact hxy)
    exact h1
  · intro h
    obtain ⟨d, rfl⟩ := complexCycleClass_surjective D k h
    obtain ⟨c, hc, hcd⟩ := hS d d.2
    refine ⟨complexCycleClass C k ⟨c, hc⟩, ?_⟩
    rw [homologyMap_complexCycleClass, complexCycleClass_eq_iff]
    exact hcd

end GenericHomology

/-! ### Chains carried by a subset and relative chains -/

section Relative

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

variable (I) in
/-- Smooth chains carried by a subset `A`: combinations of simplices with image in `A`. -/
def chainsIn (A : Set M) (k : ℕ) : Submodule ℝ (SmoothChain I M k) :=
  Finsupp.supported ℝ ℝ {σ : SmoothSimplex I M k | ∀ x, σ.1 x ∈ A}

theorem single_mem_chainsIn {A : Set M} {k : ℕ} {σ : SmoothSimplex I M k}
    (hσ : ∀ x, σ.1 x ∈ A) (a : ℝ) : Finsupp.single σ a ∈ chainsIn I A k :=
  Finsupp.single_mem_supported ℝ a hσ

theorem chainsIn_le_comap_smoothBoundary (A : Set M) (k : ℕ) :
    chainsIn I A (k + 1) ≤ (chainsIn I A k).comap (smoothBoundary k) := by
  rw [chainsIn, Finsupp.supported_eq_span_single, Submodule.span_le]
  rintro _ ⟨σ, hσ, rfl⟩
  show smoothBoundary k (Finsupp.single σ 1) ∈ chainsIn I A k
  rw [smoothBoundary_single, one_smul, simplexBoundary]
  refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (single_mem_chainsIn (fun x => ?_) 1)
  rw [SmoothSimplex.face_apply]
  exact hσ _

theorem smoothBoundary_mem_chainsIn {A : Set M} {k : ℕ} {c : SmoothChain I M (k + 1)}
    (hc : c ∈ chainsIn I A (k + 1)) : smoothBoundary k c ∈ chainsIn I A k :=
  chainsIn_le_comap_smoothBoundary A k hc

variable (I M) in
/-- Relative smooth singular chains of the pair `(M, A)`: chains of `M` modulo chains carried
by `A`. -/
abbrev RelChain (A : Set M) (k : ℕ) :=
  SmoothChain I M k ⧸ chainsIn I A k

/-- The boundary of relative chains. -/
def relBoundary (A : Set M) (k : ℕ) : RelChain I M A (k + 1) →ₗ[ℝ] RelChain I M A k :=
  (chainsIn I A (k + 1)).mapQ (chainsIn I A k) (smoothBoundary k)
    (chainsIn_le_comap_smoothBoundary A k)

theorem relBoundary_mk (A : Set M) (k : ℕ) (c : SmoothChain I M (k + 1)) :
    relBoundary A k (Submodule.Quotient.mk c) = Submodule.Quotient.mk (smoothBoundary k c) :=
  Submodule.mapQ_apply _ _ _ c

theorem relBoundary_relBoundary (A : Set M) (k : ℕ) (x : RelChain I M A (k + 2)) :
    relBoundary A k (relBoundary A (k + 1) x) = 0 := by
  obtain ⟨c, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  rw [relBoundary_mk, relBoundary_mk, smoothBoundary_smoothBoundary, Submodule.Quotient.mk_zero]

theorem relBoundary_comp_relBoundary (A : Set M) (k : ℕ) :
    (relBoundary (I := I) A k).comp (relBoundary A (k + 1)) = 0 :=
  LinearMap.ext fun x => relBoundary_relBoundary A k x

variable (I M) in
/-- The relative smooth singular chain complex of the pair `(M, A)`. -/
def relChainComplex (A : Set M) : ChainComplex (ModuleCat ℝ) ℕ :=
  ChainComplex.of (fun k => ModuleCat.of ℝ (RelChain I M A k))
    (fun k => ModuleCat.ofHom (relBoundary A k))
    (fun k => by
      show ModuleCat.ofHom (relBoundary A (k + 1)) ≫ ModuleCat.ofHom (relBoundary A k) = 0
      rw [← ModuleCat.ofHom_comp, relBoundary_comp_relBoundary, ModuleCat.ofHom_zero])

theorem relChainComplex_d (A : Set M) (k : ℕ) :
    (relChainComplex I M A).d (k + 1) k = ModuleCat.ofHom (relBoundary A k) :=
  ChainComplex.of_d (X := fun k => ModuleCat.of ℝ (RelChain I M A k))
    (d := fun k => ModuleCat.ofHom (relBoundary A k)) k

variable (I M) in
/-- Relative smooth singular homology `H_k(M, A)`. -/
abbrev relHomology (A : Set M) (k : ℕ) : ModuleCat ℝ :=
  (relChainComplex I M A).homology k

variable (I M) in
/-- The subcomplex of chains carried by `A`. -/
def chainsInComplex (A : Set M) : ChainComplex (ModuleCat ℝ) ℕ :=
  ChainComplex.of (fun k => ModuleCat.of ℝ (chainsIn I A k))
    (fun k => ModuleCat.ofHom ((smoothBoundary k).restrict
      (chainsIn_le_comap_smoothBoundary (I := I) A k)))
    (fun k => by
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro c
      apply Subtype.ext
      exact smoothBoundary_smoothBoundary k c.1)

theorem chainsInComplex_d (A : Set M) (k : ℕ) :
    (chainsInComplex I M A).d (k + 1) k = ModuleCat.ofHom ((smoothBoundary k).restrict
      (chainsIn_le_comap_smoothBoundary (I := I) A k)) :=
  ChainComplex.of_d (X := fun k => ModuleCat.of ℝ (chainsIn I A k))
    (d := fun k => ModuleCat.ofHom ((smoothBoundary k).restrict
      (chainsIn_le_comap_smoothBoundary (I := I) A k))) k

variable (I M) in
/-- The inclusion of the chains carried by `A`, as a map of complexes. -/
def chainsInInclusion (A : Set M) : chainsInComplex I M A ⟶ smoothChainComplex I M where
  f k := ModuleCat.ofHom (chainsIn I A k).subtype
  comm' i j hij := by
    have hj : j + 1 = i := hij
    subst hj
    rw [chainsInComplex_d, smoothChainComplex_d]
    rfl

variable (I M) in
/-- The projection onto relative chains, as a map of complexes. -/
def relProjection (A : Set M) : smoothChainComplex I M ⟶ relChainComplex I M A where
  f k := ModuleCat.ofHom (chainsIn I A k).mkQ
  comm' i j hij := by
    have hj : j + 1 = i := hij
    subst hj
    rw [smoothChainComplex_d, relChainComplex_d]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro c
    exact (relBoundary_mk A j c).symm

theorem chainsInInclusion_comp_relProjection (A : Set M) :
    chainsInInclusion I M A ≫ relProjection I M A = 0 := by
  ext k c
  exact (Submodule.Quotient.mk_eq_zero _).mpr c.2

variable (I M) in
/-- The short exact sequence `0 → C(A) → C(M) → C(M, A) → 0`. -/
def relShortComplex (A : Set M) : ShortComplex (ChainComplex (ModuleCat ℝ) ℕ) :=
  ShortComplex.mk (chainsInInclusion I M A) (relProjection I M A)
    (chainsInInclusion_comp_relProjection A)

theorem relShortComplex_shortExact (A : Set M) : (relShortComplex I M A).ShortExact := by
  apply HomologicalComplex.shortExact_of_degreewise_shortExact
  intro n
  refine { exact := ?_, mono_f := ?_, epi_g := ?_ }
  · rw [ShortComplex.moduleCat_exact_iff]
    intro x hx
    have hx' : (Submodule.Quotient.mk (x : SmoothChain I M n) : RelChain I M A n) = 0 := hx
    exact ⟨⟨x, (Submodule.Quotient.mk_eq_zero _).mp hx'⟩, rfl⟩
  · exact (ModuleCat.mono_iff_injective _).mpr Subtype.val_injective
  · exact (ModuleCat.epi_iff_surjective _).mpr (Submodule.Quotient.mk_surjective (chainsIn I A n))

variable (I M) in
/-- The connecting map `H_{k+1}(M, A) → H_k(A)` of the long exact sequence of the pair (with
`H_k(A)` the homology of the chains carried by `A`). -/
def relConnecting (A : Set M) (k : ℕ) :
    relHomology I M A (k + 1) ⟶ (chainsInComplex I M A).homology k :=
  (relShortComplex_shortExact (I := I) (M := M) A).δ (k + 1) k (by simp)

/-- Exactness at `H_k(A)`: `H_{k+1}(M, A) → H_k(A) → H_k(M)`. -/
theorem relHomology_exact_connecting (A : Set M) (k : ℕ) :
    (ShortComplex.mk (relConnecting I M A k)
      (HomologicalComplex.homologyMap (chainsInInclusion I M A) k)
      ((relShortComplex_shortExact (I := I) (M := M) A).δ_comp (k + 1) k (by simp))).Exact :=
  (relShortComplex_shortExact (I := I) (M := M) A).homology_exact₁ (k + 1) k (by simp)

/-- Exactness at `H_k(M)`: `H_k(A) → H_k(M) → H_k(M, A)`. -/
theorem relHomology_exact_middle (A : Set M) (k : ℕ) :
    (ShortComplex.mk (HomologicalComplex.homologyMap (chainsInInclusion I M A) k)
      (HomologicalComplex.homologyMap (relProjection I M A) k)
      (by rw [← HomologicalComplex.homologyMap_comp, chainsInInclusion_comp_relProjection,
        HomologicalComplex.homologyMap_zero])).Exact :=
  (relShortComplex_shortExact (I := I) (M := M) A).homology_exact₂ k

/-- Exactness at `H_{k+1}(M, A)`: `H_{k+1}(M) → H_{k+1}(M, A) → H_k(A)`. -/
theorem relHomology_exact_relative (A : Set M) (k : ℕ) :
    (ShortComplex.mk (HomologicalComplex.homologyMap (relProjection I M A) (k + 1))
      (relConnecting I M A k)
      ((relShortComplex_shortExact (I := I) (M := M) A).comp_δ (k + 1) k (by simp))).Exact :=
  (relShortComplex_shortExact (I := I) (M := M) A).homology_exact₃ (k + 1) k (by simp)

end Relative

/-! ### Naturality for maps of pairs -/

section RelNaturality

universe u

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type u} [TopologicalSpace N] [ChartedSpace H' N]

theorem smoothChainMap_mem_chainsIn (f : M → N) (hf : ContMDiff I J ∞ f) {A : Set M}
    {B : Set N} (hAB : Set.MapsTo f A B) {k : ℕ} {c : SmoothChain I M k}
    (hc : c ∈ chainsIn I A k) : smoothChainMap f hf k c ∈ chainsIn J B k := by
  have h : chainsIn I A k ≤ (chainsIn J B k).comap (smoothChainMap f hf k) := by
    rw [chainsIn, Finsupp.supported_eq_span_single, Submodule.span_le]
    rintro _ ⟨σ, hσ, rfl⟩
    show smoothChainMap f hf k (Finsupp.single σ 1) ∈ chainsIn J B k
    rw [smoothChainMap_single]
    exact single_mem_chainsIn (fun x => by rw [SmoothSimplex.pushforward_apply]; exact hAB (hσ x)) 1
  exact h hc

/-- The map of relative chains induced by a map of pairs `f : (M, A) → (N, B)`. -/
def relChainMap (f : M → N) (hf : ContMDiff I J ∞ f) {A : Set M} {B : Set N}
    (hAB : Set.MapsTo f A B) (k : ℕ) : RelChain I M A k →ₗ[ℝ] RelChain J N B k :=
  (chainsIn I A k).mapQ (chainsIn J B k) (smoothChainMap f hf k)
    fun _ hc => smoothChainMap_mem_chainsIn f hf hAB hc

theorem relChainMap_mk (f : M → N) (hf : ContMDiff I J ∞ f) {A : Set M} {B : Set N}
    (hAB : Set.MapsTo f A B) (k : ℕ) (c : SmoothChain I M k) :
    relChainMap f hf hAB k (Submodule.Quotient.mk c) =
      Submodule.Quotient.mk (smoothChainMap f hf k c) :=
  Submodule.mapQ_apply _ _ _ c

theorem relBoundary_relChainMap (f : M → N) (hf : ContMDiff I J ∞ f) {A : Set M} {B : Set N}
    (hAB : Set.MapsTo f A B) (k : ℕ) (x : RelChain I M A (k + 1)) :
    relBoundary B k (relChainMap f hf hAB (k + 1) x) =
      relChainMap f hf hAB k (relBoundary A k x) := by
  obtain ⟨c, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  rw [relChainMap_mk, relBoundary_mk, relBoundary_mk, relChainMap_mk, smoothBoundary_smoothChainMap]

/-- Pushforward along a smooth map, as a map of chain complexes. -/
def smoothChainHom (f : M → N) (hf : ContMDiff I J ∞ f) :
    smoothChainComplex I M ⟶ smoothChainComplex J N where
  f k := ModuleCat.ofHom (smoothChainMap f hf k)
  comm' i j hij := by
    have hj : j + 1 = i := hij
    subst hj
    rw [smoothChainComplex_d, smoothChainComplex_d]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro c
    exact smoothBoundary_smoothChainMap f hf j c

/-- A map of pairs as a map of relative chain complexes. -/
def relChainHom (f : M → N) (hf : ContMDiff I J ∞ f) {A : Set M} {B : Set N}
    (hAB : Set.MapsTo f A B) : relChainComplex I M A ⟶ relChainComplex J N B where
  f k := ModuleCat.ofHom (relChainMap f hf hAB k)
  comm' i j hij := by
    have hj : j + 1 = i := hij
    subst hj
    rw [relChainComplex_d, relChainComplex_d]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    exact relBoundary_relChainMap f hf hAB j x

/-- A map of pairs on the subcomplexes of chains carried by `A` and `B`. -/
def chainsInHom (f : M → N) (hf : ContMDiff I J ∞ f) {A : Set M} {B : Set N}
    (hAB : Set.MapsTo f A B) : chainsInComplex I M A ⟶ chainsInComplex J N B where
  f k := ModuleCat.ofHom ((smoothChainMap f hf k).restrict
    fun _ hc => smoothChainMap_mem_chainsIn f hf hAB hc)
  comm' i j hij := by
    have hj : j + 1 = i := hij
    subst hj
    rw [chainsInComplex_d, chainsInComplex_d]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro c
    exact Subtype.ext (smoothBoundary_smoothChainMap f hf j c.1)

/-- A map of pairs as a morphism of the short exact sequences of the pairs. -/
def relShortComplexHom (f : M → N) (hf : ContMDiff I J ∞ f) {A : Set M} {B : Set N}
    (hAB : Set.MapsTo f A B) : relShortComplex I M A ⟶ relShortComplex J N B where
  τ₁ := chainsInHom f hf hAB
  τ₂ := smoothChainHom f hf
  τ₃ := relChainHom f hf hAB
  comm₁₂ := by
    ext k c
    rfl
  comm₂₃ := by
    ext k c
    rfl

/-- The map induced on relative homology by a map of pairs. -/
def relHomologyMap (f : M → N) (hf : ContMDiff I J ∞ f) {A : Set M} {B : Set N}
    (hAB : Set.MapsTo f A B) (k : ℕ) : relHomology I M A k ⟶ relHomology J N B k :=
  HomologicalComplex.homologyMap (relChainHom f hf hAB) k

/-- Naturality of the connecting map of the long exact sequence of a pair. -/
theorem relConnecting_naturality (f : M → N) (hf : ContMDiff I J ∞ f) {A : Set M} {B : Set N}
    (hAB : Set.MapsTo f A B) (k : ℕ) :
    relConnecting I M A k ≫ HomologicalComplex.homologyMap (chainsInHom f hf hAB) k =
      relHomologyMap f hf hAB (k + 1) ≫ relConnecting J N B k :=
  HomologicalComplex.HomologySequence.δ_naturality (relShortComplexHom f hf hAB)
    (relShortComplex_shortExact A) (relShortComplex_shortExact B) (k + 1) k (by simp)

end RelNaturality

/-! ### Small chains: the chain-level subdivision homotopy -/

section SmallChains

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {ι : Type*} (U : ι → Set M)

/-- Push an affine chain in the model simplex forward by the smooth simplex `σ`. -/
def affPush {k m : ℕ} (σ : SmoothSimplex I M k) :
    AffChain (Fin k → ℝ) m →ₗ[ℝ] SmoothChain I M m :=
  Finsupp.lmapDomain ℝ ℝ fun w => σ.affComp w

theorem affPush_single {k m : ℕ} (σ : SmoothSimplex I M k) (w : Fin (m + 1) → Fin k → ℝ)
    (r : ℝ) : affPush σ (Finsupp.single w r) = Finsupp.single (σ.affComp w) r :=
  Finsupp.mapDomain_single

theorem chainEval_eq_kroneckerChain {k m : ℕ} (σ : SmoothSimplex I M k)
    (f : SmoothCochain I M m) (c : AffChain (Fin k → ℝ) m) :
    chainEval σ f c = kroneckerChain I M m f (affPush σ c) := by
  have h : chainEval σ f = (kroneckerChain I M m f).comp (affPush σ) := by
    apply Finsupp.lhom_ext
    intro w r
    rw [LinearMap.comp_apply, affPush_single, chainEval_single, kroneckerChain_single]
  exact LinearMap.congr_fun h c

/-- The chain-level subdivision homotopy, dual to `smallHt`:
`D̂ σ = σ_* (D_{depth σ} [Δ^k])`. -/
def smallChainHt (hU : ∀ i, IsOpen (U i)) (hcov : ∀ x, ∃ i, x ∈ U i) (k : ℕ) :
    SmoothChain I M k →ₗ[ℝ] SmoothChain I M (k + 1) :=
  Finsupp.linearCombination ℝ fun σ : SmoothSimplex I M k =>
    affPush σ (affD _ k (σ.sdDepth hU hcov) (Finsupp.single (stdVert k) 1))

theorem kroneckerChain_smallHt (hU : ∀ i, IsOpen (U i)) (hcov : ∀ x, ∃ i, x ∈ U i) (k : ℕ)
    (f : SmoothCochain I M (k + 1)) (c : SmoothChain I M k) :
    kroneckerChain I M k (smallHt hU hcov k f) c =
      kroneckerChain I M (k + 1) f (smallChainHt U hU hcov k c) := by
  have h : kroneckerChain I M k (smallHt hU hcov k f) =
      (kroneckerChain I M (k + 1) f).comp (smallChainHt U hU hcov k) := by
    apply Finsupp.lhom_ext
    intro σ a
    rw [LinearMap.comp_apply, kroneckerChain_single, smallHt_apply, smallChainHt,
      Finsupp.linearCombination_single, LinearMap.map_smul, smul_eq_mul,
      ← chainEval_eq_kroneckerChain]
  exact LinearMap.congr_fun h c

variable (I) in
/-- Chains of `U`-small simplices. -/
def smallChains (k : ℕ) : Submodule ℝ (SmoothChain I M k) :=
  Finsupp.supported ℝ ℝ {σ : SmoothSimplex I M k | σ.IsSmall U}

/-- **Small chains, chain level**: every chain is homologous to a small chain,
`c - ∂ D̂ c - D̂ ∂ c` is `U`-small. -/
theorem sub_smallChainHt_mem_smallChains (hU : ∀ i, IsOpen (U i)) (hcov : ∀ x, ∃ i, x ∈ U i)
    (k : ℕ) (c : SmoothChain I M (k + 1)) :
    c - smoothBoundary (k + 1) (smallChainHt U hU hcov (k + 1) c) -
      smallChainHt U hU hcov k (smoothBoundary k c) ∈ smallChains I U (k + 1) := by
  classical
  rw [smallChains, Finsupp.mem_supported']
  intro τ hτ
  obtain ⟨f, hf⟩ := kroneckerChain_surjective (I := I) (M := M) (k + 1) (Finsupp.lapply τ)
  have hfv : ∀ ρ : SmoothSimplex I M (k + 1), ρ.IsSmall U → f ρ = 0 := by
    intro ρ hρ
    have h1 := LinearMap.congr_fun hf (Finsupp.single ρ 1)
    rw [kroneckerChain_single, one_mul, Finsupp.lapply_apply] at h1
    rw [h1]
    have hne : ρ ≠ τ := fun h => hτ (h ▸ hρ)
    simp [hne]
  have key := eq_smallHt_of_vanish hU hcov k f hfv
  have h2 : kroneckerChain I M (k + 1) f c =
      kroneckerChain I M (k + 1) f (smoothBoundary (k + 1) (smallChainHt U hU hcov (k + 1) c)) +
        kroneckerChain I M (k + 1) f (smallChainHt U hU hcov k (smoothBoundary k c)) := by
    calc kroneckerChain I M (k + 1) f c
        = kroneckerChain I M (k + 1) (smallHt hU hcov (k + 1) (smoothCoboundary (k + 1) f) +
            smoothCoboundary k (smallHt hU hcov k f)) c := by rw [← key]
      _ = _ := by
        simp only [map_add, LinearMap.add_apply, kroneckerChain_smallHt,
          kroneckerChain_smoothCoboundary]
  rw [hf, Finsupp.lapply_apply, Finsupp.lapply_apply, Finsupp.lapply_apply] at h2
  rw [Finsupp.sub_apply, Finsupp.sub_apply, h2]
  ring

theorem smallChainHt_mem_chainsIn (hU : ∀ i, IsOpen (U i)) (hcov : ∀ x, ∃ i, x ∈ U i)
    {A : Set M} {k : ℕ} {c : SmoothChain I M k} (hc : c ∈ chainsIn I A k) :
    smallChainHt U hU hcov k c ∈ chainsIn I A (k + 1) := by
  have h : chainsIn I A k ≤ (chainsIn I A (k + 1)).comap (smallChainHt U hU hcov k) := by
    rw [chainsIn, Finsupp.supported_eq_span_single, Submodule.span_le]
    rintro _ ⟨σ, hσ, rfl⟩
    show smallChainHt U hU hcov k (Finsupp.single σ 1) ∈ chainsIn I A (k + 1)
    rw [smallChainHt, Finsupp.linearCombination_single, one_smul]
    refine map_mem_of_mem_supported (affPush σ) (fun w hw => ?_) (affD_stdVert_mem k _)
    rw [affPush_single]
    exact single_mem_chainsIn (fun x => by rw [SmoothSimplex.affComp_apply σ w hw]; exact hσ _) 1
  exact h hc

end SmallChains

/-! ### Excision -/

section Excision

universe u

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type u} [TopologicalSpace M] [ChartedSpace H M]

theorem mk_mem_relCycles_succ {A : Set M} {k : ℕ} (c : SmoothChain I M (k + 1)) :
    (Submodule.Quotient.mk c : RelChain I M A (k + 1)) ∈
        complexCycles (relChainComplex I M A) (k + 1) ↔
      smoothBoundary k c ∈ chainsIn I A k := by
  have h := mem_complexCycles_succ (relChainComplex I M A)
    (c := (Submodule.Quotient.mk c : RelChain I M A (k + 1)))
  rw [relChainComplex_d] at h
  refine h.trans ?_
  change relBoundary A k (Submodule.Quotient.mk c) = 0 ↔ _
  rw [relBoundary_mk, Submodule.Quotient.mk_eq_zero]

theorem mk_mem_range_relBoundary {A : Set M} {k : ℕ} (c : SmoothChain I M k) :
    (Submodule.Quotient.mk c : RelChain I M A k) ∈
        LinearMap.range ((relChainComplex I M A).d (k + 1) k).hom ↔
      ∃ b : SmoothChain I M (k + 1), c - smoothBoundary k b ∈ chainsIn I A k := by
  rw [relChainComplex_d]
  constructor
  · rintro ⟨x, hx⟩
    obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    refine ⟨b, ?_⟩
    change relBoundary A k (Submodule.Quotient.mk b) = Submodule.Quotient.mk c at hx
    rw [relBoundary_mk, Submodule.Quotient.eq] at hx
    rw [← neg_sub]
    exact Submodule.neg_mem _ hx
  · rintro ⟨b, hb⟩
    refine ⟨Submodule.Quotient.mk b, ?_⟩
    change relBoundary A k (Submodule.Quotient.mk b) = Submodule.Quotient.mk c
    rw [relBoundary_mk, Submodule.Quotient.eq, ← neg_sub]
    exact Submodule.neg_mem _ hb

/-- A small chain for the cover `{U, V}` splits into a chain in `U` and a chain in `V`. -/
theorem exists_split_smallChains {U V : Opens M} {k : ℕ} {s : SmoothChain I M k}
    (hs : s ∈ smallChains I (smvFamily U V) k) :
    ∃ sU ∈ chainsIn I (U : Set M) k, ∃ sV ∈ chainsIn I (V : Set M) k, s = sU + sV := by
  classical
  refine ⟨s.filter (fun σ => ∀ x, σ.1 x ∈ U), ?_, s - s.filter (fun σ => ∀ x, σ.1 x ∈ U), ?_,
    by abel⟩
  · rw [chainsIn, Finsupp.mem_supported']
    intro σ hσ
    rw [Finsupp.filter_apply, ite_eq_right_iff]
    exact fun h => absurd h hσ
  · rw [chainsIn, Finsupp.mem_supported']
    intro σ hσ
    rw [Finsupp.sub_apply, Finsupp.filter_apply]
    by_cases hU : ∀ x, σ.1 x ∈ U
    · simp [hU]
    · have hs0 : s σ = 0 := by
        rw [smallChains, Finsupp.mem_supported'] at hs
        refine hs σ fun hsm => ?_
        rcases (isSmall_smvFamily_iff σ).mp hsm with h | h
        · exact hU h
        · exact hσ h
      simp [hs0]

/-- Every `0`-chain is small for a cover. -/
theorem mem_smallChains_zero {ι : Type*} {𝒰 : ι → Set M} (hcov : ∀ x, ∃ i, x ∈ 𝒰 i)
    (s : SmoothChain I M 0) : s ∈ smallChains I 𝒰 0 := by
  rw [smallChains, Finsupp.mem_supported']
  intro σ hσ
  exact absurd (SmoothSimplex.isSmall_zero hcov σ) hσ

/-- Chains of `M` carried by an open set `W` are pushforwards of chains of `W`. -/
theorem exists_smoothChainMap_val_eq {W : Opens M} {k : ℕ} {z : SmoothChain I M k}
    (hz : z ∈ chainsIn I (W : Set M) k) :
    ∃ c : SmoothChain I W k,
      smoothChainMap (Subtype.val : W → M) contMDiff_subtype_val k c = z := by
  have h : chainsIn I (W : Set M) k ≤
      LinearMap.range (smoothChainMap (Subtype.val : W → M) contMDiff_subtype_val k) := by
    rw [chainsIn, Finsupp.supported_eq_span_single, Submodule.span_le]
    rintro _ ⟨σ, hσ, rfl⟩
    refine ⟨Finsupp.single (σ.restrict W hσ) 1, ?_⟩
    rw [smoothChainMap_single]
    congr 1
  exact h hz

theorem smoothChainMap_val_mem_chainsIn {W : Opens M} {k : ℕ} (c : SmoothChain I W k) :
    smoothChainMap (Subtype.val : W → M) contMDiff_subtype_val k c ∈ chainsIn I (W : Set M) k := by
  refine smoothChainMap_mem_chainsIn _ _ (A := Set.univ) (fun x _ => x.2) ?_
  rw [chainsIn, Finsupp.mem_supported']
  intro σ hσ
  exact absurd (fun _ => Set.mem_univ _) hσ

theorem smoothChainMap_val_mem_chainsIn_iff {W : Opens M} {B : Set M} {k : ℕ}
    (c : SmoothChain I W k) :
    smoothChainMap (Subtype.val : W → M) contMDiff_subtype_val k c ∈ chainsIn I B k ↔
      c ∈ chainsIn I {x : W | (x : M) ∈ B} k := by
  constructor
  · intro h
    rw [chainsIn, Finsupp.mem_supported'] at h ⊢
    intro τ hτ
    have h1 := h (τ.pushforward Subtype.val contMDiff_subtype_val) fun hB => hτ fun x => by
      have hx := hB x
      rw [SmoothSimplex.pushforward_apply] at hx
      exact hx
    rw [smoothChainMap, Finsupp.lmapDomain_apply] at h1
    exact (Finsupp.mapDomain_apply_of_injective
      (f := fun σ : SmoothSimplex I W k => σ.pushforward Subtype.val contMDiff_subtype_val)
      SmoothSimplex.toAmbient_injective c τ).symm.trans h1
  · exact fun h => smoothChainMap_mem_chainsIn (Subtype.val : W → M) contMDiff_subtype_val
      (A := {x : W | (x : M) ∈ B}) (fun _ hx => hx) h

/-- **Excision** for smooth singular homology: for open `U, V` covering `M`, the inclusion of
pairs `(V, U ∩ V) → (M, U)` induces isomorphisms on relative homology. -/
theorem relHomologyMap_excision_bijective (U V : Opens M) (hUV : U ⊔ V = ⊤) (k : ℕ) :
    Function.Bijective (relHomologyMap (I := I) (J := I) (Subtype.val : V → M)
      contMDiff_subtype_val (A := {x : V | (x : M) ∈ U}) (B := (U : Set M))
      (fun _ hx => hx) k) := by
  have hU := smvFamily_isOpen U V
  have hcov := smvFamily_cover U V hUV
  have hAB : Set.MapsTo (Subtype.val : V → M) {x : V | (x : M) ∈ U} (U : Set M) := fun _ hx => hx
  refine homologyMap_bijective_of _ k ?_ ?_
  · -- surjectivity
    intro d hd
    obtain ⟨d₀, rfl⟩ := Submodule.Quotient.mk_surjective _ d
    cases k with
    | zero =>
      obtain ⟨sU, hsU, sV, hsV, hsplit⟩ := exists_split_smallChains (mem_smallChains_zero hcov d₀)
      obtain ⟨c₀, hc₀⟩ := exists_smoothChainMap_val_eq hsV
      refine ⟨Submodule.Quotient.mk c₀, by rw [complexCycles_zero]; exact Submodule.mem_top, ?_⟩
      change relChainMap (Subtype.val : V → M) contMDiff_subtype_val hAB 0
        (Submodule.Quotient.mk c₀) - Submodule.Quotient.mk d₀ ∈ _
      rw [relChainMap_mk]
      have heq : smoothChainMap Subtype.val contMDiff_subtype_val 0 c₀ - d₀ -
          smoothBoundary 0 0 = -sU := by
        rw [hc₀, hsplit, map_zero]
        abel
      have hmem := (mk_mem_range_relBoundary (A := (U : Set M))
        (smoothChainMap Subtype.val contMDiff_subtype_val 0 c₀ - d₀)).mpr
          ⟨0, by rw [heq]; exact Submodule.neg_mem _ hsU⟩
      rw [Submodule.Quotient.mk_sub] at hmem
      exact hmem
    | succ j =>
      replace hd := (mk_mem_relCycles_succ d₀).mp hd
      have hs := sub_smallChainHt_mem_smallChains (I := I) (smvFamily U V) hU hcov j d₀
      obtain ⟨sU, hsU, sV, hsV, hsplit⟩ := exists_split_smallChains hs
      obtain ⟨c₀, hc₀⟩ := exists_smoothChainMap_val_eq hsV
      have hV : sV = (d₀ -
          smoothBoundary (j + 1) (smallChainHt (smvFamily U V) hU hcov (j + 1) d₀) -
          smallChainHt (smvFamily U V) hU hcov j (smoothBoundary j d₀)) - sU := by
        rw [hsplit]
        abel
      refine ⟨Submodule.Quotient.mk c₀, ?_, ?_⟩
      · refine (mk_mem_relCycles_succ c₀).mpr ?_
        refine (smoothChainMap_val_mem_chainsIn_iff (W := V) (B := (U : Set M))
          (smoothBoundary j c₀)).mp ?_
        rw [← smoothBoundary_smoothChainMap, hc₀, hV]
        simp only [map_sub, smoothBoundary_smoothBoundary, sub_zero]
        exact Submodule.sub_mem _ (Submodule.sub_mem _ hd (smoothBoundary_mem_chainsIn
          (smallChainHt_mem_chainsIn _ hU hcov hd))) (smoothBoundary_mem_chainsIn hsU)
      · change relChainMap (Subtype.val : V → M) contMDiff_subtype_val hAB (j + 1)
          (Submodule.Quotient.mk c₀) - Submodule.Quotient.mk d₀ ∈ _
        rw [relChainMap_mk]
        have heq : smoothChainMap Subtype.val contMDiff_subtype_val (j + 1) c₀ - d₀ -
            smoothBoundary (j + 1) (-smallChainHt (smvFamily U V) hU hcov (j + 1) d₀) =
            -(smallChainHt (smvFamily U V) hU hcov j (smoothBoundary j d₀) + sU) := by
          rw [hc₀, hV, map_neg]
          abel
        have hmem := (mk_mem_range_relBoundary (A := (U : Set M))
          (smoothChainMap Subtype.val contMDiff_subtype_val (j + 1) c₀ - d₀)).mpr
            ⟨-smallChainHt (smvFamily U V) hU hcov (j + 1) d₀, by
              rw [heq]
              exact Submodule.neg_mem _ (Submodule.add_mem _
                (smallChainHt_mem_chainsIn _ hU hcov hd) hsU)⟩
        rw [Submodule.Quotient.mk_sub] at hmem
        exact hmem
  · -- injectivity
    intro c _ hc
    obtain ⟨c₀, rfl⟩ := Submodule.Quotient.mk_surjective _ c
    change relChainMap (Subtype.val : V → M) contMDiff_subtype_val hAB k
      (Submodule.Quotient.mk c₀) ∈ _ at hc
    rw [relChainMap_mk, mk_mem_range_relBoundary] at hc
    obtain ⟨b, hb⟩ := hc
    refine (mk_mem_range_relBoundary c₀).mpr ?_
    set z := smoothChainMap (Subtype.val : V → M) contMDiff_subtype_val k c₀ with hz
    have hs := sub_smallChainHt_mem_smallChains (I := I) (smvFamily U V) hU hcov k b
    obtain ⟨sU, hsU, sV, hsV, hsplit⟩ := exists_split_smallChains hs
    have hzV : z ∈ chainsIn I (V : Set M) k := smoothChainMap_val_mem_chainsIn c₀
    obtain ⟨b', hb'⟩ := exists_smoothChainMap_val_eq (W := V)
      (Submodule.add_mem _ hsV (smallChainHt_mem_chainsIn _ hU hcov hzV))
    refine ⟨b', ?_⟩
    refine (smoothChainMap_val_mem_chainsIn_iff (W := V) (B := (U : Set M)) _).mp ?_
    rw [map_sub, ← smoothBoundary_smoothChainMap, hb', ← hz]
    have hV : sV = (b - smoothBoundary (k + 1) (smallChainHt (smvFamily U V) hU hcov (k + 1) b) -
        smallChainHt (smvFamily U V) hU hcov k (smoothBoundary k b)) - sU := by
      rw [hsplit]
      abel
    have heq : z - smoothBoundary k (sV + smallChainHt (smvFamily U V) hU hcov k z) =
        (z - smoothBoundary k b) -
          smoothBoundary k (smallChainHt (smvFamily U V) hU hcov k (z - smoothBoundary k b)) +
          smoothBoundary k sU := by
      rw [hV]
      simp only [map_add, map_sub, smoothBoundary_smoothBoundary]
      abel
    rw [heq]
    exact Submodule.add_mem _ (Submodule.sub_mem _ hb (smoothBoundary_mem_chainsIn
      (smallChainHt_mem_chainsIn _ hU hcov hb))) (smoothBoundary_mem_chainsIn hsU)

end Excision

/-! ### Cocycles and classes in a cochain complex of real vector spaces -/

section GenericCohomology

universe u

variable (K : CochainComplex (ModuleCat.{u} ℝ) ℕ)

/-- The cocycles of a cochain complex in degree `k`. -/
def cocomplexCycles (k : ℕ) : Submodule ℝ (K.X k) :=
  LinearMap.ker (K.d k (k + 1)).hom

/-- The cohomology class of a cocycle. -/
def cocomplexCycleClass (k : ℕ) : cocomplexCycles K k →ₗ[ℝ] K.homology k := by
  let incl : ModuleCat.of ℝ (cocomplexCycles K k) ⟶ K.X k :=
    ModuleCat.ofHom (cocomplexCycles K k).subtype
  have hi : incl ≫ K.d k (k + 1) = 0 := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro α
    exact α.property
  exact ((K.liftCycles incl (k + 1) (by simp) hi) ≫ K.homologyπ k).hom

theorem cocomplexCycleClass_homologyι (k : ℕ) (α : cocomplexCycles K k) :
    K.homologyι k (cocomplexCycleClass K k α) = K.pOpcycles k (α : K.X k) := by
  let incl : ModuleCat.of ℝ (cocomplexCycles K k) ⟶ K.X k :=
    ModuleCat.ofHom (cocomplexCycles K k).subtype
  have hi : incl ≫ K.d k (k + 1) = 0 := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro β
    exact β.property
  have h : (K.liftCycles incl (k + 1) (by simp) hi) ≫
      K.homologyπ k ≫ K.homologyι k = incl ≫ K.pOpcycles k := by
    rw [HomologicalComplex.homology_π_ι, ← Category.assoc,
      HomologicalComplex.liftCycles_i]
  exact congrArg (fun f => f α) h

theorem cocomplexCycleClass_surjective (k : ℕ) :
    Function.Surjective (cocomplexCycleClass K k) := by
  intro η
  obtain ⟨z, hz⟩ := (ModuleCat.epi_iff_surjective (K.homologyπ k)).mp inferInstance η
  have hd : K.iCycles k z ∈ cocomplexCycles K k := by
    have h := congrArg (fun f => f z) (K.iCycles_d k (k + 1))
    exact h
  refine ⟨⟨K.iCycles k z, hd⟩, ?_⟩
  apply (ModuleCat.mono_iff_injective (K.homologyι k)).mp inferInstance
  rw [cocomplexCycleClass_homologyι, ← hz]
  exact (congrArg (fun f => f z) (K.homology_π_ι k)).symm

theorem cocomplexCycleClass_eq_zero_iff_succ (k : ℕ) (z : cocomplexCycles K (k + 1)) :
    cocomplexCycleClass K (k + 1) z = 0 ↔
      (z : K.X (k + 1)) ∈ LinearMap.range (K.d k (k + 1)).hom := by
  have hinj : Function.Injective (K.homologyι (k + 1)) :=
    (ModuleCat.mono_iff_injective _).mp inferInstance
  rw [← map_zero (cocomplexCycleClass K (k + 1))]
  refine hinj.eq_iff.symm.trans ?_
  rw [cocomplexCycleClass_homologyι, cocomplexCycleClass_homologyι]
  change (K.sc (k + 1)).pOpcycles (z : K.X (k + 1)) =
    (K.sc (k + 1)).pOpcycles ((0 : cocomplexCycles K (k + 1)) : K.X (k + 1)) ↔ _
  refine (ShortComplex.moduleCat_pOpcycles_eq_iff (K.sc (k + 1)) _ _).trans ?_
  change (z : K.X (k + 1)) - ((0 : cocomplexCycles K (k + 1)) : K.X (k + 1)) ∈
    (K.d ((ComplexShape.up ℕ).prev (k + 1)) (k + 1)).hom.range ↔ _
  rw [CochainComplex.prev_nat_succ, ZeroMemClass.coe_zero, sub_zero]

theorem cocomplexCycleClass_zero_injective : Function.Injective (cocomplexCycleClass K 0) := by
  intro α β hαβ
  have h := congrArg (K.homologyι 0) hαβ
  rw [cocomplexCycleClass_homologyι, cocomplexCycleClass_homologyι] at h
  change (K.sc 0).pOpcycles (α : K.X 0) = (K.sc 0).pOpcycles (β : K.X 0) at h
  have h' : (α : K.X 0) - β ∈ (K.d ((ComplexShape.up ℕ).prev 0) 0).hom.range :=
    (ShortComplex.moduleCat_pOpcycles_eq_iff (K.sc 0) _ _).mp h
  rw [CochainComplex.prev_nat_zero, K.shape 0 0 (by simp), ModuleCat.hom_zero,
    LinearMap.range_zero] at h'
  exact Subtype.ext (sub_eq_zero.mp ((Submodule.mem_bot ℝ).mp h'))

end GenericCohomology

/-! ### Relative cochains and the relative Kronecker pairing -/

section RelCochains

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

variable (I) in
/-- Relative cochains of `(M, A)`: cochains vanishing on simplices with image in `A`. -/
def relCochains (A : Set M) (k : ℕ) : Submodule ℝ (SmoothCochain I M k) where
  carrier := {f | ∀ σ : SmoothSimplex I M k, (∀ x, σ.1 x ∈ A) → f σ = 0}
  add_mem' {f g} hf hg σ hσ := by
    change f σ + g σ = 0
    rw [hf σ hσ, hg σ hσ, add_zero]
  zero_mem' _ _ := rfl
  smul_mem' c f hf σ hσ := by
    change c • f σ = 0
    rw [hf σ hσ, smul_zero]

theorem smoothCoboundary_mem_relCochains {A : Set M} {k : ℕ} {f : SmoothCochain I M k}
    (hf : f ∈ relCochains I A k) : smoothCoboundary k f ∈ relCochains I A (k + 1) := by
  intro σ hσ
  rw [smoothCoboundary_apply]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [hf _ fun x => by rw [SmoothSimplex.face_apply]; exact hσ _, mul_zero]

/-- The relative coboundary. -/
def relCoboundary (A : Set M) (k : ℕ) : relCochains I A k →ₗ[ℝ] relCochains I A (k + 1) :=
  (smoothCoboundary k).restrict fun _ hf => smoothCoboundary_mem_relCochains hf

variable (I M) in
/-- The relative smooth singular cochain complex of `(M, A)`. -/
def relCochainComplex (A : Set M) : CochainComplex (ModuleCat ℝ) ℕ :=
  CochainComplex.of (fun k => ModuleCat.of ℝ (relCochains I A k))
    (fun k => ModuleCat.ofHom ((smoothCoboundary (I := I) (M := M) k).restrict
      fun _ hf => smoothCoboundary_mem_relCochains hf))
    (fun k => by
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro f
      apply Subtype.ext
      exact smoothCoboundary_smoothCoboundary k f.1)

theorem relCochainComplex_d (A : Set M) (k : ℕ) :
    (relCochainComplex I M A).d k (k + 1) = ModuleCat.ofHom ((smoothCoboundary (I := I) (M := M)
      k).restrict fun _ hf => smoothCoboundary_mem_relCochains hf) :=
  CochainComplex.of_d (X := fun k => ModuleCat.of ℝ (relCochains I A k))
    (d := fun k => ModuleCat.ofHom ((smoothCoboundary (I := I) (M := M) k).restrict
      fun _ hf => smoothCoboundary_mem_relCochains hf)) k

variable (I M) in
/-- Relative smooth singular cohomology `H^k(M, A)`. -/
abbrev relCohomology (A : Set M) (k : ℕ) : ModuleCat ℝ :=
  (relCochainComplex I M A).homology k

variable (I M) in
/-- Relative cocycles. -/
abbrev relCocycles (A : Set M) (k : ℕ) : Submodule ℝ (relCochains I A k) :=
  cocomplexCycles (relCochainComplex I M A) k

variable (I M) in
/-- Relative cycles. -/
abbrev relCycles (A : Set M) (k : ℕ) : Submodule ℝ (RelChain I M A k) :=
  complexCycles (relChainComplex I M A) k

/-- The class of a relative cocycle in relative cohomology. -/
def relCocycleClass (A : Set M) (k : ℕ) : relCocycles I M A k →ₗ[ℝ] relCohomology I M A k :=
  cocomplexCycleClass (relCochainComplex I M A) k

/-- The class of a relative cycle in relative homology. -/
def relCycleClass (A : Set M) (k : ℕ) : relCycles I M A k →ₗ[ℝ] relHomology I M A k :=
  complexCycleClass (relChainComplex I M A) k

theorem relCocycleClass_surjective (A : Set M) (k : ℕ) :
    Function.Surjective (relCocycleClass (I := I) (M := M) A k) :=
  cocomplexCycleClass_surjective _ k

theorem relCycleClass_surjective (A : Set M) (k : ℕ) :
    Function.Surjective (relCycleClass (I := I) (M := M) A k) :=
  complexCycleClass_surjective _ k

theorem mem_relCocycles {A : Set M} {k : ℕ} {f : relCochains I A k} :
    f ∈ relCocycles I M A k ↔ relCoboundary A k f = 0 := by
  change ((relCochainComplex I M A).d k (k + 1)).hom f = 0 ↔ _
  rw [relCochainComplex_d]
  rfl

theorem mem_relCycles_succ {A : Set M} {k : ℕ} {x : RelChain I M A (k + 1)} :
    x ∈ relCycles I M A (k + 1) ↔ relBoundary A k x = 0 := by
  have h := mem_complexCycles_succ (relChainComplex I M A) (c := x)
  rw [relChainComplex_d] at h
  exact h

theorem relCycleClass_eq_zero_iff (A : Set M) (k : ℕ) (z : relCycles I M A k) :
    relCycleClass A k z = 0 ↔ ∃ x : RelChain I M A (k + 1), relBoundary A k x = z := by
  have h := complexCycleClass_eq_zero_iff (relChainComplex I M A) k z
  rw [relChainComplex_d] at h
  exact h

theorem relCocycleClass_eq_zero_iff_succ (A : Set M) (k : ℕ) (f : relCocycles I M A (k + 1)) :
    relCocycleClass A (k + 1) f = 0 ↔ ∃ g : relCochains I A k, relCoboundary A k g = f := by
  have h := cocomplexCycleClass_eq_zero_iff_succ (relCochainComplex I M A) k f
  rw [relCochainComplex_d] at h
  exact h

theorem relCocycleClass_zero_injective (A : Set M) :
    Function.Injective (relCocycleClass (I := I) (M := M) A 0) :=
  cocomplexCycleClass_zero_injective _

theorem kroneckerChain_eq_zero_of_mem_relCochains {A : Set M} {k : ℕ} {f : SmoothCochain I M k}
    (hf : f ∈ relCochains I A k) {c : SmoothChain I M k} (hc : c ∈ chainsIn I A k) :
    kroneckerChain I M k f c = 0 := by
  have h : chainsIn I A k ≤ LinearMap.ker (kroneckerChain I M k f) := by
    rw [chainsIn, Finsupp.supported_eq_span_single, Submodule.span_le]
    rintro _ ⟨σ, hσ, rfl⟩
    show kroneckerChain I M k f (Finsupp.single σ 1) = 0
    rw [kroneckerChain_single, hf σ hσ, mul_zero]
  exact h hc

/-- The relative Kronecker evaluation of relative cochains on relative chains. -/
def relKroneckerChain (A : Set M) (k : ℕ) :
    relCochains I A k →ₗ[ℝ] RelChain I M A k →ₗ[ℝ] ℝ where
  toFun f := (chainsIn I A k).liftQ (kroneckerChain I M k f) fun _ hc =>
    LinearMap.mem_ker.mpr (kroneckerChain_eq_zero_of_mem_relCochains f.2 hc)
  map_add' f g := by
    apply Submodule.linearMap_qext
    refine LinearMap.ext fun c => ?_
    simp only [LinearMap.comp_apply, Submodule.mkQ_apply, LinearMap.add_apply,
      Submodule.liftQ_apply, Submodule.coe_add, map_add]
  map_smul' r f := by
    apply Submodule.linearMap_qext
    refine LinearMap.ext fun c => ?_
    simp only [LinearMap.comp_apply, Submodule.mkQ_apply, LinearMap.smul_apply,
      Submodule.liftQ_apply, Submodule.coe_smul, map_smul, RingHom.id_apply]

theorem relKroneckerChain_mk (A : Set M) (k : ℕ) (f : relCochains I A k)
    (c : SmoothChain I M k) :
    relKroneckerChain A k f (Submodule.Quotient.mk c) = kroneckerChain I M k f c :=
  rfl

/-- Adjointness of the relative coboundary and boundary. -/
theorem relKroneckerChain_relCoboundary (A : Set M) (k : ℕ) (f : relCochains I A k)
    (x : RelChain I M A (k + 1)) :
    relKroneckerChain A (k + 1) (relCoboundary A k f) x =
      relKroneckerChain A k f (relBoundary A k x) := by
  obtain ⟨c, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  have h1 : ((relCoboundary A k f : relCochains I A (k + 1)) : SmoothCochain I M (k + 1)) =
      smoothCoboundary k (f : SmoothCochain I M k) := rfl
  rw [relBoundary_mk, relKroneckerChain_mk, relKroneckerChain_mk, h1,
    kroneckerChain_smoothCoboundary]

/-- The relative Kronecker evaluation of relative cocycles on relative cycles. -/
def relKroneckerCocycle (A : Set M) (k : ℕ) :
    relCocycles I M A k →ₗ[ℝ] relCycles I M A k →ₗ[ℝ] ℝ :=
  ((relKroneckerChain A k).comp (relCocycles I M A k).subtype).compl₂ (relCycles I M A k).subtype

theorem relKroneckerCocycle_apply (A : Set M) (k : ℕ) (f : relCocycles I M A k)
    (z : relCycles I M A k) :
    relKroneckerCocycle A k f z =
      relKroneckerChain A k (f : relCochains I A k) (z : RelChain I M A k) :=
  rfl

theorem relKroneckerCocycle_eq_zero_of_class_eq_zero (A : Set M) (k : ℕ)
    (f : relCocycles I M A k) (z : relCycles I M A k) (hz : relCycleClass A k z = 0) :
    relKroneckerCocycle A k f z = 0 := by
  obtain ⟨x, hx⟩ := (relCycleClass_eq_zero_iff A k z).mp hz
  rw [relKroneckerCocycle_apply, ← hx, ← relKroneckerChain_relCoboundary,
    mem_relCocycles.mp f.2, map_zero, LinearMap.zero_apply]

/-- The functional on relative homology defined by a relative cocycle. -/
def relKroneckerHomology (A : Set M) (k : ℕ) (f : relCocycles I M A k) :
    Module.Dual ℝ (relHomology I M A k) :=
  descSurjective (A := relCycles I M A k) (B := relHomology I M A k) (C := ℝ)
    (relCycleClass A k) (relCycleClass_surjective A k) (relKroneckerCocycle A k f)
    (relKroneckerCocycle_eq_zero_of_class_eq_zero A k f)

theorem relKroneckerHomology_apply (A : Set M) (k : ℕ) (f : relCocycles I M A k)
    (z : relCycles I M A k) :
    relKroneckerHomology A k f (relCycleClass A k z) =
      relKroneckerChain A k (f : relCochains I A k) (z : RelChain I M A k) := by
  rw [relKroneckerHomology, descSurjective_apply, relKroneckerCocycle_apply]

/-- `relKroneckerHomology` as a linear map in the relative cocycle. -/
def relKroneckerHomologyLinear (A : Set M) (k : ℕ) :
    relCocycles I M A k →ₗ[ℝ] Module.Dual ℝ (relHomology I M A k) where
  toFun := relKroneckerHomology A k
  map_add' f g := by
    refine LinearMap.ext fun h => ?_
    obtain ⟨z, rfl⟩ := relCycleClass_surjective A k h
    rw [LinearMap.add_apply, relKroneckerHomology_apply, relKroneckerHomology_apply,
      relKroneckerHomology_apply, Submodule.coe_add, map_add, LinearMap.add_apply]
  map_smul' c f := by
    refine LinearMap.ext fun h => ?_
    obtain ⟨z, rfl⟩ := relCycleClass_surjective A k h
    rw [LinearMap.smul_apply, relKroneckerHomology_apply, relKroneckerHomology_apply,
      Submodule.coe_smul, map_smul, LinearMap.smul_apply, RingHom.id_apply]

theorem relKroneckerHomologyLinear_eq_zero_of_class_eq_zero (A : Set M) (k : ℕ)
    (f : relCocycles I M A k) (hf : relCocycleClass A k f = 0) :
    relKroneckerHomologyLinear A k f = 0 := by
  refine LinearMap.ext fun h => ?_
  obtain ⟨z, rfl⟩ := relCycleClass_surjective A k h
  rw [LinearMap.zero_apply]
  change relKroneckerHomology A k f _ = 0
  rw [relKroneckerHomology_apply]
  cases k with
  | zero =>
    have h0 : f = 0 := relCocycleClass_zero_injective A (hf.trans (map_zero _).symm)
    rw [h0, ZeroMemClass.coe_zero, map_zero, LinearMap.zero_apply]
  | succ j =>
    obtain ⟨g, hg⟩ := (relCocycleClass_eq_zero_iff_succ A j f).mp hf
    rw [← hg, relKroneckerChain_relCoboundary, mem_relCycles_succ.mp z.2, map_zero]

variable (I M) in
/-- **The relative Kronecker pairing** `H^k(M, A) → (H_k(M, A))^*`. -/
def relKroneckerPairing (A : Set M) (k : ℕ) :
    relCohomology I M A k →ₗ[ℝ] Module.Dual ℝ (relHomology I M A k) :=
  descSurjective (A := relCocycles I M A k) (B := relCohomology I M A k)
    (C := Module.Dual ℝ (relHomology I M A k))
    (relCocycleClass A k) (relCocycleClass_surjective A k)
    (relKroneckerHomologyLinear A k) (relKroneckerHomologyLinear_eq_zero_of_class_eq_zero A k)

theorem relKroneckerPairing_apply (A : Set M) (k : ℕ) (f : relCocycles I M A k)
    (z : relCycles I M A k) :
    relKroneckerPairing I M A k (relCocycleClass A k f) (relCycleClass A k z) =
      relKroneckerChain A k (f : relCochains I A k) (z : RelChain I M A k) := by
  rw [relKroneckerPairing, descSurjective_apply]
  exact relKroneckerHomology_apply A k f z

end RelCochains

/-! ### The long exact sequence with the homology of an open subset -/

section OpenPair

universe u

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type u} [TopologicalSpace M] [ChartedSpace H M]

theorem smoothChainMap_val_injective (A : Opens M) (k : ℕ) :
    Function.Injective (smoothChainMap (I := I) (J := I) (Subtype.val : A → M)
      contMDiff_subtype_val k) :=
  Finsupp.mapDomain_injective
    (f := fun σ : SmoothSimplex I A k => σ.pushforward Subtype.val contMDiff_subtype_val)
    SmoothSimplex.toAmbient_injective

/-- Chains of an open subset `A` are the chains of `M` carried by `A`. -/
def openChainsEquiv (A : Opens M) (k : ℕ) :
    SmoothChain I A k ≃ₗ[ℝ] chainsIn I (A : Set M) k :=
  LinearEquiv.ofBijective
    ((smoothChainMap (Subtype.val : A → M) contMDiff_subtype_val k).codRestrict
      (chainsIn I (A : Set M) k) smoothChainMap_val_mem_chainsIn)
    ⟨fun _ _ h => smoothChainMap_val_injective A k (congrArg Subtype.val h), fun z =>
      let ⟨c, hc⟩ := exists_smoothChainMap_val_eq z.2
      ⟨c, Subtype.ext hc⟩⟩

theorem openChainsEquiv_apply (A : Opens M) (k : ℕ) (c : SmoothChain I A k) :
    (openChainsEquiv A k c : SmoothChain I M k) =
      smoothChainMap (Subtype.val : A → M) contMDiff_subtype_val k c :=
  rfl

variable (I) in
/-- The chain complex of an open subset `A` is isomorphic to the subcomplex of chains of `M`
carried by `A`. -/
def openChainsIso (A : Opens M) : smoothChainComplex I A ≅ chainsInComplex I M (A : Set M) :=
  HomologicalComplex.Hom.isoOfComponents (fun k => (openChainsEquiv A k).toModuleIso)
    fun i j hij => by
      have hj : j + 1 = i := hij
      subst hj
      rw [smoothChainComplex_d, chainsInComplex_d]
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro c
      apply Subtype.ext
      exact smoothBoundary_smoothChainMap _ _ j c

variable (I) in
/-- `H_k(A)` (`= smoothSingularHomology I A k`) is the homology of the chains of `M` carried by
`A`. -/
def openHomologyIso (A : Opens M) (k : ℕ) :
    (smoothChainComplex I A).homology k ≅ (chainsInComplex I M (A : Set M)).homology k :=
  (HomologicalComplex.homologyFunctor (ModuleCat ℝ) (ComplexShape.down ℕ) k).mapIso
    (openChainsIso I A)

variable (I) in
/-- The inclusion `C(A) → C(M)` of an open subset, as a map of complexes. -/
def openInclusionHom (A : Opens M) : smoothChainComplex I A ⟶ smoothChainComplex I M :=
  (openChainsIso I A).hom ≫ chainsInInclusion I M A

variable (I) in
/-- The connecting map `H_{k+1}(M, A) → H_k(A)` of the long exact sequence of an open pair. -/
def relConnectingOpen (A : Opens M) (k : ℕ) :
    relHomology I M A (k + 1) ⟶ (smoothChainComplex I A).homology k :=
  relConnecting I M A k ≫ (openHomologyIso I A k).inv

theorem homologyMap_openInclusionHom (A : Opens M) (k : ℕ) :
    HomologicalComplex.homologyMap (openInclusionHom I A) k =
      (openHomologyIso I A k).hom ≫
        HomologicalComplex.homologyMap (chainsInInclusion I M A) k := by
  rw [openInclusionHom, HomologicalComplex.homologyMap_comp]
  rfl

theorem relConnectingOpen_comp (A : Opens M) (k : ℕ) :
    relConnectingOpen I A k ≫ HomologicalComplex.homologyMap (openInclusionHom I A) k = 0 := by
  rw [homologyMap_openInclusionHom, relConnectingOpen, Category.assoc, Iso.inv_hom_id_assoc]
  exact (relShortComplex_shortExact (I := I) (M := M) A).δ_comp (k + 1) k (by simp)

theorem homologyMap_openInclusionHom_comp (A : Opens M) (k : ℕ) :
    HomologicalComplex.homologyMap (openInclusionHom I A) k ≫
      HomologicalComplex.homologyMap (relProjection I M A) k = 0 := by
  rw [homologyMap_openInclusionHom, Category.assoc, ← HomologicalComplex.homologyMap_comp,
    chainsInInclusion_comp_relProjection, HomologicalComplex.homologyMap_zero,
    Limits.comp_zero]

theorem homologyMap_relProjection_comp_relConnectingOpen (A : Opens M) (k : ℕ) :
    HomologicalComplex.homologyMap (relProjection I M A) (k + 1) ≫ relConnectingOpen I A k = 0 := by
  rw [relConnectingOpen, ← Category.assoc,
    show HomologicalComplex.homologyMap (relProjection I M A) (k + 1) ≫ relConnecting I M A k = 0
      from (relShortComplex_shortExact (I := I) (M := M) A).comp_δ (k + 1) k (by simp),
    Limits.zero_comp]

/-- Exactness at `H_k(A)`: `H_{k+1}(M, A) → H_k(A) → H_k(M)`. -/
theorem openPair_exact_connecting (A : Opens M) (k : ℕ) :
    (ShortComplex.mk (relConnectingOpen I A k)
      (HomologicalComplex.homologyMap (openInclusionHom I A) k)
      (relConnectingOpen_comp A k)).Exact := by
  have h := relHomology_exact_connecting (I := I) (M := M) (A : Set M) k
  refine exact_mk_of_iso₂ (openHomologyIso I A k).symm h ?_ ?_
  · rw [Iso.symm_hom]
    rfl
  · rw [Iso.symm_inv]
    exact homologyMap_openInclusionHom A k

/-- Exactness at `H_k(M)`: `H_k(A) → H_k(M) → H_k(M, A)`. -/
theorem openPair_exact_middle (A : Opens M) (k : ℕ) :
    (ShortComplex.mk (HomologicalComplex.homologyMap (openInclusionHom I A) k)
      (HomologicalComplex.homologyMap (relProjection I M A) k)
      (homologyMap_openInclusionHom_comp A k)).Exact := by
  have h := relHomology_exact_middle (I := I) (M := M) (A : Set M) k
  exact exact_mk_of_iso₁ (openHomologyIso I A k) h (homologyMap_openInclusionHom A k)

/-- Exactness at `H_{k+1}(M, A)`: `H_{k+1}(M) → H_{k+1}(M, A) → H_k(A)`. -/
theorem openPair_exact_relative (A : Opens M) (k : ℕ) :
    (ShortComplex.mk (HomologicalComplex.homologyMap (relProjection I M A) (k + 1))
      (relConnectingOpen I A k)
      (homologyMap_relProjection_comp_relConnectingOpen A k)).Exact := by
  have h := relHomology_exact_relative (I := I) (M := M) (A : Set M) k
  refine exact_mk_of_iso₃ (openHomologyIso I A k).symm h ?_
  rw [Iso.symm_hom]
  rfl

end OpenPair

/-! ### Relative universal coefficients over `ℝ` -/

section RelUCT

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- Relative cochains are the dual of relative chains (surjectivity). -/
theorem relKroneckerChain_surjective (A : Set M) (k : ℕ) :
    Function.Surjective (relKroneckerChain (I := I) (M := M) A k) := by
  intro L
  obtain ⟨f, hf⟩ := kroneckerChain_surjective (I := I) (M := M) k (L.comp (chainsIn I A k).mkQ)
  have hfA : f ∈ relCochains I A k := by
    intro σ hσ
    have h1 := LinearMap.congr_fun hf (Finsupp.single σ 1)
    rw [kroneckerChain_single, one_mul, LinearMap.comp_apply, Submodule.mkQ_apply,
      (Submodule.Quotient.mk_eq_zero _).mpr (single_mem_chainsIn hσ 1), map_zero] at h1
    exact h1
  refine ⟨⟨f, hfA⟩, ?_⟩
  apply Submodule.linearMap_qext
  refine LinearMap.ext fun c => ?_
  exact LinearMap.congr_fun hf c

/-- Relative cochains are the dual of relative chains (injectivity). -/
theorem relKroneckerChain_injective (A : Set M) (k : ℕ) :
    Function.Injective (relKroneckerChain (I := I) (M := M) A k) := by
  intro f g h
  apply Subtype.ext
  apply kroneckerChain_injective k
  refine LinearMap.ext fun c => ?_
  exact LinearMap.congr_fun h (Submodule.Quotient.mk c)

theorem relCycles_zero_mem {A : Set M} (x : RelChain I M A 0) : x ∈ relCycles I M A 0 := by
  change ((relChainComplex I M A).d 0 ((ComplexShape.down ℕ).next 0)).hom x = 0
  rw [ChainComplex.next_nat_zero, (relChainComplex I M A).shape 0 0 (by simp)]
  rfl

theorem relBoundary_mem_relCycles {A : Set M} {k : ℕ} (x : RelChain I M A (k + 1)) :
    relBoundary A k x ∈ relCycles I M A k := by
  have h := d_mem_complexCycles (relChainComplex I M A) k x
  rw [relChainComplex_d] at h
  exact h

theorem relKroneckerPairing_injective (A : Set M) (k : ℕ) :
    Function.Injective (relKroneckerPairing I M A k) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro x hx
  obtain ⟨f, rfl⟩ := relCocycleClass_surjective A k x
  have hf : ∀ z : relCycles I M A k,
      relKroneckerChain A k (f : relCochains I A k) (z : RelChain I M A k) = 0 := by
    intro z
    have h1 := LinearMap.congr_fun hx (relCycleClass A k z)
    rw [relKroneckerPairing_apply, LinearMap.zero_apply] at h1
    exact h1
  cases k with
  | zero =>
    have h0 : (f : relCochains I A 0) = 0 :=
      relKroneckerChain_injective A 0 (LinearMap.ext fun x => by
        rw [map_zero, LinearMap.zero_apply]
        exact hf ⟨x, relCycles_zero_mem x⟩)
    have hf0 : f = 0 := Subtype.ext h0
    rw [hf0, map_zero]
  | succ j =>
    have hker : LinearMap.ker (relBoundary (I := I) A j) ≤
        LinearMap.ker (relKroneckerChain A (j + 1) (f : relCochains I A (j + 1))) :=
      fun x hx => LinearMap.mem_ker.mpr (hf ⟨x, mem_relCycles_succ.mpr (LinearMap.mem_ker.mp hx)⟩)
    let L' : LinearMap.range (relBoundary (I := I) A j) →ₗ[ℝ] ℝ :=
      ((LinearMap.ker (relBoundary A j)).liftQ
        (relKroneckerChain A (j + 1) (f : relCochains I A (j + 1))) hker).comp
          (relBoundary A j).quotKerEquivRange.symm.toLinearMap
    obtain ⟨G, hG⟩ := LinearMap.exists_extend L'
    obtain ⟨g, rfl⟩ := relKroneckerChain_surjective (I := I) (M := M) A j G
    have hg : relCoboundary A j g = (f : relCochains I A (j + 1)) := by
      refine relKroneckerChain_injective A (j + 1) (LinearMap.ext fun x => ?_)
      rw [relKroneckerChain_relCoboundary]
      have h1 := LinearMap.congr_fun hG ⟨relBoundary A j x, LinearMap.mem_range_self _ x⟩
      rw [LinearMap.comp_apply] at h1
      refine h1.trans ?_
      simp only [L', LinearMap.comp_apply, LinearEquiv.coe_coe,
        LinearMap.quotKerEquivRange_symm_apply_image, Submodule.mkQ_apply,
        Submodule.liftQ_apply]
    exact (relCocycleClass_eq_zero_iff_succ A j f).mpr ⟨g, hg⟩

theorem relKroneckerPairing_surjective (A : Set M) (k : ℕ) :
    Function.Surjective (relKroneckerPairing I M A k) := by
  intro φ
  obtain ⟨G, hG⟩ := LinearMap.exists_extend (φ.comp (relCycleClass (I := I) (M := M) A k))
  obtain ⟨g, rfl⟩ := relKroneckerChain_surjective (I := I) (M := M) A k G
  have hg : relCoboundary A k g = 0 := by
    refine relKroneckerChain_injective A (k + 1) (LinearMap.ext fun x => ?_)
    rw [relKroneckerChain_relCoboundary, map_zero, LinearMap.zero_apply]
    have h1 := LinearMap.congr_fun hG ⟨relBoundary A k x, relBoundary_mem_relCycles x⟩
    rw [LinearMap.comp_apply, LinearMap.comp_apply] at h1
    have h2 : relCycleClass A k ⟨relBoundary A k x, relBoundary_mem_relCycles x⟩ = 0 :=
      (relCycleClass_eq_zero_iff A k _).mpr ⟨x, rfl⟩
    rw [h2, map_zero] at h1
    exact h1
  refine ⟨relCocycleClass A k ⟨g, mem_relCocycles.mpr hg⟩, LinearMap.ext fun h => ?_⟩
  obtain ⟨z, rfl⟩ := relCycleClass_surjective A k h
  rw [relKroneckerPairing_apply]
  exact LinearMap.congr_fun hG z

variable (I M) in
/-- **Relative universal coefficients over `ℝ`**: `H^k(M, A) ≅ (H_k(M, A))^*` via the relative
Kronecker pairing. -/
def relKroneckerPairingEquiv (A : Set M) (k : ℕ) :
    relCohomology I M A k ≃ₗ[ℝ] Module.Dual ℝ (relHomology I M A k) :=
  LinearEquiv.ofBijective (relKroneckerPairing I M A k)
    ⟨relKroneckerPairing_injective A k, relKroneckerPairing_surjective A k⟩

end RelUCT

/-! ### Naturality of relative cohomology and of the relative pairing; excision in cohomology -/

section RelCohomologyNaturality

universe u

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type u} [TopologicalSpace N] [ChartedSpace H' N]

theorem homCochainPullback_mem_relCochains (f : M → N) (hf : ContMDiff I J ∞ f) {A : Set M}
    {B : Set N} (hAB : Set.MapsTo f A B) {k : ℕ} {g : SmoothCochain J N k}
    (hg : g ∈ relCochains J B k) : homCochainPullback f hf k g ∈ relCochains I A k := by
  intro σ hσ
  rw [homCochainPullback_apply]
  exact hg _ fun x => by rw [SmoothSimplex.pushforward_apply]; exact hAB (hσ x)

/-- Pullback of relative cochains along a map of pairs. -/
def relCochainPullback (f : M → N) (hf : ContMDiff I J ∞ f) {A : Set M} {B : Set N}
    (hAB : Set.MapsTo f A B) (k : ℕ) : relCochains J B k →ₗ[ℝ] relCochains I A k :=
  (homCochainPullback f hf k).restrict fun _ hg => homCochainPullback_mem_relCochains f hf hAB hg

theorem relCoboundary_relCochainPullback (f : M → N) (hf : ContMDiff I J ∞ f) {A : Set M}
    {B : Set N} (hAB : Set.MapsTo f A B) (k : ℕ) (g : relCochains J B k) :
    relCoboundary A k (relCochainPullback f hf hAB k g) =
      relCochainPullback f hf hAB (k + 1) (relCoboundary B k g) :=
  Subtype.ext (smoothCoboundary_homCochainPullback f hf k g)

theorem relKroneckerChain_relCochainPullback (f : M → N) (hf : ContMDiff I J ∞ f) {A : Set M}
    {B : Set N} (hAB : Set.MapsTo f A B) (k : ℕ) (g : relCochains J B k)
    (x : RelChain I M A k) :
    relKroneckerChain A k (relCochainPullback f hf hAB k g) x =
      relKroneckerChain B k g (relChainMap f hf hAB k x) := by
  obtain ⟨c, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  rw [relChainMap_mk, relKroneckerChain_mk, relKroneckerChain_mk]
  exact kroneckerChain_smoothCochainPullback f hf k g c

/-- Pullback of relative cocycles. -/
def relCocyclesPullback (f : M → N) (hf : ContMDiff I J ∞ f) {A : Set M} {B : Set N}
    (hAB : Set.MapsTo f A B) (k : ℕ) : relCocycles J N B k →ₗ[ℝ] relCocycles I M A k :=
  (relCochainPullback f hf hAB k).restrict fun g hg => mem_relCocycles.mpr (by
    rw [relCoboundary_relCochainPullback, mem_relCocycles.mp hg, map_zero])

theorem relChainMap_mem_relCycles (f : M → N) (hf : ContMDiff I J ∞ f) {A : Set M} {B : Set N}
    (hAB : Set.MapsTo f A B) (k : ℕ) (z : relCycles I M A k) :
    relChainMap f hf hAB k (z : RelChain I M A k) ∈ relCycles J N B k :=
  complexCycles_map (relChainHom f hf hAB) k z.2

theorem relHomologyMap_relCycleClass (f : M → N) (hf : ContMDiff I J ∞ f) {A : Set M}
    {B : Set N} (hAB : Set.MapsTo f A B) (k : ℕ) (z : relCycles I M A k) :
    relHomologyMap f hf hAB k (relCycleClass A k z) =
      relCycleClass B k ⟨relChainMap f hf hAB k z, relChainMap_mem_relCycles f hf hAB k z⟩ :=
  homologyMap_complexCycleClass (relChainHom f hf hAB) k z

theorem relCocycleClass_relCocyclesPullback_eq_zero (f : M → N) (hf : ContMDiff I J ∞ f)
    {A : Set M} {B : Set N} (hAB : Set.MapsTo f A B) (k : ℕ) (g : relCocycles J N B k)
    (hg : relCocycleClass B k g = 0) :
    relCocycleClass A k (relCocyclesPullback f hf hAB k g) = 0 := by
  apply relKroneckerPairing_injective A k
  rw [map_zero]
  refine LinearMap.ext fun h => ?_
  obtain ⟨z, rfl⟩ := relCycleClass_surjective A k h
  rw [relKroneckerPairing_apply, LinearMap.zero_apply]
  have h1 := relKroneckerPairing_apply B k g ⟨_, relChainMap_mem_relCycles f hf hAB k z⟩
  rw [hg, map_zero, LinearMap.zero_apply] at h1
  exact (relKroneckerChain_relCochainPullback f hf hAB k g z).trans h1.symm

/-- The map induced on relative cohomology by a map of pairs. -/
def relCohomologyMap (f : M → N) (hf : ContMDiff I J ∞ f) {A : Set M} {B : Set N}
    (hAB : Set.MapsTo f A B) (k : ℕ) : relCohomology J N B k →ₗ[ℝ] relCohomology I M A k :=
  descSurjective (A := relCocycles J N B k) (B := relCohomology J N B k)
    (C := relCohomology I M A k) (relCocycleClass B k) (relCocycleClass_surjective B k)
    ((relCocycleClass A k).comp (relCocyclesPullback f hf hAB k))
    (relCocycleClass_relCocyclesPullback_eq_zero f hf hAB k)

theorem relCohomologyMap_relCocycleClass (f : M → N) (hf : ContMDiff I J ∞ f) {A : Set M}
    {B : Set N} (hAB : Set.MapsTo f A B) (k : ℕ) (g : relCocycles J N B k) :
    relCohomologyMap f hf hAB k (relCocycleClass B k g) =
      relCocycleClass A k (relCocyclesPullback f hf hAB k g) := by
  rw [relCohomologyMap, descSurjective_apply, LinearMap.comp_apply]

/-- **Naturality of the relative Kronecker pairing**: `⟨f^* x, h⟩ = ⟨x, f_* h⟩`. -/
theorem relKroneckerPairing_relCohomologyMap (f : M → N) (hf : ContMDiff I J ∞ f) {A : Set M}
    {B : Set N} (hAB : Set.MapsTo f A B) (k : ℕ) (x : relCohomology J N B k)
    (h : relHomology I M A k) :
    relKroneckerPairing I M A k (relCohomologyMap f hf hAB k x) h =
      relKroneckerPairing J N B k x (relHomologyMap f hf hAB k h) := by
  obtain ⟨g, rfl⟩ := relCocycleClass_surjective B k x
  obtain ⟨z, rfl⟩ := relCycleClass_surjective A k h
  rw [relCohomologyMap_relCocycleClass, relHomologyMap_relCycleClass, relKroneckerPairing_apply,
    relKroneckerPairing_apply]
  exact relKroneckerChain_relCochainPullback f hf hAB k g z

end RelCohomologyNaturality

section CohomologyExcision

universe u

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type u} [TopologicalSpace M] [ChartedSpace H M]

/-- **Excision in relative cohomology**: for open `U, V` covering `M`, restriction along the
inclusion of pairs `(V, U ∩ V) → (M, U)` is an isomorphism `H^k(M, U) → H^k(V, U ∩ V)`. -/
theorem relCohomologyMap_excision_bijective (U V : Opens M) (hUV : U ⊔ V = ⊤) (k : ℕ) :
    Function.Bijective (relCohomologyMap (I := I) (J := I) (Subtype.val : V → M)
      contMDiff_subtype_val (A := {x : V | (x : M) ∈ U}) (B := (U : Set M))
      (fun _ hx => hx) k) := by
  have hG := relHomologyMap_excision_bijective (I := I) U V hUV k
  let eG := LinearEquiv.ofBijective (relHomologyMap (I := I) (J := I) (Subtype.val : V → M)
    contMDiff_subtype_val (A := {x : V | (x : M) ∈ U}) (B := (U : Set M))
    (fun _ hx => hx) k).hom hG
  let eM := relKroneckerPairingEquiv I M (U : Set M) k
  let eV := relKroneckerPairingEquiv I V {x : V | (x : M) ∈ U} k
  have key : ∀ x, relCohomologyMap (I := I) (J := I) (Subtype.val : V → M)
      contMDiff_subtype_val (A := {x : V | (x : M) ∈ U}) (B := (U : Set M))
      (fun _ hx => hx) k x = eV.symm (eG.dualMap (eM x)) := by
    intro x
    apply eV.injective
    rw [LinearEquiv.apply_symm_apply]
    refine LinearMap.ext fun h => ?_
    exact relKroneckerPairing_relCohomologyMap _ _ _ k x h
  have hfun : ⇑(relCohomologyMap (I := I) (J := I) (Subtype.val : V → M)
      contMDiff_subtype_val (A := {x : V | (x : M) ∈ U}) (B := (U : Set M))
      (fun _ hx => hx) k) = ⇑(eM.trans (eG.dualMap.trans eV.symm)) := funext key
  rw [hfun]
  exact LinearEquiv.bijective _

end CohomologyExcision

end IndexTheory.DeRham
