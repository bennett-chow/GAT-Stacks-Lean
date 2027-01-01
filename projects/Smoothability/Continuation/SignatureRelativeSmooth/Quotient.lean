import Continuation.SignatureSmoothMayerVietoris.ChainExact
import Mathlib.Algebra.Homology.HomologySequenceLemmas


/-! Smooth chains relative to a subset and the quotient homology sequence. -/
noncomputable section

open Manifold DifferentialGeometry CategoryTheory TopologicalSpace
open scoped Manifold ContDiff

namespace IndexTheory.DeRham

section Relative

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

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
      change ModuleCat.ofHom (relBoundary A (k + 1)) ≫ ModuleCat.ofHom (relBoundary A k) = 0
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

end IndexTheory.DeRham
