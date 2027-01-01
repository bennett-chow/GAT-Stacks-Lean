import IndexTheory.Topology.LefschetzBoundarySignature
import IndexTheory.DeRham.SingularFundamentalClass
import DifferentialGeometry.Topology.Homology.SimplexBoundarySphereGenerator
import DifferentialGeometry.Topology.Homology.SimplexLocalHomology
import DifferentialGeometry.Topology.Homology.SimplexBoundaryFilling

/-!
# The canonical relative fundamental class and the boundary signature

The positive local generator of `H₄(ℝ⁴, ℝ⁴ ∖ 0; ℤ)` is the class of the positively oriented
standard simplex (local degree one). From it, an orientation of a compact smooth four-manifold
with boundary determines a canonical integral and real relative fundamental class, characterized
by its local images: at every positively oriented ball its image is the oriented local class, and
uniqueness holds over `ℝ`. Reversing the orientation negates the class. With empty boundary the
real class is the ordinary singular fundamental class. `boundarySignature o` is the signature of
the nondegenerate symmetric cup pairing on `range(H²(K, ∂K; ℝ) → H²(K; ℝ))` against this class,
and it changes sign with the orientation.
-/
universe u

open scoped Manifold ContDiff Topology
open AlgebraicTopology

noncomputable section

namespace IndexTheory.DeRham

open CategoryTheory
open DifferentialGeometry.Topology
open scoped Simplicial

section PrivateHelpers

variable {X : SSet.{u}}

private theorem ssetChainCoeffMap_ι (g : ℝ →+ ℝ) {k : ℕ} (σ : X _⦋k⦌) (a : ℝ) :
    ssetChainCoeffMap g k (X.ιChainComplex (R := ModuleCat.of ℝ (ULift.{u} ℝ)) σ (ULift.up a)) =
      X.ιChainComplex (R := ModuleCat.of ℝ (ULift.{u} ℝ)) σ (ULift.up (g a)) := by
  rw [← ssetChainRepr_symm_single, ← ssetChainRepr_symm_single]
  simp [ssetChainCoeffMap]

/-- The Hamel basis of `ℝ` over `ℚ` used for coefficient decomposition. -/
private abbrev hamel : Module.Basis (Module.Basis.ofVectorSpaceIndex ℚ ℝ) ℚ ℝ :=
  Module.Basis.ofVectorSpace ℚ ℝ

/-- The `i`-th rational Hamel coordinate, viewed as an additive map `ℝ → ℝ`. -/
private def hamelCoord (i : Module.Basis.ofVectorSpaceIndex ℚ ℝ) : ℝ →+ ℝ :=
  (algebraMap ℚ ℝ).toAddMonoidHom.comp
    ((Finsupp.lapply i).comp hamel.repr.toLinearMap).toAddMonoidHom

private theorem hamelCoord_apply (i : Module.Basis.ofVectorSpaceIndex ℚ ℝ) (x : ℝ) :
    hamelCoord i x = ((hamel.repr x i : ℚ) : ℝ) := rfl

private theorem sum_hamelCoord (x : ℝ) (S : Finset (Module.Basis.ofVectorSpaceIndex ℚ ℝ))
    (hS : (hamel.repr x).support ⊆ S) :
    ∑ i ∈ S, hamel i * hamelCoord i x = x := by
  have h := hamel.linearCombination_repr x
  rw [Finsupp.linearCombination_apply, Finsupp.sum_of_support_subset _ hS _
    (fun i _ => zero_smul ℚ (hamel i))] at h
  refine Eq.trans ?_ h
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hamelCoord_apply, Rat.smul_def, mul_comm]

/-- Every real chain is a finite real combination of its rational Hamel-coordinate chains. -/
private theorem exists_hamel_decomposition {k : ℕ} (z : (ssetChains X).X k) :
    ∃ S : Finset (Module.Basis.ofVectorSpaceIndex ℚ ℝ),
      z = ∑ i ∈ S, hamel i • ssetChainCoeffMap (hamelCoord i) k z := by
  let S := (ssetChainRepr X k z).support.biUnion
    (fun σ => (hamel.repr (ssetChainRepr X k z σ)).support)
  refine ⟨S, (ssetChainRepr X k).injective ?_⟩
  ext σ
  rw [map_sum, Finsupp.finsetSum_apply]
  simp only [map_smul, Finsupp.smul_apply, smul_eq_mul, ssetChainRepr_ssetChainCoeffMap]
  refine (sum_hamelCoord _ S ?_).symm
  by_cases hσ : σ ∈ (ssetChainRepr X k z).support
  · exact Finset.subset_biUnion_of_mem
      (fun σ => (hamel.repr (ssetChainRepr X k z σ)).support) hσ
  · rw [Finsupp.notMem_support_iff.mp hσ, map_zero, Finsupp.support_zero]
    exact Finset.empty_subset _

/-- A Hamel-coordinate chain becomes an integer chain after clearing denominators. -/
private theorem exists_integral_multiple {k : ℕ} (z : (ssetChains X).X k)
    (i : Module.Basis.ofVectorSpaceIndex ℚ ℝ) :
    ∃ N : ℕ, N ≠ 0 ∧ ∀ σ, ∃ n : ℤ,
      ssetChainRepr X k ((N : ℝ) • ssetChainCoeffMap (hamelCoord i) k z) σ = n := by
  let q : X _⦋k⦌ → ℚ := fun σ => hamel.repr (ssetChainRepr X k z σ) i
  let N : ℕ := ∏ σ ∈ (ssetChainRepr X k z).support, (q σ).den
  refine ⟨N, Finset.prod_ne_zero_iff.mpr fun σ _ => (q σ).den_nz, fun σ => ?_⟩
  rw [map_smul, Finsupp.smul_apply, ssetChainRepr_ssetChainCoeffMap, hamelCoord_apply,
    smul_eq_mul]
  by_cases hσ : σ ∈ (ssetChainRepr X k z).support
  · obtain ⟨m, hm⟩ := Finset.dvd_prod_of_mem (fun σ => (q σ).den) hσ
    refine ⟨m * (q σ).num, ?_⟩
    change (N : ℝ) * ((q σ : ℚ) : ℝ) = _
    rw [show N = (q σ).den * m from hm]
    have hq : ((q σ : ℚ) : ℝ) * ((q σ).den : ℝ) = (q σ).num := by
      exact_mod_cast Rat.mul_den_eq_num (q σ)
    push_cast
    calc ((q σ).den : ℝ) * (m : ℝ) * ((q σ : ℚ) : ℝ)
        = (m : ℝ) * (((q σ : ℚ) : ℝ) * ((q σ).den : ℝ)) := by ring
      _ = (m : ℝ) * ((q σ).num : ℝ) := by rw [hq]
  · refine ⟨0, ?_⟩
    rw [Finsupp.notMem_support_iff.mp hσ, map_zero, Finsupp.zero_apply]
    simp

end PrivateHelpers

section PrivateHelpersTop

variable {X : Type} [TopologicalSpace X]

private theorem exists_d_succ_of_d_prev {C : ChainComplex (ModuleCat.{0} ℤ) ℕ} (m j : ℕ)
    (hj : j = m + 1) (b : C.X j) :
    ∃ b' : C.X (m + 1), (C.d (m + 1) m).hom b' = (C.d j m).hom b := by
  subst hj
  exact ⟨b, rfl⟩

private theorem integralRelativeChainSequence_eval_shortExact (A : Set X) (j : ℕ) :
    ((integralRelativeChainSequence A).map
      (HomologicalComplex.eval (ModuleCat.{0} ℤ) (ComplexShape.down ℕ) j)).ShortExact :=
  (integralRelativeChainSequence_shortExact A).map_of_exact _

end PrivateHelpersTop

end IndexTheory.DeRham

namespace IndexTheory.DeRham

open Set TopologicalSpace CategoryTheory
open DifferentialGeometry.Topology DifferentialGeometry.Topology.SingularPair
open scoped Manifold ContDiff

section Realification

variable {X : Type} [TopologicalSpace X]

private theorem exists_boundary_add_subspace_of_integral_eq (A : Set X) (j : ℕ)
    (c c' : (integralSingularChains X).X (j + 1))
    (hc : (integralRelativeChainSequence A).g.f (j + 1) c ∈
      LinearMap.ker ((integralRelativeChains A).sc (j + 1)).g.hom)
    (hc' : (integralRelativeChainSequence A).g.f (j + 1) c' ∈
      LinearMap.ker ((integralRelativeChains A).sc (j + 1)).g.hom)
    (h : moduleHomologyClass ((integralRelativeChains A).sc (j + 1)) ⟨_, hc⟩ =
      moduleHomologyClass ((integralRelativeChains A).sc (j + 1)) ⟨_, hc'⟩) :
    ∃ (bt : (integralSingularChains X).X (j + 1 + 1))
      (a : (integralSingularChains (A : Set X)).X (j + 1)),
      c - c' = (integralSingularChains X).d (j + 1 + 1) (j + 1) bt +
        (integralSingularChainMap (singularSubspaceInclusion A)).f (j + 1) a := by
  obtain ⟨b, hb⟩ := (moduleHomologyClass_eq_iff _ _ _).mp h
  obtain ⟨b', hb'⟩ := exists_d_succ_of_d_prev (C := integralRelativeChains A) (j + 1) _
    (ChainComplex.prev ℕ (j + 1)) b
  have hepi := (integralRelativeChainSequence_eval_shortExact A (j + 1 + 1)).epi_g
  obtain ⟨b₀, hb₀⟩ := (ModuleCat.epi_iff_surjective _).mp hepi b'
  let bt : (integralSingularChains X).X (j + 1 + 1) := b₀
  have hbt : (integralRelativeChainSequence A).g.f (j + 1 + 1) bt = b' := hb₀
  have hcomm := congrArg (fun F => F bt) (congrArg ModuleCat.Hom.hom
    ((integralRelativeChainSequence A).g.comm (j + 1 + 1) (j + 1)))
  change (integralRelativeChains A).d (j + 1 + 1) (j + 1)
      ((integralRelativeChainSequence A).g.f (j + 1 + 1) bt) =
    (integralRelativeChainSequence A).g.f (j + 1)
      ((integralSingularChains X).d (j + 1 + 1) (j + 1) bt) at hcomm
  have hdiff : (integralRelativeChainSequence A).g.f (j + 1)
      (c - c' - (integralSingularChains X).d (j + 1 + 1) (j + 1) bt) = 0 := by
    erw [map_sub, map_sub, ← hcomm, hbt, hb']
    exact sub_eq_zero.mpr (by exact hb.symm)
  obtain ⟨a₀, ha₀⟩ := (ShortComplex.moduleCat_exact_iff _).mp
    (integralRelativeChainSequence_eval_shortExact A (j + 1)).exact _ hdiff
  refine ⟨bt, a₀, ?_⟩
  have ha : (integralSingularChainMap (singularSubspaceInclusion A)).f (j + 1) a₀ =
      c - c' - (integralSingularChains X).d (j + 1 + 1) (j + 1) bt := ha₀
  rw [ha]
  abel

private theorem realRelativeClass_eq_of_decomposition (A : Set X) (j : ℕ)
    (c c' : (integralSingularChains X).X (j + 1))
    (hcℝ : ((pair (TopCat.of X) A).chainComplexπ (ModuleCat.of ℝ (ULift.{0} ℝ))).f (j + 1)
        (intChainToReal (j + 1) c) ∈
      complexCycles ((pair (TopCat.of X) A).chainComplex (ModuleCat.of ℝ (ULift.{0} ℝ))) (j + 1))
    (hcℝ' : ((pair (TopCat.of X) A).chainComplexπ (ModuleCat.of ℝ (ULift.{0} ℝ))).f (j + 1)
        (intChainToReal (j + 1) c') ∈
      complexCycles ((pair (TopCat.of X) A).chainComplex (ModuleCat.of ℝ (ULift.{0} ℝ))) (j + 1))
    (bt : (integralSingularChains X).X (j + 1 + 1))
    (a : (integralSingularChains (A : Set X)).X (j + 1))
    (hceq : c - c' = (integralSingularChains X).d (j + 1 + 1) (j + 1) bt +
        (integralSingularChainMap (singularSubspaceInclusion A)).f (j + 1) a) :
    complexCycleClass _ (j + 1) ⟨_, hcℝ⟩ = complexCycleClass _ (j + 1) ⟨_, hcℝ'⟩ := by
  rw [complexCycleClass_eq_iff]
  refine ⟨((pair (TopCat.of X) A).chainComplexπ (ModuleCat.of ℝ (ULift.{0} ℝ))).f (j + 1 + 1)
    (intChainToReal (j + 1 + 1) bt), ?_⟩
  have hπd := congrArg (fun F => F (intChainToReal (j + 1 + 1) bt)) (congrArg ModuleCat.Hom.hom
    (((pair (TopCat.of X) A).chainComplexπ (ModuleCat.of ℝ (ULift.{0} ℝ))).comm (j + 1 + 1)
      (j + 1)))
  have hzero := congrArg (fun F => F (intChainToReal (j + 1) a)) (congrArg ModuleCat.Hom.hom
    ((pair (TopCat.of X) A).chainComplex_condition_f (ModuleCat.of ℝ (ULift.{0} ℝ)) (j + 1)))
  have hreal : intChainToReal (j + 1) c - intChainToReal (j + 1) c' =
      (ssetChains (TopCat.toSSet.obj (TopCat.of X))).d (j + 1 + 1) (j + 1)
        (intChainToReal (j + 1 + 1) bt) +
      (SSet.chainComplexMap (TopCat.toSSet.map (TopCat.ofHom (singularSubspaceInclusion A)))
        (ModuleCat.of ℝ (ULift.{0} ℝ))).f (j + 1) (intChainToReal (j + 1) a) := by
    rw [← map_sub, hceq, map_add, intChainToReal_d, intChainToReal_map]
  have hπ := congrArg (((pair (TopCat.of X) A).chainComplexπ (ModuleCat.of ℝ (ULift.{0} ℝ))).f
    (j + 1)) hreal
  erw [map_sub, map_add] at hπ
  erw [hπd]
  rw [hπ]
  have hzero' : ((pair (TopCat.of X) A).chainComplexπ (ModuleCat.of ℝ (ULift.{0} ℝ))).f (j + 1)
      ((SSet.chainComplexMap (TopCat.toSSet.map (TopCat.ofHom (singularSubspaceInclusion A)))
        (ModuleCat.of ℝ (ULift.{0} ℝ))).f (j + 1) (intChainToReal (j + 1) a)) = 0 := hzero
  rw [hzero', add_zero]
  rfl

/-- Integral relative cycles with the same integral class have the same real class. -/
theorem realRelativeClass_eq_of_integral_eq (A : Set X) (j : ℕ)
    (c c' : (integralSingularChains X).X (j + 1))
    (hc : (integralRelativeChainSequence A).g.f (j + 1) c ∈
      LinearMap.ker ((integralRelativeChains A).sc (j + 1)).g.hom)
    (hc' : (integralRelativeChainSequence A).g.f (j + 1) c' ∈
      LinearMap.ker ((integralRelativeChains A).sc (j + 1)).g.hom)
    (hcℝ : ((pair (TopCat.of X) A).chainComplexπ (ModuleCat.of ℝ (ULift.{0} ℝ))).f (j + 1)
        (intChainToReal (j + 1) c) ∈
      complexCycles ((pair (TopCat.of X) A).chainComplex (ModuleCat.of ℝ (ULift.{0} ℝ))) (j + 1))
    (hcℝ' : ((pair (TopCat.of X) A).chainComplexπ (ModuleCat.of ℝ (ULift.{0} ℝ))).f (j + 1)
        (intChainToReal (j + 1) c') ∈
      complexCycles ((pair (TopCat.of X) A).chainComplex (ModuleCat.of ℝ (ULift.{0} ℝ))) (j + 1))
    (h : moduleHomologyClass ((integralRelativeChains A).sc (j + 1)) ⟨_, hc⟩ =
      moduleHomologyClass ((integralRelativeChains A).sc (j + 1)) ⟨_, hc'⟩) :
    complexCycleClass _ (j + 1) ⟨_, hcℝ⟩ = complexCycleClass _ (j + 1) ⟨_, hcℝ'⟩ := by
  obtain ⟨bt, a, hceq⟩ := exists_boundary_add_subspace_of_integral_eq A j c c' hc hc' h
  exact realRelativeClass_eq_of_decomposition A j c c' hcℝ hcℝ' bt a hceq

/-- The real relative class of an integral relative class, through any representative cycle. -/
noncomputable def realRelativeClass (A : Set X) (j : ℕ) (α : integralRelativeHomology (j + 1) A) :
    (pair (TopCat.of X) A).homology (C := ModuleCat.{0} ℝ) (ModuleCat.of ℝ (ULift.{0} ℝ))
      (j + 1) :=
  complexCycleClass _ (j + 1)
    ⟨_, (exists_integralRelativeCycle_rep A j α).choose_spec.choose_spec.2⟩

/-- The real relative class is the class of the real image of any integral representative. -/
theorem realRelativeClass_eq (A : Set X) (j : ℕ) (α : integralRelativeHomology (j + 1) A)
    (c : (integralSingularChains X).X (j + 1))
    (hc : (integralRelativeChainSequence A).g.f (j + 1) c ∈
      LinearMap.ker ((integralRelativeChains A).sc (j + 1)).g.hom)
    (hcℝ : ((pair (TopCat.of X) A).chainComplexπ (ModuleCat.of ℝ (ULift.{0} ℝ))).f (j + 1)
        (intChainToReal (j + 1) c) ∈
      complexCycles ((pair (TopCat.of X) A).chainComplex (ModuleCat.of ℝ (ULift.{0} ℝ))) (j + 1))
    (hα : moduleHomologyClass ((integralRelativeChains A).sc (j + 1)) ⟨_, hc⟩ = α) :
    realRelativeClass A j α = complexCycleClass _ (j + 1) ⟨_, hcℝ⟩ := by
  have h := exists_integralRelativeCycle_rep A j α
  exact realRelativeClass_eq_of_integral_eq A j _ c h.choose_spec.choose hc _ hcℝ
    (h.choose_spec.choose_spec.1.trans hα.symm)

/-- The real relative class of the negative is the negative. -/
theorem realRelativeClass_neg (A : Set X) (j : ℕ) (α : integralRelativeHomology (j + 1) A) :
    realRelativeClass A j (-α) = -realRelativeClass A j α := by
  have h := exists_integralRelativeCycle_rep A j α
  set c := h.choose
  have hc := h.choose_spec.choose
  have hclass := h.choose_spec.choose_spec.1
  have hcℝ := h.choose_spec.choose_spec.2
  have hnc : (integralRelativeChainSequence A).g.f (j + 1) (-c) ∈
      LinearMap.ker ((integralRelativeChains A).sc (j + 1)).g.hom := by
    have : (integralRelativeChainSequence A).g.f (j + 1) (-c) =
        -(integralRelativeChainSequence A).g.f (j + 1) c := map_neg _ c
    rw [this]
    exact Submodule.neg_mem _ hc
  have hncℝ : ((pair (TopCat.of X) A).chainComplexπ (ModuleCat.of ℝ (ULift.{0} ℝ))).f (j + 1)
      (intChainToReal (j + 1) (-c)) ∈
      complexCycles ((pair (TopCat.of X) A).chainComplex (ModuleCat.of ℝ (ULift.{0} ℝ)))
        (j + 1) := by
    have : ((pair (TopCat.of X) A).chainComplexπ (ModuleCat.of ℝ (ULift.{0} ℝ))).f (j + 1)
        (intChainToReal (j + 1) (-c)) =
        -((pair (TopCat.of X) A).chainComplexπ (ModuleCat.of ℝ (ULift.{0} ℝ))).f (j + 1)
          (intChainToReal (j + 1) c) := by
      rw [map_neg]
      exact map_neg _ _
    rw [this]
    exact Submodule.neg_mem _ hcℝ
  have e1 : (⟨_, hnc⟩ : LinearMap.ker ((integralRelativeChains A).sc (j + 1)).g.hom) =
      -⟨_, hc⟩ := Subtype.ext (map_neg _ c)
  have hnclass : moduleHomologyClass ((integralRelativeChains A).sc (j + 1)) ⟨_, hnc⟩ = -α := by
    rw [e1, map_neg, hclass]
    rfl
  have e2 : (⟨_, hncℝ⟩ : complexCycles ((pair (TopCat.of X) A).chainComplex
      (ModuleCat.of ℝ (ULift.{0} ℝ))) (j + 1)) = -⟨_, hcℝ⟩ := by
    apply Subtype.ext
    change ((pair (TopCat.of X) A).chainComplexπ (ModuleCat.of ℝ (ULift.{0} ℝ))).f (j + 1)
      (intChainToReal (j + 1) (-c)) = -(((pair (TopCat.of X) A).chainComplexπ
        (ModuleCat.of ℝ (ULift.{0} ℝ))).f (j + 1) (intChainToReal (j + 1) c))
    rw [map_neg]
    exact map_neg _ _
  rw [realRelativeClass_eq A j (-α) (-c) hnc hncℝ hnclass,
    realRelativeClass_eq A j α c hc hcℝ hclass, e2, map_neg]

end Realification

end IndexTheory.DeRham

namespace IndexTheory.DeRham

open Set TopologicalSpace CategoryTheory
open DifferentialGeometry DifferentialGeometry.Topology

section Comparison

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M]

theorem relativeComparison_projection' (A : Opens M) (k : ℕ) (c : SmoothChain I M k) :
    (smoothToSingularRelativeChainMap (I := I) A).f k (Submodule.Quotient.mk c) =
      (Homology.relativeProjection (TopCat.of M) (A : Set M) (ModuleCat.of ℝ (ULift.{0} ℝ))).f k
        (smoothToSingularChain k c) :=
  congrArg (fun F => (F.f k).hom c) (relProjection_smoothToSingularRelativeChainMap (I := I) A)

theorem singularRelativeProjection_mem_cycles' (A : Opens M) (k : ℕ)
    (z : locRelCycles I (A : Set M) k) :
    (Homology.relativeProjection (TopCat.of M) (A : Set M) (ModuleCat.of ℝ (ULift.{0} ℝ))).f k
        (smoothToSingularChain k z.1) ∈
      complexCycles (Homology.relativeChainComplex (TopCat.of M) (A : Set M)
        (ModuleCat.of ℝ (ULift.{0} ℝ))) k := by
  rw [← relativeComparison_projection' A k z.1]
  exact complexCycles_map (smoothToSingularRelativeChainMap (I := I) A) k
    ((mk_mem_relCycles_iff z.1).mpr z.2)

theorem relativeComparison_locRelClass' (A : Opens M) (k : ℕ)
    (z : locRelCycles I (A : Set M) k) :
    smoothToSingularRelativeHomologyMap (I := I) A k
      (locRelHomologyEquiv I (A : Set M) k (locRelClass I (A : Set M) k z)) =
      complexCycleClass _ k ⟨_, singularRelativeProjection_mem_cycles' A k z⟩ := by
  let z' : complexCycles (relChainComplex I M (A : Set M)) k :=
    ⟨Submodule.Quotient.mk z.1, (mk_mem_relCycles_iff z.1).mpr z.2⟩
  have h := homologyMap_complexCycleClass
    (C := relChainComplex I M (A : Set M))
    (D := Homology.relativeChainComplex (TopCat.of M) (A : Set M) (ModuleCat.of ℝ (ULift.{0} ℝ)))
    (smoothToSingularRelativeChainMap (I := I) A) k z'
  rw [locRelHomologyEquiv_locRelClass]
  refine h.trans ?_
  apply congrArg (complexCycleClass _ k)
  apply Subtype.ext
  exact relativeComparison_projection' A k z.1

end Comparison

section TauNonvanishing

variable (m : ℕ)

/-- The open complement of the origin in `ℝ^{m+1}`. -/
def puncturedOriginOpens : Opens (Fin (m + 1) → ℝ) :=
  ⟨({0}ᶜ : Set (Fin (m + 1) → ℝ)), isOpen_compl_singleton⟩

theorem tauRelCycle_punctured_hyp :
    ∀ y : Fin (m + 1) → ℝ, 1 / ((m : ℝ) + 1) ≤ ‖y‖ → y ∈ ({0}ᶜ : Set (Fin (m + 1) → ℝ)) :=
  fun y hy h0 => by
    rw [Set.mem_singleton_iff] at h0
    rw [h0, norm_zero] at hy
    have : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
    linarith

/-- The real singular class of the positively oriented affine simplex `τ` in
`H_{m+1}(ℝ^{m+1}, ℝ^{m+1} ∖ 0; ℝ)` is nonzero. -/
theorem singularTauClass_ne_zero :
    complexCycleClass _ (m + 1)
      ⟨_, singularRelativeProjection_mem_cycles' (I := 𝓘(ℝ, Fin (m + 1) → ℝ))
        (puncturedOriginOpens m) (m + 1) (tauRelCycle m _ (tauRelCycle_punctured_hyp m))⟩ ≠ 0 := by
  rw [← relativeComparison_locRelClass']
  intro h
  have hinj := (smoothToSingularRelativeHomologyMap_bijective (I := 𝓘(ℝ, Fin (m + 1) → ℝ))
    (puncturedOriginOpens m) (m + 1)).1
  have h2 := hinj (h.trans (map_zero _).symm)
  exact locRelClass_tau_ne_zero_punctured (m := m)
    ((LinearEquiv.map_eq_zero_iff _).mp h2)

end TauNonvanishing

section IntegralToRealDG

variable {X : Type} [TopologicalSpace X]

private theorem exists_d_succ_of_d_prev' {C : ChainComplex (ModuleCat.{0} ℤ) ℕ} (m j : ℕ)
    (hj : j = m + 1) (b : C.X j) :
    ∃ b' : C.X (m + 1), (C.d (m + 1) m).hom b' = (C.d j m).hom b := by
  subst hj
  exact ⟨b, rfl⟩

private theorem integralRelativeChainSequence_eval_shortExact' (A : Set X) (j : ℕ) :
    ((integralRelativeChainSequence A).map
      (HomologicalComplex.eval (ModuleCat.{0} ℤ) (ComplexShape.down ℕ) j)).ShortExact :=
  (integralRelativeChainSequence_shortExact A).map_of_exact _

/-- An integral relative cycle with zero integral class is an integral boundary plus a chain of
the subspace. -/
theorem exists_boundary_add_subspace_of_integral_eq_zero (A : Set X) (j : ℕ)
    (c : (integralSingularChains X).X (j + 1))
    (hc : (integralRelativeChainSequence A).g.f (j + 1) c ∈
      LinearMap.ker ((integralRelativeChains A).sc (j + 1)).g.hom)
    (h : moduleHomologyClass ((integralRelativeChains A).sc (j + 1)) ⟨_, hc⟩ = 0) :
    ∃ (bt : (integralSingularChains X).X (j + 1 + 1))
      (a : (integralSingularChains (A : Set X)).X (j + 1)),
      c = (integralSingularChains X).d (j + 1 + 1) (j + 1) bt +
        (integralSingularChainMap (singularSubspaceInclusion A)).f (j + 1) a := by
  obtain ⟨b, hb⟩ := (moduleHomologyClass_eq_zero_iff _ _).mp h
  obtain ⟨b', hb'⟩ := exists_d_succ_of_d_prev' (C := integralRelativeChains A) (j + 1) _
    (ChainComplex.prev ℕ (j + 1)) b
  have hepi := (integralRelativeChainSequence_eval_shortExact' A (j + 1 + 1)).epi_g
  obtain ⟨b₀, hb₀⟩ := (ModuleCat.epi_iff_surjective _).mp hepi b'
  let bt : (integralSingularChains X).X (j + 1 + 1) := b₀
  have hbt : (integralRelativeChainSequence A).g.f (j + 1 + 1) bt = b' := hb₀
  have hcomm := congrArg (fun F => F bt) (congrArg ModuleCat.Hom.hom
    ((integralRelativeChainSequence A).g.comm (j + 1 + 1) (j + 1)))
  change (integralRelativeChains A).d (j + 1 + 1) (j + 1)
      ((integralRelativeChainSequence A).g.f (j + 1 + 1) bt) =
    (integralRelativeChainSequence A).g.f (j + 1)
      ((integralSingularChains X).d (j + 1 + 1) (j + 1) bt) at hcomm
  have hdiff : (integralRelativeChainSequence A).g.f (j + 1)
      (c - (integralSingularChains X).d (j + 1 + 1) (j + 1) bt) = 0 := by
    erw [map_sub, ← hcomm, hbt, hb']
    exact sub_eq_zero.mpr (by exact hb.symm)
  obtain ⟨a₀, ha₀⟩ := (ShortComplex.moduleCat_exact_iff _).mp
    (integralRelativeChainSequence_eval_shortExact' A (j + 1)).exact _ hdiff
  refine ⟨bt, a₀, ?_⟩
  have ha : (integralSingularChainMap (singularSubspaceInclusion A)).f (j + 1) a₀ =
      c - (integralSingularChains X).d (j + 1 + 1) (j + 1) bt := ha₀
  rw [ha]
  abel

/-- If an integral relative cycle has zero integral class, then the class of its real image in
the real singular relative homology `H(X, A; ℝ)` (cokernel model) is zero. -/
theorem relativeComplexCycleClass_eq_zero_of_integral (A : Set X) (j : ℕ)
    (c : (integralSingularChains X).X (j + 1))
    (hc : (integralRelativeChainSequence A).g.f (j + 1) c ∈
      LinearMap.ker ((integralRelativeChains A).sc (j + 1)).g.hom)
    (hcℝ : (Homology.relativeProjection (TopCat.of X) A (ModuleCat.of ℝ (ULift.{0} ℝ))).f (j + 1)
        (intChainToReal (j + 1) c) ∈
      complexCycles (Homology.relativeChainComplex (TopCat.of X) A
        (ModuleCat.of ℝ (ULift.{0} ℝ))) (j + 1))
    (h0 : moduleHomologyClass ((integralRelativeChains A).sc (j + 1)) ⟨_, hc⟩ = 0) :
    complexCycleClass _ (j + 1) ⟨_, hcℝ⟩ = 0 := by
  obtain ⟨bt, a, hceq⟩ := exists_boundary_add_subspace_of_integral_eq_zero A j c hc h0
  rw [complexCycleClass_eq_zero_iff]
  refine ⟨(Homology.relativeProjection (TopCat.of X) A (ModuleCat.of ℝ (ULift.{0} ℝ))).f
    (j + 1 + 1) (intChainToReal (j + 1 + 1) bt), ?_⟩
  have hπd := congrArg (fun F => F (intChainToReal (j + 1 + 1) bt)) (congrArg ModuleCat.Hom.hom
    ((Homology.relativeProjection (TopCat.of X) A (ModuleCat.of ℝ (ULift.{0} ℝ))).comm
      (j + 1 + 1) (j + 1)))
  have hzero := congrArg (fun F => F (intChainToReal (j + 1) a)) (congrArg ModuleCat.Hom.hom
    (congrArg (fun φ => HomologicalComplex.Hom.f φ (j + 1))
      (Homology.relativeInclusion_projection (TopCat.of X) A (ModuleCat.of ℝ (ULift.{0} ℝ)))))
  have hreal : intChainToReal (j + 1) c =
      (ssetChains (TopCat.toSSet.obj (TopCat.of X))).d (j + 1 + 1) (j + 1)
        (intChainToReal (j + 1 + 1) bt) +
      (SSet.chainComplexMap (TopCat.toSSet.map (TopCat.ofHom (singularSubspaceInclusion A)))
        (ModuleCat.of ℝ (ULift.{0} ℝ))).f (j + 1) (intChainToReal (j + 1) a) := by
    rw [hceq, map_add, intChainToReal_d, intChainToReal_map]
  erw [hπd]
  change _ = (Homology.relativeProjection (TopCat.of X) A (ModuleCat.of ℝ (ULift.{0} ℝ))).f (j + 1)
    (intChainToReal (j + 1) c)
  rw [hreal]
  erw [map_add]
  have hzero' : (Homology.relativeProjection (TopCat.of X) A (ModuleCat.of ℝ (ULift.{0} ℝ))).f
      (j + 1) ((SSet.chainComplexMap (TopCat.toSSet.map
        (TopCat.ofHom (singularSubspaceInclusion A))) (ModuleCat.of ℝ (ULift.{0} ℝ))).f (j + 1)
          (intChainToReal (j + 1) a)) = 0 := hzero
  rw [hzero', add_zero]
  rfl

end IntegralToRealDG

section TauIntegral

variable (m : ℕ)

/-- The singular simplex underlying the affine test simplex `τ` of `ℝ^{m+1}`. -/
noncomputable def tauSingularSimplex : integralSingularSimplex (m + 1) (Fin (m + 1) → ℝ) :=
  (tauSimplex (m + 1)).toSingularSimplex

theorem tauSingularSimplex_face_range (i : Fin (m + 2)) :
    range (integralSingularSimplexEquiv m (Fin (m + 1) → ℝ)
      ((TopCat.toSSet.obj (TopCat.of (Fin (m + 1) → ℝ))).δ i (tauSingularSimplex m))) ⊆
      ({0}ᶜ : Set (Fin (m + 1) → ℝ)) := by
  rintro _ ⟨t, rfl⟩
  rw [tauSingularSimplex, ← SmoothSimplex.toSingularSimplex_face]
  change (((tauSimplex (m + 1)).face i).toContinuousSimplex t) ∈ _
  rw [SmoothSimplex.toContinuousSimplex_apply, tauSimplex_face_apply]
  exact tauRelCycle_punctured_hyp m _ (tauMap_faceMap_norm m i _)

theorem tauIntegralChain_boundary_mem :
    (integralSingularChains (Fin (m + 1) → ℝ)).d (m + 1) m
        (integralSimplexChain (m + 1) (tauSingularSimplex m)) ∈
      integralSingularChainsIn m ({0}ᶜ : Set (Fin (m + 1) → ℝ)) := by
  rw [integralSimplexChain_boundary]
  refine Submodule.sum_mem _ fun i _ => zsmul_mem ?_ _
  exact Submodule.subset_span ⟨_, tauSingularSimplex_face_range m i, rfl⟩

theorem tauIntegralChain_mem_cycles :
    (integralRelativeChainSequence ({0}ᶜ : Set (Fin (m + 1) → ℝ))).g.f (m + 1)
        (integralSimplexChain (m + 1) (tauSingularSimplex m)) ∈
      LinearMap.ker ((integralRelativeChains ({0}ᶜ : Set (Fin (m + 1) → ℝ))).sc (m + 1)).g.hom := by
  have hmem := tauIntegralChain_boundary_mem m
  rw [integralSingularChainsIn_eq_range] at hmem
  obtain ⟨a, ha⟩ := hmem
  change ((integralRelativeChains ({0}ᶜ : Set (Fin (m + 1) → ℝ))).d (m + 1)
    ((ComplexShape.down ℕ).next (m + 1))).hom
    ((integralRelativeChainSequence ({0}ᶜ : Set (Fin (m + 1) → ℝ))).g.f (m + 1)
      (integralSimplexChain (m + 1) (tauSingularSimplex m))) = 0
  rw [ChainComplex.next_nat_succ]
  have hcomm := congrArg (fun F => F (integralSimplexChain (m + 1) (tauSingularSimplex m)))
    (congrArg ModuleCat.Hom.hom
      ((integralRelativeChainSequence ({0}ᶜ : Set (Fin (m + 1) → ℝ))).g.comm (m + 1) m))
  change (integralRelativeChains _).d (m + 1) m
      ((integralRelativeChainSequence _).g.f (m + 1)
        (integralSimplexChain (m + 1) (tauSingularSimplex m))) =
    (integralRelativeChainSequence _).g.f m
      ((integralSingularChains _).d (m + 1) m
        (integralSimplexChain (m + 1) (tauSingularSimplex m))) at hcomm
  erw [hcomm, ← ha]
  exact congrArg (fun F => F a) (congrArg ModuleCat.Hom.hom
    (congrArg (fun φ => HomologicalComplex.Hom.f φ m)
      (integralRelativeChainSequence ({0}ᶜ : Set (Fin (m + 1) → ℝ))).zero))

/-- The integral class of the positively oriented affine test simplex `τ` in
`H_{m+1}(ℝ^{m+1}, ℝ^{m+1} ∖ 0; ℤ)`. -/
noncomputable def tauIntegralClass :
    integralLocalHomology (m + 1) (0 : Fin (m + 1) → ℝ) :=
  moduleHomologyClass ((integralRelativeChains ({0}ᶜ : Set (Fin (m + 1) → ℝ))).sc (m + 1))
    ⟨_, tauIntegralChain_mem_cycles m⟩

theorem intChainToReal_tauIntegralChain :
    intChainToReal (m + 1) (integralSimplexChain (m + 1) (tauSingularSimplex m)) =
      smoothToSingularChain (m + 1) (Finsupp.single (tauSimplex (m + 1)) (1 : ℝ)) := by
  rw [smoothToSingularChain_single, one_smul, intChainToReal_simplex]
  rfl

/-- **The integral class of the positively oriented affine simplex is nonzero.** -/
theorem tauIntegralClass_ne_zero : tauIntegralClass m ≠ 0 := by
  intro h0
  apply singularTauClass_ne_zero m
  have key : ∀ (T : ((TopCat.toSSet.obj (TopCat.of (Fin (m + 1) → ℝ))).chainComplex
        (ModuleCat.of ℝ (ULift.{0} ℝ))).X (m + 1))
      (hT : intChainToReal (m + 1) (integralSimplexChain (m + 1) (tauSingularSimplex m)) = T)
      (hTc : (Homology.relativeProjection (TopCat.of (Fin (m + 1) → ℝ))
          ({0}ᶜ : Set (Fin (m + 1) → ℝ)) (ModuleCat.of ℝ (ULift.{0} ℝ))).f (m + 1) T ∈
        complexCycles (Homology.relativeChainComplex (TopCat.of (Fin (m + 1) → ℝ))
          ({0}ᶜ : Set (Fin (m + 1) → ℝ)) (ModuleCat.of ℝ (ULift.{0} ℝ))) (m + 1)),
      complexCycleClass _ (m + 1) ⟨_, hTc⟩ = 0 := by
    rintro T rfl hTc
    exact relativeComplexCycleClass_eq_zero_of_integral _ m _ (tauIntegralChain_mem_cycles m)
      hTc h0
  exact key _ (intChainToReal_tauIntegralChain m) _

end TauIntegral

end IndexTheory.DeRham

namespace IndexTheory.Topology

open Set TopologicalSpace CategoryTheory
open DifferentialGeometry DifferentialGeometry.Topology
open scoped Manifold ContDiff

section PositiveGenerator

/-- If `k ↦ k • g` is bijective and `s ≠ 0`, there is exactly one generator `c` of which `s` is a
positive multiple. -/
theorem existsUnique_generator_pos_smul {G : Type*} [AddCommGroup G] (s : G) (hs : s ≠ 0)
    (g : G) (hg : Function.Bijective (fun k : ℤ => k • g)) :
    ∃! c : G, Function.Bijective (fun k : ℤ => k • c) ∧ ∃ k : ℤ, 0 < k ∧ s = k • c := by
  obtain ⟨k, hk⟩ := hg.2 s
  simp only at hk
  have hk0 : k ≠ 0 := by
    rintro rfl
    exact hs (by rw [← hk, zero_smul])
  have hsq : Int.sign k * Int.sign k = 1 := by
    rcases lt_or_gt_of_ne hk0 with h | h
    · rw [Int.sign_eq_neg_one_of_neg h]; rfl
    · rw [Int.sign_eq_one_of_pos h]; rfl
  have hc₀ : Function.Bijective (fun z : ℤ => z • (Int.sign k • g)) := by
    have hu : Function.Bijective (fun z : ℤ => z * Int.sign k) :=
      ⟨fun a b h => by
        have h2 := congrArg (· * Int.sign k) h
        simp only [mul_assoc, hsq, mul_one] at h2
        exact h2,
       fun z => ⟨z * Int.sign k, by simp only [mul_assoc, hsq, mul_one]⟩⟩
    have he : (fun z : ℤ => z • (Int.sign k • g)) =
        (fun z : ℤ => z • g) ∘ (fun z : ℤ => z * Int.sign k) := by
      funext z
      simp only [Function.comp_apply, mul_smul]
    rw [he]
    exact hg.comp hu
  have hs₀ : s = |k| • (Int.sign k • g) := by
    rw [smul_smul, mul_comm, Int.sign_mul_abs, hk]
  refine ⟨Int.sign k • g, ⟨hc₀, |k|, abs_pos.mpr hk0, hs₀⟩, ?_⟩
  rintro c ⟨hc, k', hk', hs'⟩
  obtain ⟨u, hu⟩ := hc.2 (Int.sign k • g)
  obtain ⟨v, hv⟩ := hc₀.2 c
  simp only at hu hv
  have hvu : v * u = 1 := by
    apply hc.1
    simp only
    rw [one_smul, mul_smul, hu, hv]
  have hku : |k| * u = k' := by
    apply hc.1
    simp only
    rw [mul_smul, hu, ← hs₀, hs']
  have hapos : 0 < |k| := abs_pos.mpr hk0
  have hu0 : 0 < u := by
    by_contra h
    push Not at h
    nlinarith
  have hv0 : 0 < v := by
    by_contra h
    push Not at h
    nlinarith
  have hu1 : u = 1 := by nlinarith
  subst hu1
  rw [← hu, one_smul]

end PositiveGenerator

section EuclideanGenerator

variable (n : ℕ)

/-- The coordinate homeomorphism `ℝ^{n+1} ≃ₜ EuclideanSpace ℝ (Fin (n+1))`. -/
noncomputable def euclideanCoordinateHomeomorph :
    (Fin (n + 1) → ℝ) ≃ₜ EuclideanSpace ℝ (Fin (n + 1)) :=
  (EuclideanSpace.equiv (Fin (n + 1)) ℝ).symm.toHomeomorph

theorem euclideanCoordinateHomeomorph_zero : euclideanCoordinateHomeomorph n 0 = 0 :=
  map_zero (EuclideanSpace.equiv (Fin (n + 1)) ℝ).symm

/-- Transport of local homology along an equality of points. -/
noncomputable def localHomologyPointTransport {X : Type} [TopologicalSpace X] (N : ℕ) {x y : X}
    (h : x = y) : integralLocalHomology N x ≃ₗ[ℤ] integralLocalHomology N y := by
  subst h
  exact LinearEquiv.refl ℤ _

/-- Transport of local homology along an equality of degrees. -/
noncomputable def localHomologyDegreeTransport {X : Type} [TopologicalSpace X] (x : X)
    {a b : ℕ} (h : a = b) : integralLocalHomology a x ≃ₗ[ℤ] integralLocalHomology b x := by
  subst h
  exact LinearEquiv.refl ℤ _

theorem bijective_zsmul_linearEquiv {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    [Module ℤ A] [Module ℤ B] (f : A ≃ₗ[ℤ] B) (c : A)
    (hc : Function.Bijective (fun z : ℤ => z • c)) :
    Function.Bijective (fun z : ℤ => z • f c) := by
  have he : (fun z : ℤ => z • f c) = f ∘ (fun z : ℤ => z • c) := by
    funext z
    simp only [Function.comp_apply, map_zsmul]
  rw [he]
  exact f.bijective.comp hc

/-- **The positively oriented simplex class** in `H_{n+1}(E, E ∖ 0; ℤ)`, `E = ℝ^{n+1}` Euclidean:
the integral class of the affine simplex `τ` (barycentre `0`, vertices `-𝟙` and
`-𝟙 + (n+2) eᵢ`), which is positively oriented for the standard orientation. -/
noncomputable def euclideanTauClass :
    integralLocalHomology (n + 1) (0 : EuclideanSpace ℝ (Fin (n + 1))) :=
  localHomologyPointTransport (n + 1) (euclideanCoordinateHomeomorph_zero n)
    ((integralLocalHomologyHomeomorphIso (n + 1) (euclideanCoordinateHomeomorph n) 0).toLinearEquiv
      (IndexTheory.DeRham.tauIntegralClass n))

theorem euclideanTauClass_ne_zero : euclideanTauClass n ≠ 0 := by
  unfold euclideanTauClass
  rw [ne_eq, LinearEquiv.map_eq_zero_iff, LinearEquiv.map_eq_zero_iff]
  exact IndexTheory.DeRham.tauIntegralClass_ne_zero n

theorem exists_generator_euclidean :
    ∃ g : integralLocalHomology (n + 1) (0 : EuclideanSpace ℝ (Fin (n + 1))),
      Function.Bijective (fun k : ℤ => k • g) := by
  obtain ⟨g, hg⟩ := exists_integralLocalHomology_generator (0 : EuclideanSpace ℝ (Fin (n + 1)))
  exact ⟨localHomologyDegreeTransport _ finrank_euclideanSpace_fin g,
    bijective_zsmul_linearEquiv _ _ hg⟩

theorem existsUnique_positiveLocalGenerator :
    ∃! c : integralLocalHomology (n + 1) (0 : EuclideanSpace ℝ (Fin (n + 1))),
      Function.Bijective (fun k : ℤ => k • c) ∧
        ∃ k : ℤ, 0 < k ∧ euclideanTauClass n = k • c := by
  obtain ⟨g, hg⟩ := exists_generator_euclidean n
  exact existsUnique_generator_pos_smul _ (euclideanTauClass_ne_zero n) g hg

/-- **The positive local generator** of `H_{n+1}(E, E ∖ 0; ℤ)`: the unique generator of which the
positively oriented simplex class `euclideanTauClass n` is a positive multiple. -/
noncomputable def positiveLocalGenerator :
    integralLocalHomology (n + 1) (0 : EuclideanSpace ℝ (Fin (n + 1))) :=
  (existsUnique_positiveLocalGenerator n).exists.choose

theorem positiveLocalGenerator_spec :
    Function.Bijective (fun k : ℤ => k • positiveLocalGenerator n) ∧
      ∃ k : ℤ, 0 < k ∧ euclideanTauClass n = k • positiveLocalGenerator n :=
  (existsUnique_positiveLocalGenerator n).exists.choose_spec

/-- Characterization: any generator of which the positive simplex class is a positive multiple
is the positive local generator. -/
theorem eq_positiveLocalGenerator
    (c : integralLocalHomology (n + 1) (0 : EuclideanSpace ℝ (Fin (n + 1))))
    (hc : Function.Bijective (fun k : ℤ => k • c)) (k : ℤ) (hk : 0 < k)
    (h : euclideanTauClass n = k • c) : c = positiveLocalGenerator n :=
  (existsUnique_positiveLocalGenerator n).unique ⟨hc, k, hk, h⟩ (positiveLocalGenerator_spec n)

/-- The positive local generator in the degree `finrank ℝ E` used by the orientation engine. -/
noncomputable def canonicalLocalGenerator :
    integralLocalHomology (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))))
      (0 : EuclideanSpace ℝ (Fin (n + 1))) :=
  localHomologyDegreeTransport _ finrank_euclideanSpace_fin.symm (positiveLocalGenerator n)

theorem canonicalLocalGenerator_bijective :
    Function.Bijective (fun k : ℤ => k • canonicalLocalGenerator n) :=
  bijective_zsmul_linearEquiv _ _ (positiveLocalGenerator_spec n).1

/-- In degree `finrank ℝ E`, the positive simplex class is a positive multiple of the canonical
local generator. -/
theorem exists_pos_euclideanTauClass_eq_smul_canonicalLocalGenerator :
    ∃ k : ℤ, 0 < k ∧
      localHomologyDegreeTransport _ finrank_euclideanSpace_fin.symm (euclideanTauClass n) =
        k • canonicalLocalGenerator n := by
  obtain ⟨k, hk, h⟩ := (positiveLocalGenerator_spec n).2
  exact ⟨k, hk, by rw [h, map_zsmul]; rfl⟩

/-- The standard orientation of `EuclideanSpace ℝ (Fin (n+1))`, indexed by `Fin (finrank)`. -/
noncomputable def standardOrientation :
    Orientation ℝ (EuclideanSpace ℝ (Fin (n + 1)))
      (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))))) :=
  orientationCast finrank_euclideanSpace_fin.symm
    (EuclideanSpace.basisFun (Fin (n + 1)) ℝ).toBasis.orientation

end EuclideanGenerator

end IndexTheory.Topology

namespace IndexTheory.Topology

open Set TopologicalSpace CategoryTheory
open DifferentialGeometry DifferentialGeometry.Topology
open scoped Manifold ContDiff

section FundamentalClassDef

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  [IsManifold (𝓡∂ (n + 1)) ∞ M] [T2Space M] [CompactSpace M]

open DifferentialGeometry DifferentialGeometry.Topology Classical in
/-- **Integral relative fundamental class of an oriented compact manifold with boundary.**
For an orientation `o`, a reference orientation `ω₀` of `E` and a generator `c` of
`H_N(E, E ∖ 0; ℤ)` there is a family `μ` of local generators on the interior, determined by the
chart orientations of `o` (the family is `c` or `-c` in normalized chart coordinates according to
whether the chart carries `o` to `ω₀`), and a unique class in `H_N(M, ∂M; ℤ)` whose local
images are `μ`. -/
theorem existsUnique_integralRelativeFundamentalClassOf
    (o : ManifoldOrientation (𝓡∂ (n + 1)) M (n + 1))
    (ω₀ : Orientation ℝ (EuclideanSpace ℝ (Fin (n + 1)))
      (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))))))
    (c : integralLocalHomology (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))))
      (0 : EuclideanSpace ℝ (Fin (n + 1))))
    (hc : Function.Bijective (fun k : ℤ => k • c)) :
    let _ := interiorOpensChartedSpace (n := n) (M := M)
    let _ : IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) 1
        (interiorOpens (n := n) (M := M)) :=
      (DifferentialGeometry.Manifold.interiorIsManifold (𝓡∂ (n + 1)) ∞
        (M := interiorOpens (n := n) (M := M))).of_le (by simp)
    ∃ μ : ∀ x : interiorOpens (n := n) (M := M),
        integralLocalHomology (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1)))) x,
      (∀ (p x : interiorOpens (n := n) (M := M))
          (hx : x ∈ (chartAt (EuclideanSpace ℝ (Fin (n + 1))) p).source),
        ((integralRelativeHomologyMap (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))))
          (toContinuousMap (Homeomorph.subRight (chartAt (EuclideanSpace ℝ (Fin (n + 1))) p x)))
          (show MapsTo (Homeomorph.subRight (chartAt (EuclideanSpace ℝ (Fin (n + 1))) p x))
            ({chartAt (EuclideanSpace ℝ (Fin (n + 1))) p x}ᶜ :
              Set (EuclideanSpace ℝ (Fin (n + 1))))
            ({0}ᶜ : Set (EuclideanSpace ℝ (Fin (n + 1)))) from
              fun _ hz => sub_ne_zero.mpr hz)).comp
          (integralLocalHomologyOpenPartialHomeomorphIso
            (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))))
            (chartAt (EuclideanSpace ℝ (Fin (n + 1))) p) x hx).hom.hom) (μ x) =
          if (Orientation.map _
            ((trivializationAt (EuclideanSpace ℝ (Fin (n + 1)))
              (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1)))) p).continuousLinearEquivAt ℝ x
              (by simpa only [TangentBundle.trivializationAt_baseSet] using hx)).toLinearEquiv
            (interiorTangentOrientation o x)) =
              ω₀ then c else -c) ∧
      (∀ x, Function.Bijective (fun z : ℤ => z • μ x)) ∧
      ∃! α : integralRelativeHomology (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))))
          ((𝓡∂ (n + 1)).boundary M),
        ∀ x : interiorOpens (n := n) (M := M),
          integralRelativeHomologyMap (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))))
              (ContinuousMap.id M)
              (show MapsTo (ContinuousMap.id M) ((𝓡∂ (n + 1)).boundary M) ({x.val}ᶜ : Set M) from
                fun _y hy hyx => x.property ((mem_singleton_iff.mp hyx) ▸ hy)) α =
            integralRelativeHomologyMap (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))))
              (⟨Subtype.val, continuous_subtype_val⟩ : C(interiorOpens (n := n) (M := M), M))
              (show MapsTo Subtype.val ({x}ᶜ : Set (interiorOpens (n := n) (M := M)))
                ({x.val}ᶜ : Set M) from
                fun _y hy hyx => hy (Subtype.ext (mem_singleton_iff.mp hyx))) (μ x) := by
  intro _ _
  let E := EuclideanSpace ℝ (Fin (n + 1))
  obtain ⟨μ, ⟨hmaps, hreal⟩, -⟩ :=
    exists_locally_realized_family_of_tangent_orientation_locality
      (interiorTangentOrientation o) ω₀ c
      (interiorTangentOrientation_locality o)
  have hgen : ∀ x, Function.Bijective (fun z : ℤ => z • μ x) := fun x =>
    integralLocalHomology_generator_of_orientation_coordinates x x (mem_chart_source E x)
      (interiorTangentOrientation o x) ω₀ c hc (μ x)
      (hmaps x x (mem_chart_source E x))
  obtain ⟨r, hrn, hrzero, a, ha, hcol⟩ :=
    IndexTheory.Topology.exists_definingFunction_boundary_relativeHomology (n := n) (M := M)
  have hrA : ∀ x, x ∈ (𝓡∂ (n + 1)).boundary M ↔ r x = 0 := fun x => (hrzero x).symm
  have hcpt : ∀ b : ℝ, 0 < b → IsCompact {x | b ≤ r x} :=
    fun b _ => (isClosed_le continuous_const r.continuous).isCompact
  refine ⟨μ, hmaps, hgen, ?_⟩
  let _ : ChartedSpace E (((𝓡∂ (n + 1)).boundary M)ᶜ : Set M) :=
    interiorOpensChartedSpace (n := n) (M := M)
  exact existsUnique_integralRelativeClass_of_locallyRealized (E := E) (X := M)
    (A := (𝓡∂ (n + 1)).boundary M) (Module.finrank ℝ E) le_rfl r hrA hrn ha hcpt
    (fun b hb hba => (hcol b hb hba (fun x hx => by
      change r x < b
      rw [(hrA x).mp hx]
      exact hb) integralSingularCoefficients (Module.finrank ℝ E)).1) μ hreal

/-- The local orientation classes of the interior determined by an orientation. -/
noncomputable def orientationLocalClass (o : ManifoldOrientation (𝓡∂ (n + 1)) M (n + 1))
    (x : interiorOpens (n := n) (M := M)) :
    integralLocalHomology (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1)))) x :=
  (existsUnique_integralRelativeFundamentalClassOf o (standardOrientation n)
    (canonicalLocalGenerator n) (canonicalLocalGenerator_bijective n)).choose x

/-- The integral relative fundamental class (in degree `finrank`) determined by an orientation. -/
noncomputable def integralRelativeFundamentalClassAux
    (o : ManifoldOrientation (𝓡∂ (n + 1)) M (n + 1)) :
    integralRelativeHomology (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))))
      ((𝓡∂ (n + 1)).boundary M) :=
  (existsUnique_integralRelativeFundamentalClassOf o (standardOrientation n)
    (canonicalLocalGenerator n) (canonicalLocalGenerator_bijective n)).choose_spec.2.2.exists.choose

theorem orientationCast_neg {V : Type} [AddCommGroup V] [Module ℝ V] {a b : ℕ} (h : a = b)
    (v : Orientation ℝ V (Fin a)) : orientationCast h (-v) = -orientationCast h v := by
  subst h
  rfl

omit [T2Space M] [CompactSpace M] in
theorem interiorTangentOrientation_opposite (o : ManifoldOrientation (𝓡∂ (n + 1)) M (n + 1))
    (x : interiorOpens (n := n) (M := M)) :
    interiorTangentOrientation o.opposite x = -interiorTangentOrientation o x := by
  simp only [interiorTangentOrientation, ManifoldOrientation.opposite_orientation]
  exact orientationCast_neg _ _

private theorem ite_neg_orientation {V : Type} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] {G : Type} [AddCommGroup G] (m w₀ : Orientation ℝ V (Fin (Module.finrank ℝ V)))
    (c : G) [Decidable (-m = w₀)] [Decidable (m = w₀)] :
    (if -m = w₀ then c else -c) = -(if m = w₀ then c else -c) := by
  rcases Orientation.eq_or_eq_neg m w₀ (by simp) with h | h
  · have h1 : ¬ -m = w₀ := by
      rw [h]
      exact fun h' => Module.Ray.ne_neg_self w₀ h'.symm
    rw [ite_eq_right h1, ite_eq_left h]
  · have h1 : -m = w₀ := by rw [h]; exact neg_neg w₀
    have h2 : ¬ m = w₀ := by
      rw [h]
      exact fun h' => Module.Ray.ne_neg_self w₀ h'.symm
    rw [ite_eq_left h1, ite_eq_right h2, neg_neg]

open Classical in
/-- Reversing the orientation negates the local orientation classes. -/
theorem orientationLocalClass_opposite (o : ManifoldOrientation (𝓡∂ (n + 1)) M (n + 1))
    (x : interiorOpens (n := n) (M := M)) :
    orientationLocalClass o.opposite x = -orientationLocalClass o x := by
  let E := EuclideanSpace ℝ (Fin (n + 1))
  let _ := interiorOpensChartedSpace (n := n) (M := M)
  let _ : IsManifold 𝓘(ℝ, E) 1 (interiorOpens (n := n) (M := M)) :=
    (DifferentialGeometry.Manifold.interiorIsManifold (𝓡∂ (n + 1)) ∞
      (M := interiorOpens (n := n) (M := M))).of_le (by simp)
  have h1 := (existsUnique_integralRelativeFundamentalClassOf o.opposite (standardOrientation n)
    (canonicalLocalGenerator n) (canonicalLocalGenerator_bijective n)).choose_spec.1 x x (mem_chart_source E x)
  have h0 := (existsUnique_integralRelativeFundamentalClassOf o (standardOrientation n)
    (canonicalLocalGenerator n) (canonicalLocalGenerator_bijective n)).choose_spec.1 x x (mem_chart_source E x)
  have hinj : Function.Injective
      ((integralRelativeHomologyMap (Module.finrank ℝ E)
        (toContinuousMap (Homeomorph.subRight (chartAt E x x)))
        (show MapsTo (Homeomorph.subRight (chartAt E x x)) ({chartAt E x x}ᶜ : Set E)
          ({0}ᶜ : Set E) from fun _ hz => sub_ne_zero.mpr hz)).comp
        (integralLocalHomologyOpenPartialHomeomorphIso (Module.finrank ℝ E)
          (chartAt E x) x (mem_chart_source E x)).hom.hom) := by
    rw [LinearMap.coe_comp]
    refine Function.Injective.comp ?_ ?_
    · exact (ModuleCat.mono_iff_injective (integralRelativeHomologyHomeomorphIso
        (Module.finrank ℝ E) (Homeomorph.subRight (chartAt E x x)) ({chartAt E x x}ᶜ : Set E)
        ({0}ᶜ : Set E) (fun _ hz => sub_ne_zero.mpr hz)
        (fun z hz heq => by
          apply hz
          change z + chartAt E x x = chartAt E x x at heq
          exact add_right_cancel (heq.trans (zero_add _).symm))).hom).mp inferInstance
    · exact (ModuleCat.mono_iff_injective _).mp inferInstance
  apply hinj
  change _ = _ at h1
  rw [interiorTangentOrientation_opposite] at h1
  erw [Orientation.map_neg, ite_neg_orientation] at h1
  exact h1.trans ((congrArg Neg.neg h0.symm).trans (map_neg _ _).symm)

theorem orientationLocalClass_bijective (o : ManifoldOrientation (𝓡∂ (n + 1)) M (n + 1))
    (x : interiorOpens (n := n) (M := M)) :
    Function.Bijective (fun z : ℤ => z • orientationLocalClass o x) :=
  (existsUnique_integralRelativeFundamentalClassOf o (standardOrientation n)
    (canonicalLocalGenerator n) (canonicalLocalGenerator_bijective n)).choose_spec.2.1 x

/-- The local images of the integral relative fundamental class are the orientation classes. -/
theorem integralRelativeFundamentalClassAux_local
    (o : ManifoldOrientation (𝓡∂ (n + 1)) M (n + 1)) (x : interiorOpens (n := n) (M := M)) :
    integralRelativeHomologyMap (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))))
        (ContinuousMap.id M)
        (show MapsTo (ContinuousMap.id M) ((𝓡∂ (n + 1)).boundary M) ({x.val}ᶜ : Set M) from
          fun _y hy hyx => x.property ((mem_singleton_iff.mp hyx) ▸ hy))
        (integralRelativeFundamentalClassAux o) =
      integralRelativeHomologyMap (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))))
        (⟨Subtype.val, continuous_subtype_val⟩ : C(interiorOpens (n := n) (M := M), M))
        (show MapsTo Subtype.val ({x}ᶜ : Set (interiorOpens (n := n) (M := M)))
          ({x.val}ᶜ : Set M) from
          fun _y hy hyx => hy (Subtype.ext (mem_singleton_iff.mp hyx)))
        (orientationLocalClass o x) :=
  (existsUnique_integralRelativeFundamentalClassOf o (standardOrientation n)
    (canonicalLocalGenerator n) (canonicalLocalGenerator_bijective n)).choose_spec.2.2.exists.choose_spec x

/-- Reversing the orientation negates the integral relative fundamental class. -/
theorem integralRelativeFundamentalClassAux_opposite
    (o : ManifoldOrientation (𝓡∂ (n + 1)) M (n + 1)) :
    integralRelativeFundamentalClassAux o.opposite = -integralRelativeFundamentalClassAux o := by
  have hu := (existsUnique_integralRelativeFundamentalClassOf o.opposite (standardOrientation n)
    (canonicalLocalGenerator n) (canonicalLocalGenerator_bijective n)).choose_spec.2.2
  refine hu.unique (integralRelativeFundamentalClassAux_local o.opposite) (fun x => ?_)
  rw [map_neg, integralRelativeFundamentalClassAux_local o x]
  change _ = integralRelativeHomologyMap _ _ _ (orientationLocalClass o.opposite x)
  rw [orientationLocalClass_opposite, map_neg]

variable (n) in
private theorem finrank_eq_succ :
    Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) = n + 1 := finrank_euclideanSpace_fin

/-- **The integral relative fundamental class** `[M, ∂M] ∈ H_{n+1}(M, ∂M; ℤ)` of an oriented
compact manifold with boundary (normalized by the positive local generator `canonicalLocalGenerator`). -/
noncomputable def integralRelativeFundamentalClass
    (o : ManifoldOrientation (𝓡∂ (n + 1)) M (n + 1)) :
    integralRelativeHomology (n + 1) ((𝓡∂ (n + 1)).boundary M) :=
  cast (congrArg (fun N => (integralRelativeHomology N ((𝓡∂ (n + 1)).boundary M) : Type))
    (finrank_eq_succ n)) (integralRelativeFundamentalClassAux o)

omit [T2Space M] [CompactSpace M] in
private theorem cast_relativeHomology_neg {A : Set M} {N N' : ℕ} (h : N = N')
    (α : integralRelativeHomology N A) :
    cast (congrArg (fun N => (integralRelativeHomology N A : Type)) h) (-α) =
      -cast (congrArg (fun N => (integralRelativeHomology N A : Type)) h) α := by
  subst h
  rfl

theorem integralRelativeFundamentalClass_opposite
    (o : ManifoldOrientation (𝓡∂ (n + 1)) M (n + 1)) :
    integralRelativeFundamentalClass o.opposite = -integralRelativeFundamentalClass o := by
  unfold integralRelativeFundamentalClass
  rw [integralRelativeFundamentalClassAux_opposite]
  exact cast_relativeHomology_neg (finrank_eq_succ n) _

omit [CompactSpace M] in
private theorem localGenerator_of_cast {N N' : ℕ} (h : N = N')
    (μ : ∀ x : interiorOpens (n := n) (M := M), integralLocalHomology N x)
    (hgen : ∀ x, Function.Bijective (fun z : ℤ => z • μ x))
    (α : integralRelativeHomology N ((𝓡∂ (n + 1)).boundary M))
    (hα : ∀ x : interiorOpens (n := n) (M := M),
      integralRelativeHomologyMap N (ContinuousMap.id M)
          (show MapsTo (ContinuousMap.id M) ((𝓡∂ (n + 1)).boundary M) ({x.val}ᶜ : Set M) from
            fun _y hy hyx => x.property ((mem_singleton_iff.mp hyx) ▸ hy)) α =
        integralRelativeHomologyMap N
          (⟨Subtype.val, continuous_subtype_val⟩ : C(interiorOpens (n := n) (M := M), M))
          (show MapsTo Subtype.val ({x}ᶜ : Set (interiorOpens (n := n) (M := M)))
            ({x.val}ᶜ : Set M) from
            fun _y hy hyx => hy (Subtype.ext (mem_singleton_iff.mp hyx))) (μ x))
    (p : M) (hp : p ∉ (𝓡∂ (n + 1)).boundary M) :
    Function.Bijective (fun z : ℤ => z • integralRelativeHomologyMap N' (ContinuousMap.id M)
      (show MapsTo (ContinuousMap.id M) ((𝓡∂ (n + 1)).boundary M) ({p}ᶜ : Set M) from
        fun _x hx hxp => hp ((mem_singleton_iff.mp hxp) ▸ hx))
      (cast (congrArg (fun N => (integralRelativeHomology N ((𝓡∂ (n + 1)).boundary M) : Type)) h)
        α)) := by
  subst h
  let x : interiorOpens (n := n) (M := M) := ⟨p, hp⟩
  have hx := hα x
  have hA : IsClosed ((𝓡∂ (n + 1)).boundary M) :=
    (𝓡∂ (n + 1)).isClosed_boundary (n := ∞) (by simp)
  have hT := bijective_transport_point hA N x
  change Function.Bijective (fun z : ℤ => z • integralRelativeHomologyMap N
    (ContinuousMap.id M) _ α)
  simp only [hx]
  have hcomp : (fun z : ℤ => z • integralRelativeHomologyMap N
      (⟨Subtype.val, continuous_subtype_val⟩ : C((((𝓡∂ (n + 1)).boundary M)ᶜ : Set M), M))
      (show MapsTo Subtype.val ({x}ᶜ : Set (((𝓡∂ (n + 1)).boundary M)ᶜ : Set M))
        ({x.val}ᶜ : Set M) from
        fun _y hy hyx => hy (Subtype.ext (mem_singleton_iff.mp hyx))) (μ x)) =
      (integralRelativeHomologyMap N
        (⟨Subtype.val, continuous_subtype_val⟩ : C((((𝓡∂ (n + 1)).boundary M)ᶜ : Set M), M))
        (show MapsTo Subtype.val ({x}ᶜ : Set (((𝓡∂ (n + 1)).boundary M)ᶜ : Set M))
          ({x.val}ᶜ : Set M) from
          fun _y hy hyx => hy (Subtype.ext (mem_singleton_iff.mp hyx)))) ∘
        (fun z : ℤ => z • μ x) := by
    funext z
    exact (map_zsmul _ z (μ x)).symm
  erw [hcomp]
  exact hT.comp (hgen x)

/-- The integral relative fundamental class generates the local homology at every interior
point. -/
theorem integralRelativeFundamentalClass_localGenerator
    (o : ManifoldOrientation (𝓡∂ (n + 1)) M (n + 1)) (p : M)
    (hp : p ∉ (𝓡∂ (n + 1)).boundary M) :
    Function.Bijective (fun z : ℤ => z • integralRelativeHomologyMap (n + 1) (ContinuousMap.id M)
      (show MapsTo (ContinuousMap.id M) ((𝓡∂ (n + 1)).boundary M) ({p}ᶜ : Set M) from
        fun _x hx hxp => hp ((mem_singleton_iff.mp hxp) ▸ hx))
      (integralRelativeFundamentalClass o)) :=
  localGenerator_of_cast (finrank_eq_succ n) (orientationLocalClass o)
    (orientationLocalClass_bijective o) (integralRelativeFundamentalClassAux o)
    (integralRelativeFundamentalClassAux_local o) p hp

end FundamentalClassDef

end IndexTheory.Topology

namespace IndexTheory.DeRham

open Set TopologicalSpace CategoryTheory
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.SingularPair
open scoped Manifold ContDiff

section BoundarySignature

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  [IsManifold (𝓡∂ (n + 1)) ∞ M] [T2Space M] [CompactSpace M]

/-- **The real relative fundamental class** `[M, ∂M] ∈ H_{n+1}(M, ∂M; ℝ)` of an oriented compact
manifold with boundary: the real image of the integral relative fundamental class. -/
noncomputable def realRelativeFundamentalClass (o : ManifoldOrientation (𝓡∂ (n + 1)) M (n + 1)) :
    (pair (TopCat.of M) ((𝓡∂ (n + 1)).boundary M)).homology (C := ModuleCat.{0} ℝ)
      (ModuleCat.of ℝ (ULift.{0} ℝ)) (n + 1) :=
  realRelativeClass ((𝓡∂ (n + 1)).boundary M) n
    (IndexTheory.Topology.integralRelativeFundamentalClass o)

/-- Reversing the orientation negates the real relative fundamental class. -/
theorem realRelativeFundamentalClass_opposite
    (o : ManifoldOrientation (𝓡∂ (n + 1)) M (n + 1)) :
    realRelativeFundamentalClass o.opposite = -realRelativeFundamentalClass o := by
  unfold realRelativeFundamentalClass
  rw [IndexTheory.Topology.integralRelativeFundamentalClass_opposite, realRelativeClass_neg]

end BoundarySignature

/-- The image cup pairing is linear in the evaluation class: negating the class negates the form. -/
theorem ssetImageCupPairing_neg (P : SSetPair.{0}) (k : ℕ)
    (c : P.homology (C := ModuleCat.{0} ℝ) (ModuleCat.of ℝ (ULift.{0} ℝ)) (2 * k)) :
    ssetImageCupPairing P k (-c) = -ssetImageCupPairing P k c := by
  symm
  apply ssetImageCupPairing_unique
  intro x y
  rw [LinearMap.neg_apply, LinearMap.neg_apply, ssetImageCupPairing_rangeRestrict, map_neg]

section FourDimensional

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 4) M]
  [IsManifold (𝓡∂ 4) ∞ M] [T2Space M] [CompactSpace M]

/-- **Signature form of a compact oriented four-manifold with boundary.** The cup pairing on
`range (H²(M, ∂M; ℝ) → H²(M; ℝ))` evaluated on the real relative fundamental class
`[M, ∂M]` of the orientation is a symmetric nondegenerate form on a finite-dimensional space. -/
theorem boundaryImageCupPairing_two_nondegenerate (o : ManifoldOrientation (𝓡∂ 4) M 4) :
    FiniteDimensional ℝ
        (ssetRelativeToAbsoluteCohomology (pair (TopCat.of M) ((𝓡∂ 4).boundary M)) 2).range ∧
      (ssetImageCupPairing (pair (TopCat.of M) ((𝓡∂ 4).boundary M)) 2
        (realRelativeFundamentalClass (n := 3) o)).IsSymm ∧
      (ssetImageCupPairing (pair (TopCat.of M) ((𝓡∂ 4).boundary M)) 2
        (realRelativeFundamentalClass (n := 3) o)).Nondegenerate := by
  obtain ⟨c, hc, hclass, hcℝ⟩ := exists_integralRelativeCycle_rep ((𝓡∂ 4).boundary M) 3
    (IndexTheory.Topology.integralRelativeFundamentalClass (n := 3) o)
  have hreal : realRelativeFundamentalClass (n := 3) o = complexCycleClass _ 4 ⟨_, hcℝ⟩ :=
    realRelativeClass_eq _ 3 _ c hc hcℝ hclass
  have hgen : ∀ (p : M) (hp : p ∉ (𝓡∂ 4).boundary M), Function.Bijective (fun z : ℤ => z •
      integralRelativeHomologyMap 4 (ContinuousMap.id M)
        (show Set.MapsTo (ContinuousMap.id M) ((𝓡∂ 4).boundary M) ({p}ᶜ : Set M) from
          fun _x hx hxp => hp ((Set.mem_singleton_iff.mp hxp) ▸ hx))
        (moduleHomologyClass ((integralRelativeChains ((𝓡∂ 4).boundary M)).sc 4) ⟨_, hc⟩)) := by
    intro p hp
    rw [hclass]
    exact IndexTheory.Topology.integralRelativeFundamentalClass_localGenerator (n := 3) o p hp
  rw [hreal]
  exact boundaryImageCupPairing_two_nondegenerate_of_fundamentalCycle c hc hcℝ hgen

/-- **The boundary signature** `σ(M) = sigPos − sigNeg` of the image cup pairing of an oriented
compact four-manifold with boundary, evaluated on its real relative fundamental class. -/
noncomputable def boundarySignature (o : ManifoldOrientation (𝓡∂ 4) M 4) : ℤ :=
  (sigPos (LinearMap.BilinMap.toQuadraticMap (ssetImageCupPairing
      (pair (TopCat.of M) ((𝓡∂ 4).boundary M)) 2 (realRelativeFundamentalClass (n := 3) o))) : ℤ) -
    sigNeg (LinearMap.BilinMap.toQuadraticMap (ssetImageCupPairing
      (pair (TopCat.of M) ((𝓡∂ 4).boundary M)) 2 (realRelativeFundamentalClass (n := 3) o)))

/-- Reversing the orientation changes the sign of the boundary signature. -/
theorem boundarySignature_opposite (o : ManifoldOrientation (𝓡∂ 4) M 4) :
    boundarySignature o.opposite = -boundarySignature o := by
  unfold boundarySignature
  rw [realRelativeFundamentalClass_opposite (n := 3)]
  change (sigPos (LinearMap.BilinMap.toQuadraticMap (ssetImageCupPairing
      (pair (TopCat.of M) ((𝓡∂ 4).boundary M)) 2 (-realRelativeFundamentalClass (n := 3) o))) : ℤ) -
    sigNeg (LinearMap.BilinMap.toQuadraticMap (ssetImageCupPairing
      (pair (TopCat.of M) ((𝓡∂ 4).boundary M)) 2 (-realRelativeFundamentalClass (n := 3) o))) = _
  rw [ssetImageCupPairing_neg, LinearMap.BilinMap.toQuadraticMap_neg]
  unfold sigNeg
  rw [neg_neg]
  ring

end FourDimensional

end IndexTheory.DeRham

namespace IndexTheory.DeRham

open Set CategoryTheory
open DifferentialGeometry.Topology DifferentialGeometry.Topology.SingularPair
open scoped Simplicial

section RealUniqueness

variable {X Y : SSet.{0}}

/-- Changing coefficients commutes with chain maps induced by maps of simplicial sets. -/
theorem ssetChainCoeffMap_chainComplexMap (g : ℝ →+ ℝ) (f : X ⟶ Y) (j : ℕ)
    (a : (ssetChains X).X j) :
    ssetChainCoeffMap g j ((SSet.chainComplexMap f (ModuleCat.of ℝ (ULift.{0} ℝ))).f j a) =
      (SSet.chainComplexMap f (ModuleCat.of ℝ (ULift.{0} ℝ))).f j (ssetChainCoeffMap g j a) := by
  obtain ⟨p, rfl⟩ := (ssetChainRepr X j).symm.surjective a
  induction p using Finsupp.induction_linear with
  | zero => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | single σ r =>
    rw [ssetChainRepr_symm_single, ssetChainCoeffMap_ι]
    have h := SSet.ι_chainComplexMap_f X Y f (ModuleCat.of ℝ (ULift.{0} ℝ)) σ
    have h1 := congrArg (fun F => F (ULift.up r)) h
    have h2 := congrArg (fun F => F (ULift.up (g r))) h
    change (SSet.chainComplexMap f (ModuleCat.of ℝ (ULift.{0} ℝ))).f j (X.ιChainComplex (R := (ModuleCat.of ℝ (ULift.{0} ℝ))) σ (ULift.up r)) =
      Y.ιChainComplex (R := (ModuleCat.of ℝ (ULift.{0} ℝ))) (f.app _ σ) (ULift.up r) at h1
    change (SSet.chainComplexMap f (ModuleCat.of ℝ (ULift.{0} ℝ))).f j
        (X.ιChainComplex (R := (ModuleCat.of ℝ (ULift.{0} ℝ))) σ (ULift.up (g r))) =
      Y.ιChainComplex (R := (ModuleCat.of ℝ (ULift.{0} ℝ))) (f.app _ σ) (ULift.up (g r)) at h2
    rw [h1, h2, ssetChainCoeffMap_ι]

/-- Integer coefficients are preserved by natural-number multiples. -/
theorem integral_coeff_nsmul {k : ℕ} (z : (ssetChains X).X k)
    (hz : ∀ σ, ∃ m : ℤ, ssetChainRepr X k z σ = m) (N : ℕ) :
    ∀ σ, ∃ m : ℤ, ssetChainRepr X k ((N : ℝ) • z) σ = m := by
  intro σ
  obtain ⟨m, hm⟩ := hz σ
  refine ⟨N * m, ?_⟩
  rw [map_smul, Finsupp.smul_apply, hm, smul_eq_mul]
  push_cast
  ring

/-- In the relative chains of a simplicial pair, the kernel of the projection is spanned by the
subcomplex chains. -/
theorem exists_chainComplexMap_of_chainComplexπ_eq_zero (P : SSetPair.{0}) (j : ℕ)
    (c : (ssetChains P.right).X j)
    (hc : (P.chainComplexπ (ModuleCat.of ℝ (ULift.{0} ℝ))).f j c = 0) :
    ∃ a : (ssetChains P.left).X j,
      (SSet.chainComplexMap P.hom (ModuleCat.of ℝ (ULift.{0} ℝ))).f j a = c := by
  have hS := (P.shortExact_chainComplexShortComplex (ModuleCat.of ℝ (ULift.{0} ℝ))).map_of_exact
    (HomologicalComplex.eval (ModuleCat.{0} ℝ) (ComplexShape.down ℕ) j)
  obtain ⟨a, ha⟩ := (ShortComplex.moduleCat_exact_iff _).mp hS.exact c hc
  exact ⟨a, ha⟩

private theorem exists_d_prev_of_d_succ {C : ChainComplex (ModuleCat.{0} ℤ) ℕ} (m j : ℕ)
    (hj : j = m + 1) (b : C.X (m + 1)) :
    ∃ b' : C.X j, (C.d j m).hom b' = (C.d (m + 1) m).hom b := by
  subst hj
  exact ⟨b, rfl⟩

section IntegralSide

variable {T : Type} [TopologicalSpace T]

theorem integralRelativeCycle_of_d_eq (A : Set T) (j : ℕ) (v : (integralSingularChains T).X (j + 1))
    (a : (integralSingularChains (A : Set T)).X j)
    (h : (integralSingularChains T).d (j + 1) j v =
      (integralSingularChainMap (singularSubspaceInclusion A)).f j a) :
    (integralRelativeChainSequence A).g.f (j + 1) v ∈
      LinearMap.ker ((integralRelativeChains A).sc (j + 1)).g.hom := by
  change ((integralRelativeChains A).d (j + 1) ((ComplexShape.down ℕ).next (j + 1))).hom
    ((integralRelativeChainSequence A).g.f (j + 1) v) = 0
  rw [ChainComplex.next_nat_succ]
  have hcomm := congrArg (fun F => F v) (congrArg ModuleCat.Hom.hom
    ((integralRelativeChainSequence A).g.comm (j + 1) j))
  change (integralRelativeChains A).d (j + 1) j ((integralRelativeChainSequence A).g.f (j + 1) v) =
    (integralRelativeChainSequence A).g.f j ((integralSingularChains T).d (j + 1) j v) at hcomm
  rw [hcomm, h]
  exact congrArg (fun F => F a) (congrArg ModuleCat.Hom.hom
    (congrArg (fun φ => HomologicalComplex.Hom.f φ j) (integralRelativeChainSequence A).zero))

theorem integralRelativeHomologyMap_id_class (A B : Set T) (hAB : A ⊆ B) (j : ℕ)
    (c : (integralSingularChains T).X (j + 1))
    (hcA : (integralRelativeChainSequence A).g.f (j + 1) c ∈
      LinearMap.ker ((integralRelativeChains A).sc (j + 1)).g.hom)
    (hcB : (integralRelativeChainSequence B).g.f (j + 1) c ∈
      LinearMap.ker ((integralRelativeChains B).sc (j + 1)).g.hom) :
    integralRelativeHomologyMap (j + 1) (ContinuousMap.id T)
        (show MapsTo (ContinuousMap.id T) A B from hAB)
        (moduleHomologyClass ((integralRelativeChains A).sc (j + 1)) ⟨_, hcA⟩) =
      moduleHomologyClass ((integralRelativeChains B).sc (j + 1)) ⟨_, hcB⟩ := by
  have hm := moduleHomologyClass_map ((HomologicalComplex.shortComplexFunctor _ _ (j + 1)).map
    (integralRelativeChainMap (ContinuousMap.id T)
      (show MapsTo (ContinuousMap.id T) A B from hAB))) ⟨_, hcA⟩
  refine hm.trans (congrArg _ (Subtype.ext ?_))
  have hcomm := congrArg (fun F => F c) (congrArg ModuleCat.Hom.hom (congrArg
    (fun φ => HomologicalComplex.Hom.f φ (j + 1))
    (integralRelativeSequenceMap (ContinuousMap.id T)
      (show MapsTo (ContinuousMap.id T) A B from hAB)).comm₂₃))
  change (integralRelativeChainSequence B).g.f (j + 1)
      ((integralSingularChainMap (ContinuousMap.id T)).f (j + 1) c) =
    (integralRelativeChainMap (ContinuousMap.id T)
      (show MapsTo (ContinuousMap.id T) A B from hAB)).f (j + 1)
      ((integralRelativeChainSequence A).g.f (j + 1) c) at hcomm
  have hid : (integralSingularChainMap (ContinuousMap.id T)).f (j + 1) c = c := by
    change (((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj integralSingularCoefficients).map
      (𝟙 (TopCat.of T))).f (j + 1) c = c
    rw [CategoryTheory.Functor.map_id]
    rfl
  rw [hid] at hcomm
  exact hcomm.symm

theorem integralRelativeClass_zsmul_eq_zero (B : Set T) (j : ℕ)
    (v : (integralSingularChains T).X (j + 1))
    (hv : (integralRelativeChainSequence B).g.f (j + 1) v ∈
      LinearMap.ker ((integralRelativeChains B).sc (j + 1)).g.hom)
    (N : ℤ) (u : (integralSingularChains T).X (j + 1 + 1))
    (e : (integralSingularChains (B : Set T)).X (j + 1))
    (h : N • v - (integralSingularChains T).d (j + 1 + 1) (j + 1) u =
      (integralSingularChainMap (singularSubspaceInclusion B)).f (j + 1) e) :
    N • moduleHomologyClass ((integralRelativeChains B).sc (j + 1)) ⟨_, hv⟩ = 0 := by
  rw [← map_zsmul]
  apply (moduleHomologyClass_eq_zero_iff _ _).mpr
  obtain ⟨b, hb⟩ := exists_d_prev_of_d_succ (C := integralRelativeChains B) (j + 1) _
    (ChainComplex.prev ℕ (j + 1)) ((integralRelativeChainSequence B).g.f (j + 1 + 1) u)
  refine ⟨b, ?_⟩
  change ((integralRelativeChains B).d ((ComplexShape.down ℕ).prev (j + 1)) (j + 1)).hom b =
    N • (integralRelativeChainSequence B).g.f (j + 1) v
  rw [hb]
  have hcomm := congrArg (fun F => F u) (congrArg ModuleCat.Hom.hom
    ((integralRelativeChainSequence B).g.comm (j + 1 + 1) (j + 1)))
  change (integralRelativeChains B).d (j + 1 + 1) (j + 1)
      ((integralRelativeChainSequence B).g.f (j + 1 + 1) u) =
    (integralRelativeChainSequence B).g.f (j + 1)
      ((integralSingularChains T).d (j + 1 + 1) (j + 1) u) at hcomm
  have hdu : (integralSingularChains T).d (j + 1 + 1) (j + 1) u =
      N • v - (integralSingularChainMap (singularSubspaceInclusion B)).f (j + 1) e := by
    rw [← h]
    abel
  have hzero := congrArg (fun F => F e) (congrArg ModuleCat.Hom.hom
    (congrArg (fun φ => HomologicalComplex.Hom.f φ (j + 1)) (integralRelativeChainSequence B).zero))
  change (integralRelativeChainSequence B).g.f (j + 1)
    ((integralSingularChainMap (singularSubspaceInclusion B)).f (j + 1) e) = 0 at hzero
  erw [hcomm, hdu, map_sub, map_zsmul, hzero, sub_zero]

end IntegralSide

section Lifts

variable {T : Type} [TopologicalSpace T]

private theorem integral_coeff_mul {S : SSet.{0}} {k : ℕ} (z : (ssetChains S).X k) (N₁ N₂ : ℕ)
    (hz : ∀ σ, ∃ m : ℤ, ssetChainRepr S k ((N₁ : ℝ) • z) σ = m) :
    ∀ σ, ∃ m : ℤ, ssetChainRepr S k (((N₁ * N₂ : ℕ) : ℝ) • z) σ = m := by
  have h := integral_coeff_nsmul ((N₁ : ℝ) • z) hz N₂
  intro σ
  obtain ⟨m, hm⟩ := h σ
  refine ⟨m, ?_⟩
  rw [← hm, smul_smul]
  push_cast
  rw [mul_comm]

/-- Clearing denominators of a real relative cycle of `(T, A)` with rational coefficients gives
an integral relative cycle. -/
theorem exists_integral_lift_of_rational (A : Set T) (j : ℕ)
    (v : (ssetChains (TopCat.toSSet.obj (TopCat.of T))).X (j + 1))
    (a : (ssetChains (TopCat.toSSet.obj (TopCat.of (A : Set T)))).X j)
    (hva : (SSet.chainComplexMap (TopCat.toSSet.map (TopCat.ofHom (singularSubspaceInclusion A)))
        (ModuleCat.of ℝ (ULift.{0} ℝ))).f j a =
      (ssetChains (TopCat.toSSet.obj (TopCat.of T))).d (j + 1) j v)
    (hv : ∃ N : ℕ, N ≠ 0 ∧ ∀ σ, ∃ m : ℤ,
      ssetChainRepr (TopCat.toSSet.obj (TopCat.of T)) (j + 1) ((N : ℝ) • v) σ = m)
    (ha : ∃ N : ℕ, N ≠ 0 ∧ ∀ σ, ∃ m : ℤ,
      ssetChainRepr (TopCat.toSSet.obj (TopCat.of (A : Set T))) j ((N : ℝ) • a) σ = m) :
    ∃ (N : ℕ) (_ : N ≠ 0) (vZ : (integralSingularChains T).X (j + 1))
      (aZ : (integralSingularChains (A : Set T)).X j),
      intChainToReal (j + 1) vZ = (N : ℝ) • v ∧ intChainToReal j aZ = (N : ℝ) • a ∧
      (integralSingularChains T).d (j + 1) j vZ =
        (integralSingularChainMap (singularSubspaceInclusion A)).f j aZ := by
  obtain ⟨N₁, hN₁, hv₁⟩ := hv
  obtain ⟨N₂, hN₂, ha₂⟩ := ha
  have hvN := integral_coeff_mul v N₁ N₂ hv₁
  have haN : ∀ σ, ∃ m : ℤ, ssetChainRepr _ j (((N₁ * N₂ : ℕ) : ℝ) • a) σ = m := by
    rw [mul_comm]
    exact integral_coeff_mul a N₂ N₁ ha₂
  obtain ⟨vZ, hvZ⟩ := exists_intChainToReal_eq (j + 1) _ hvN
  obtain ⟨aZ, haZ⟩ := exists_intChainToReal_eq j _ haN
  refine ⟨N₁ * N₂, Nat.mul_ne_zero hN₁ hN₂, vZ, aZ, hvZ, haZ, ?_⟩
  apply intChainToReal_injective
  rw [intChainToReal_map, ← intChainToReal_d, hvZ, haZ, map_smul, map_smul, hva]

/-- Clearing denominators of a real local boundary relation for an integral chain. -/
theorem exists_integral_local_relation (B : Set T) (j : ℕ)
    (v : (ssetChains (TopCat.toSSet.obj (TopCat.of T))).X (j + 1))
    (N : ℕ) (vZ : (integralSingularChains T).X (j + 1))
    (hvZ : intChainToReal (j + 1) vZ = (N : ℝ) • v)
    (u : (ssetChains (TopCat.toSSet.obj (TopCat.of T))).X (j + 1 + 1))
    (e : (ssetChains (TopCat.toSSet.obj (TopCat.of (B : Set T)))).X (j + 1))
    (hrel : v - (ssetChains (TopCat.toSSet.obj (TopCat.of T))).d (j + 1 + 1) (j + 1) u =
      (SSet.chainComplexMap (TopCat.toSSet.map (TopCat.ofHom (singularSubspaceInclusion B)))
        (ModuleCat.of ℝ (ULift.{0} ℝ))).f (j + 1) e)
    (hu : ∃ N : ℕ, N ≠ 0 ∧ ∀ σ, ∃ m : ℤ,
      ssetChainRepr (TopCat.toSSet.obj (TopCat.of T)) (j + 1 + 1) ((N : ℝ) • u) σ = m)
    (he : ∃ N : ℕ, N ≠ 0 ∧ ∀ σ, ∃ m : ℤ,
      ssetChainRepr (TopCat.toSSet.obj (TopCat.of (B : Set T))) (j + 1) ((N : ℝ) • e) σ = m) :
    ∃ (M : ℕ) (_ : M ≠ 0) (uZ : (integralSingularChains T).X (j + 1 + 1))
      (eZ : (integralSingularChains (B : Set T)).X (j + 1)),
      ((M : ℤ)) • vZ - (integralSingularChains T).d (j + 1 + 1) (j + 1) uZ =
        (integralSingularChainMap (singularSubspaceInclusion B)).f (j + 1) eZ := by
  obtain ⟨Nu, hNu, hu'⟩ := hu
  obtain ⟨Ne, hNe, he'⟩ := he
  have huN := integral_coeff_mul u Nu (Ne * N) hu'
  have heN := integral_coeff_mul e Ne (Nu * N) he'
  obtain ⟨uZ, huZ⟩ := exists_intChainToReal_eq (j + 1 + 1) _ huN
  obtain ⟨eZ, heZ⟩ := exists_intChainToReal_eq (j + 1) _ heN
  refine ⟨Nu * Ne, Nat.mul_ne_zero hNu hNe, uZ, eZ, ?_⟩
  apply intChainToReal_injective
  rw [map_sub, map_zsmul, ← intChainToReal_d, huZ, hvZ, intChainToReal_map, heZ,
    ← Int.cast_smul_eq_zsmul ℝ, smul_smul, map_smul, map_smul]
  have hc1 : (((Nu * Ne : ℕ) : ℤ) : ℝ) * (N : ℝ) = ((Nu * (Ne * N) : ℕ) : ℝ) := by
    push_cast
    ring
  have hc2 : ((Ne * (Nu * N) : ℕ) : ℝ) = ((Nu * (Ne * N) : ℕ) : ℝ) := by
    push_cast
    ring
  rw [hc1, hc2, ← smul_sub, hrel]

/-- A real relative cycle whose real image is the real image of an integral relative boundary
has zero real class. -/
theorem realRelativeClass_eq_zero_of_integral (A : Set T) (j : ℕ)
    (v : (ssetChains (TopCat.toSSet.obj (TopCat.of T))).X (j + 1))
    (hcyc : ((pair (TopCat.of T) A).chainComplexπ (ModuleCat.of ℝ (ULift.{0} ℝ))).f (j + 1) v ∈
      complexCycles ((pair (TopCat.of T) A).chainComplex (ModuleCat.of ℝ (ULift.{0} ℝ))) (j + 1))
    (N : ℕ) (hN : N ≠ 0) (vZ : (integralSingularChains T).X (j + 1))
    (hvZ : intChainToReal (j + 1) vZ = (N : ℝ) • v)
    (t : (integralSingularChains T).X (j + 1 + 1))
    (e : (integralSingularChains (A : Set T)).X (j + 1))
    (hte : vZ = (integralSingularChains T).d (j + 1 + 1) (j + 1) t +
      (integralSingularChainMap (singularSubspaceInclusion A)).f (j + 1) e) :
    complexCycleClass _ (j + 1) ⟨_, hcyc⟩ = 0 := by
  have hsmul : ((N : ℝ)) • complexCycleClass _ (j + 1) ⟨_, hcyc⟩ = 0 := by
    rw [← map_smul]
    apply (complexCycleClass_eq_zero_iff _ _ _).mpr
    refine ⟨((pair (TopCat.of T) A).chainComplexπ (ModuleCat.of ℝ (ULift.{0} ℝ))).f (j + 1 + 1)
      (intChainToReal (j + 1 + 1) t), ?_⟩
    have hπd := congrArg (fun F => F (intChainToReal (j + 1 + 1) t)) (congrArg ModuleCat.Hom.hom
      (((pair (TopCat.of T) A).chainComplexπ (ModuleCat.of ℝ (ULift.{0} ℝ))).comm (j + 1 + 1)
        (j + 1)))
    have hzero := congrArg (fun F => F (intChainToReal (j + 1) e)) (congrArg ModuleCat.Hom.hom
      ((pair (TopCat.of T) A).chainComplex_condition_f (ModuleCat.of ℝ (ULift.{0} ℝ)) (j + 1)))
    have hzero' : ((pair (TopCat.of T) A).chainComplexπ (ModuleCat.of ℝ (ULift.{0} ℝ))).f (j + 1)
        ((SSet.chainComplexMap (TopCat.toSSet.map (TopCat.ofHom (singularSubspaceInclusion A)))
          (ModuleCat.of ℝ (ULift.{0} ℝ))).f (j + 1) (intChainToReal (j + 1) e)) = 0 := hzero
    have hreal : (N : ℝ) • v = (ssetChains (TopCat.toSSet.obj (TopCat.of T))).d (j + 1 + 1) (j + 1)
        (intChainToReal (j + 1 + 1) t) +
        (SSet.chainComplexMap (TopCat.toSSet.map (TopCat.ofHom (singularSubspaceInclusion A)))
          (ModuleCat.of ℝ (ULift.{0} ℝ))).f (j + 1) (intChainToReal (j + 1) e) := by
      rw [← hvZ, hte, map_add, intChainToReal_d, intChainToReal_map]
    have h2 : (ssetChains (TopCat.toSSet.obj (TopCat.of T))).d (j + 1 + 1) (j + 1)
        (intChainToReal (j + 1 + 1) t) = (N : ℝ) • v -
        (SSet.chainComplexMap (TopCat.toSSet.map (TopCat.ofHom (singularSubspaceInclusion A)))
          (ModuleCat.of ℝ (ULift.{0} ℝ))).f (j + 1) (intChainToReal (j + 1) e) := by
      rw [hreal]
      abel
    refine hπd.trans ?_
    change ((pair (TopCat.of T) A).chainComplexπ (ModuleCat.of ℝ (ULift.{0} ℝ))).f (j + 1)
      ((ssetChains (TopCat.toSSet.obj (TopCat.of T))).d (j + 1 + 1) (j + 1)
        (intChainToReal (j + 1 + 1) t)) = (N : ℝ) • (((pair (TopCat.of T) A).chainComplexπ
          (ModuleCat.of ℝ (ULift.{0} ℝ))).f (j + 1) v)
    rw [h2]
    erw [map_sub, hzero', sub_zero, map_smul]
  exact (smul_eq_zero.mp hsmul).resolve_left (Nat.cast_ne_zero.mpr hN)

theorem integralSingularChainMap_subspaceInclusion_factor (A B : Set T) (hAB : A ⊆ B) (j : ℕ)
    (a : (integralSingularChains (A : Set T)).X j) :
    (integralSingularChainMap (singularSubspaceInclusion A)).f j a =
      (integralSingularChainMap (singularSubspaceInclusion B)).f j
        ((integralSingularChainMap (⟨Set.inclusion hAB, continuous_inclusion hAB⟩ :
          C((A : Set T), (B : Set T)))).f j a) := by
  have h := integralSingularChainMap_comp (⟨Set.inclusion hAB, continuous_inclusion hAB⟩ :
    C((A : Set T), (B : Set T))) (singularSubspaceInclusion B)
  exact congrArg (fun F => F a) (congrArg ModuleCat.Hom.hom
    (congrArg (fun φ => HomologicalComplex.Hom.f φ j) h))

/-- **Each rational component of a real relative cycle with vanishing local classes is a
boundary**, provided integral relative classes are detected by their local images and the local
groups are torsion free. -/
theorem coeff_realRelativeClass_eq_zero {ι : Type} (A : Set T) (B : ι → Set T)
    (hAB : ∀ i, A ⊆ B i) (j : ℕ)
    (hint : ∀ α : integralRelativeHomology (j + 1) A,
      (∀ i, integralRelativeHomologyMap (j + 1) (ContinuousMap.id T)
        (show MapsTo (ContinuousMap.id T) A (B i) from hAB i) α = 0) → α = 0)
    (htors : ∀ i (β : integralRelativeHomology (j + 1) (B i)) (N : ℕ), N ≠ 0 →
      ((N : ℤ)) • β = 0 → β = 0)
    (w : (ssetChains (TopCat.toSSet.obj (TopCat.of T))).X (j + 1))
    (a : (ssetChains (TopCat.toSSet.obj (TopCat.of (A : Set T)))).X j)
    (hwa : (SSet.chainComplexMap (TopCat.toSSet.map (TopCat.ofHom (singularSubspaceInclusion A)))
        (ModuleCat.of ℝ (ULift.{0} ℝ))).f j a =
      (ssetChains (TopCat.toSSet.obj (TopCat.of T))).d (j + 1) j w)
    (hloc : ∀ i, ∃ (u : (ssetChains (TopCat.toSSet.obj (TopCat.of T))).X (j + 1 + 1))
      (e : (ssetChains (TopCat.toSSet.obj (TopCat.of (B i : Set T)))).X (j + 1)),
      w - (ssetChains (TopCat.toSSet.obj (TopCat.of T))).d (j + 1 + 1) (j + 1) u =
        (SSet.chainComplexMap (TopCat.toSSet.map (TopCat.ofHom (singularSubspaceInclusion (B i))))
          (ModuleCat.of ℝ (ULift.{0} ℝ))).f (j + 1) e)
    (k : Module.Basis.ofVectorSpaceIndex ℚ ℝ)
    (hcyc : ((pair (TopCat.of T) A).chainComplexπ (ModuleCat.of ℝ (ULift.{0} ℝ))).f (j + 1)
        (ssetChainCoeffMap (hamelCoord k) (j + 1) w) ∈
      complexCycles ((pair (TopCat.of T) A).chainComplex (ModuleCat.of ℝ (ULift.{0} ℝ))) (j + 1)) :
    complexCycleClass _ (j + 1) ⟨_, hcyc⟩ = 0 := by
  have hva : (SSet.chainComplexMap (TopCat.toSSet.map (TopCat.ofHom (singularSubspaceInclusion A)))
      (ModuleCat.of ℝ (ULift.{0} ℝ))).f j (ssetChainCoeffMap (hamelCoord k) j a) =
      (ssetChains (TopCat.toSSet.obj (TopCat.of T))).d (j + 1) j
        (ssetChainCoeffMap (hamelCoord k) (j + 1) w) := by
    rw [← ssetChainCoeffMap_chainComplexMap, hwa, ssetChains_d_ssetChainCoeffMap]
  obtain ⟨N, hN, vZ, aZ, hvZ, -, hd⟩ := exists_integral_lift_of_rational A j _ _ hva
    (exists_integral_multiple w k) (exists_integral_multiple a k)
  have hc := integralRelativeCycle_of_d_eq A j vZ aZ hd
  have hα : moduleHomologyClass ((integralRelativeChains A).sc (j + 1)) ⟨_, hc⟩ = 0 := by
    apply hint
    intro i
    obtain ⟨u, e, hue⟩ := hloc i
    have hrel : ssetChainCoeffMap (hamelCoord k) (j + 1) w -
        (ssetChains (TopCat.toSSet.obj (TopCat.of T))).d (j + 1 + 1) (j + 1)
          (ssetChainCoeffMap (hamelCoord k) (j + 1 + 1) u) =
        (SSet.chainComplexMap (TopCat.toSSet.map (TopCat.ofHom (singularSubspaceInclusion (B i))))
          (ModuleCat.of ℝ (ULift.{0} ℝ))).f (j + 1) (ssetChainCoeffMap (hamelCoord k) (j + 1) e) := by
      rw [ssetChains_d_ssetChainCoeffMap, ← map_sub, hue, ssetChainCoeffMap_chainComplexMap]
    obtain ⟨M, hM, uZ, eZ, hMrel⟩ := exists_integral_local_relation (B i) j _ N vZ hvZ _ _ hrel
      (exists_integral_multiple u k) (exists_integral_multiple e k)
    have hdB : (integralSingularChains T).d (j + 1) j vZ =
        (integralSingularChainMap (singularSubspaceInclusion (B i))).f j
          ((integralSingularChainMap (⟨Set.inclusion (hAB i), continuous_inclusion (hAB i)⟩ :
            C((A : Set T), (B i : Set T)))).f j aZ) := by
      rw [hd, integralSingularChainMap_subspaceInclusion_factor A (B i) (hAB i)]
    have hcB := integralRelativeCycle_of_d_eq (B i) j vZ _ hdB
    rw [integralRelativeHomologyMap_id_class A (B i) (hAB i) j vZ hc hcB]
    exact htors i _ M hM (integralRelativeClass_zsmul_eq_zero (B i) j vZ hcB M uZ eZ hMrel)
  have hc0 : (integralRelativeChainSequence A).g.f (j + 1) 0 ∈
      LinearMap.ker ((integralRelativeChains A).sc (j + 1)).g.hom := by
    rw [map_zero]
    exact Submodule.zero_mem _
  have h00 : moduleHomologyClass ((integralRelativeChains A).sc (j + 1)) ⟨_, hc⟩ =
      moduleHomologyClass ((integralRelativeChains A).sc (j + 1)) ⟨_, hc0⟩ := by
    rw [hα]
    symm
    convert map_zero (moduleHomologyClass ((integralRelativeChains A).sc (j + 1))) using 2
    apply Subtype.ext
    exact map_zero _
  obtain ⟨t, e, hte⟩ := exists_boundary_add_subspace_of_integral_eq A j vZ 0 hc hc0 h00
  rw [sub_zero] at hte
  exact realRelativeClass_eq_zero_of_integral A j _ hcyc N hN vZ hvZ t e hte

theorem pairMap_id_chainComplexπ (A B : Set T) (hAB : A ⊆ B) (j : ℕ)
    (w : (ssetChains (TopCat.toSSet.obj (TopCat.of T))).X j) :
    (SSetPair.chainComplexMap (pairMap (𝟙 (TopCat.of T))
        (show Set.MapsTo (𝟙 (TopCat.of T)) A B from fun _ hx => hAB hx))
      (ModuleCat.of ℝ (ULift.{0} ℝ))).f j
      (((pair (TopCat.of T) A).chainComplexπ (ModuleCat.of ℝ (ULift.{0} ℝ))).f j w) =
    ((pair (TopCat.of T) B).chainComplexπ (ModuleCat.of ℝ (ULift.{0} ℝ))).f j w := by
  have hnat := congrArg (fun F => (F.f j).hom w)
    (((SSetPair.chainComplexFunctorπ (ModuleCat.{0} ℝ)).app
      (ModuleCat.of ℝ (ULift.{0} ℝ))).naturality (pairMap (𝟙 (TopCat.of T))
        (show Set.MapsTo (𝟙 (TopCat.of T)) A B from fun _ hx => hAB hx)))
  change ((pair (TopCat.of T) B).chainComplexπ (ModuleCat.of ℝ (ULift.{0} ℝ))).f j
      ((SSet.chainComplexMap (TopCat.toSSet.map (𝟙 (TopCat.of T)))
        (ModuleCat.of ℝ (ULift.{0} ℝ))).f j w) =
    (SSetPair.chainComplexMap (pairMap (𝟙 (TopCat.of T))
        (show Set.MapsTo (𝟙 (TopCat.of T)) A B from fun _ hx => hAB hx))
      (ModuleCat.of ℝ (ULift.{0} ℝ))).f j
      (((pair (TopCat.of T) A).chainComplexπ (ModuleCat.of ℝ (ULift.{0} ℝ))).f j w) at hnat
  have hid : (SSet.chainComplexMap (TopCat.toSSet.map (𝟙 (TopCat.of T)))
      (ModuleCat.of ℝ (ULift.{0} ℝ))).f j w = w := by
    rw [CategoryTheory.Functor.map_id]
    change ((((SSet.chainComplexFunctor (ModuleCat.{0} ℝ)).obj
      (ModuleCat.of ℝ (ULift.{0} ℝ))).map (𝟙 _)).f j) w = w
    rw [CategoryTheory.Functor.map_id]
    rfl
  rw [← hnat, hid]

theorem pairMap_id_homologyMap_complexCycleClass (A B : Set T) (hAB : A ⊆ B) (j : ℕ)
    (w : (ssetChains (TopCat.toSSet.obj (TopCat.of T))).X (j + 1))
    (hA : ((pair (TopCat.of T) A).chainComplexπ (ModuleCat.of ℝ (ULift.{0} ℝ))).f (j + 1) w ∈
      complexCycles ((pair (TopCat.of T) A).chainComplex (ModuleCat.of ℝ (ULift.{0} ℝ))) (j + 1))
    (hB : ((pair (TopCat.of T) B).chainComplexπ (ModuleCat.of ℝ (ULift.{0} ℝ))).f (j + 1) w ∈
      complexCycles ((pair (TopCat.of T) B).chainComplex (ModuleCat.of ℝ (ULift.{0} ℝ))) (j + 1)) :
    SSetPair.homologyMap (pairMap (𝟙 (TopCat.of T)) (show Set.MapsTo (𝟙 (TopCat.of T)) A B from
        fun _ hx => hAB hx)) (ModuleCat.of ℝ (ULift.{0} ℝ)) (j + 1)
        (complexCycleClass _ (j + 1) ⟨_, hA⟩) =
      complexCycleClass _ (j + 1) ⟨_, hB⟩ := by
  rw [homologyMap_complexCycleClass]
  congr 1
  apply Subtype.ext
  have hnat := congrArg (fun F => (F.f (j + 1)).hom w)
    (((SSetPair.chainComplexFunctorπ (ModuleCat.{0} ℝ)).app
      (ModuleCat.of ℝ (ULift.{0} ℝ))).naturality (pairMap (𝟙 (TopCat.of T))
        (show Set.MapsTo (𝟙 (TopCat.of T)) A B from fun _ hx => hAB hx)))
  change ((pair (TopCat.of T) B).chainComplexπ (ModuleCat.of ℝ (ULift.{0} ℝ))).f (j + 1)
      ((SSet.chainComplexMap (TopCat.toSSet.map (𝟙 (TopCat.of T)))
        (ModuleCat.of ℝ (ULift.{0} ℝ))).f (j + 1) w) =
    (SSetPair.chainComplexMap (pairMap (𝟙 (TopCat.of T))
        (show Set.MapsTo (𝟙 (TopCat.of T)) A B from fun _ hx => hAB hx))
      (ModuleCat.of ℝ (ULift.{0} ℝ))).f (j + 1)
      (((pair (TopCat.of T) A).chainComplexπ (ModuleCat.of ℝ (ULift.{0} ℝ))).f (j + 1) w) at hnat
  have hid : (SSet.chainComplexMap (TopCat.toSSet.map (𝟙 (TopCat.of T)))
      (ModuleCat.of ℝ (ULift.{0} ℝ))).f (j + 1) w = w := by
    rw [CategoryTheory.Functor.map_id]
    change ((((SSet.chainComplexFunctor (ModuleCat.{0} ℝ)).obj
      (ModuleCat.of ℝ (ULift.{0} ℝ))).map (𝟙 _)).f (j + 1)) w = w
    rw [CategoryTheory.Functor.map_id]
    rfl
  change (SSetPair.chainComplexMap (pairMap (𝟙 (TopCat.of T))
        (show Set.MapsTo (𝟙 (TopCat.of T)) A B from fun _ hx => hAB hx))
      (ModuleCat.of ℝ (ULift.{0} ℝ))).f (j + 1)
      (((pair (TopCat.of T) A).chainComplexπ (ModuleCat.of ℝ (ULift.{0} ℝ))).f (j + 1) w) =
    ((pair (TopCat.of T) B).chainComplexπ (ModuleCat.of ℝ (ULift.{0} ℝ))).f (j + 1) w
  rw [← hnat, hid]

/-- **Real relative classes are detected by their local images**, once integral relative classes
are (with torsion-free local groups). The proof splits a real relative cycle into rational
Hamel components and clears denominators. -/
theorem realRelativeHomology_eq_zero_of_local {ι : Type} (A : Set T) (B : ι → Set T)
    (hAB : ∀ i, A ⊆ B i) (j : ℕ)
    (hint : ∀ α : integralRelativeHomology (j + 1) A,
      (∀ i, integralRelativeHomologyMap (j + 1) (ContinuousMap.id T)
        (show MapsTo (ContinuousMap.id T) A (B i) from hAB i) α = 0) → α = 0)
    (htors : ∀ i (β : integralRelativeHomology (j + 1) (B i)) (N : ℕ), N ≠ 0 →
      ((N : ℤ)) • β = 0 → β = 0)
    (y : (pair (TopCat.of T) A).homology (C := ModuleCat.{0} ℝ) (ModuleCat.of ℝ (ULift.{0} ℝ))
      (j + 1))
    (hy : ∀ i, SSetPair.homologyMap (pairMap (𝟙 (TopCat.of T))
        (show Set.MapsTo (𝟙 (TopCat.of T)) A (B i) from fun _ hx => hAB i hx))
        (ModuleCat.of ℝ (ULift.{0} ℝ)) (j + 1) y = 0) :
    y = 0 := by
  obtain ⟨z, rfl⟩ := complexCycleClass_surjective _ (j + 1) y
  obtain ⟨w₀, hw₀⟩ := (ModuleCat.epi_iff_surjective
    (((pair (TopCat.of T) A).chainComplexπ (ModuleCat.of ℝ (ULift.{0} ℝ))).f (j + 1))).mp
      inferInstance z.val
  let w : (ssetChains (TopCat.toSSet.obj (TopCat.of T))).X (j + 1) := w₀
  have hw : ((pair (TopCat.of T) A).chainComplexπ (ModuleCat.of ℝ (ULift.{0} ℝ))).f (j + 1) w =
      z.val := hw₀
  have hπ : ∀ (P : SSetPair.{0}) (x : (ssetChains P.right).X (j + 1)),
      (P.chainComplexπ (ModuleCat.of ℝ (ULift.{0} ℝ))).f (j + 1) x ∈
        complexCycles (P.chainComplex (ModuleCat.of ℝ (ULift.{0} ℝ))) (j + 1) →
      (P.chainComplexπ (ModuleCat.of ℝ (ULift.{0} ℝ))).f j
        ((ssetChains P.right).d (j + 1) j x) = 0 := by
    intro P x hx
    rw [mem_complexCycles_succ] at hx
    have hc := congrArg (fun F => F x) (congrArg ModuleCat.Hom.hom
      ((P.chainComplexπ (ModuleCat.of ℝ (ULift.{0} ℝ))).comm (j + 1) j))
    change (P.chainComplex (ModuleCat.of ℝ (ULift.{0} ℝ))).d (j + 1) j
        ((P.chainComplexπ (ModuleCat.of ℝ (ULift.{0} ℝ))).f (j + 1) x) =
      (P.chainComplexπ (ModuleCat.of ℝ (ULift.{0} ℝ))).f j ((ssetChains P.right).d (j + 1) j x)
      at hc
    rw [← hc]
    exact hx
  have hwz : ((pair (TopCat.of T) A).chainComplexπ (ModuleCat.of ℝ (ULift.{0} ℝ))).f (j + 1) w ∈
      complexCycles ((pair (TopCat.of T) A).chainComplex (ModuleCat.of ℝ (ULift.{0} ℝ))) (j + 1) :=
    hw ▸ z.property
  have hz : z = ⟨_, hwz⟩ := Subtype.ext hw.symm
  obtain ⟨a₀, ha₀⟩ := exists_chainComplexMap_of_chainComplexπ_eq_zero (pair (TopCat.of T) A) j _
    (hπ _ w hwz)
  let a : (ssetChains (TopCat.toSSet.obj (TopCat.of (A : Set T)))).X j := a₀
  have ha : (SSet.chainComplexMap (TopCat.toSSet.map (TopCat.ofHom (singularSubspaceInclusion A)))
      (ModuleCat.of ℝ (ULift.{0} ℝ))).f j a =
      (ssetChains (TopCat.toSSet.obj (TopCat.of T))).d (j + 1) j w := ha₀
  have hloc : ∀ i, ∃ (u : (ssetChains (TopCat.toSSet.obj (TopCat.of T))).X (j + 1 + 1))
      (e : (ssetChains (TopCat.toSSet.obj (TopCat.of (B i : Set T)))).X (j + 1)),
      w - (ssetChains (TopCat.toSSet.obj (TopCat.of T))).d (j + 1 + 1) (j + 1) u =
        (SSet.chainComplexMap (TopCat.toSSet.map (TopCat.ofHom (singularSubspaceInclusion (B i))))
          (ModuleCat.of ℝ (ULift.{0} ℝ))).f (j + 1) e := by
    intro i
    have hwB : ((pair (TopCat.of T) (B i)).chainComplexπ (ModuleCat.of ℝ (ULift.{0} ℝ))).f (j + 1)
        w ∈ complexCycles ((pair (TopCat.of T) (B i)).chainComplex
          (ModuleCat.of ℝ (ULift.{0} ℝ))) (j + 1) := by
      rw [← pairMap_id_chainComplexπ A (B i) (hAB i)]
      exact complexCycles_map _ (j + 1) hwz
    have h0 := hy i
    rw [hz, pairMap_id_homologyMap_complexCycleClass A (B i) (hAB i) j w hwz hwB] at h0
    obtain ⟨x, hx⟩ := (complexCycleClass_eq_zero_iff _ _ _).mp h0
    obtain ⟨u₀, hu₀⟩ := (ModuleCat.epi_iff_surjective
      (((pair (TopCat.of T) (B i)).chainComplexπ (ModuleCat.of ℝ (ULift.{0} ℝ))).f
        (j + 1 + 1))).mp inferInstance x
    let u : (ssetChains (TopCat.toSSet.obj (TopCat.of T))).X (j + 1 + 1) := u₀
    have hu : ((pair (TopCat.of T) (B i)).chainComplexπ (ModuleCat.of ℝ (ULift.{0} ℝ))).f
        (j + 1 + 1) u = x := hu₀
    have hc := congrArg (fun F => F u) (congrArg ModuleCat.Hom.hom
      (((pair (TopCat.of T) (B i)).chainComplexπ (ModuleCat.of ℝ (ULift.{0} ℝ))).comm
        (j + 1 + 1) (j + 1)))
    change (((pair (TopCat.of T) (B i)).chainComplex (ModuleCat.of ℝ (ULift.{0} ℝ))).d
        (j + 1 + 1) (j + 1)) (((pair (TopCat.of T) (B i)).chainComplexπ
          (ModuleCat.of ℝ (ULift.{0} ℝ))).f (j + 1 + 1) u) =
      ((pair (TopCat.of T) (B i)).chainComplexπ (ModuleCat.of ℝ (ULift.{0} ℝ))).f (j + 1)
        ((ssetChains (TopCat.toSSet.obj (TopCat.of T))).d (j + 1 + 1) (j + 1) u) at hc
    have hzero : ((pair (TopCat.of T) (B i)).chainComplexπ (ModuleCat.of ℝ (ULift.{0} ℝ))).f
        (j + 1) (w - (ssetChains (TopCat.toSSet.obj (TopCat.of T))).d (j + 1 + 1) (j + 1) u) =
        0 := by
      erw [map_sub, ← hc, hu]
      exact sub_eq_zero.mpr hx.symm
    obtain ⟨e, he⟩ := exists_chainComplexMap_of_chainComplexπ_eq_zero
      (pair (TopCat.of T) (B i)) (j + 1) _ hzero
    exact ⟨u, e, by exact he.symm⟩
  obtain ⟨S, hS⟩ := exists_hamel_decomposition w
  have hcyc : ∀ k, ((pair (TopCat.of T) A).chainComplexπ (ModuleCat.of ℝ (ULift.{0} ℝ))).f
      (j + 1) (ssetChainCoeffMap (hamelCoord k) (j + 1) w) ∈
      complexCycles ((pair (TopCat.of T) A).chainComplex (ModuleCat.of ℝ (ULift.{0} ℝ)))
        (j + 1) := by
    intro k
    rw [mem_complexCycles_succ]
    have hc := congrArg (fun F => F (ssetChainCoeffMap (hamelCoord k) (j + 1) w))
      (congrArg ModuleCat.Hom.hom
        (((pair (TopCat.of T) A).chainComplexπ (ModuleCat.of ℝ (ULift.{0} ℝ))).comm (j + 1) j))
    change (((pair (TopCat.of T) A).chainComplex (ModuleCat.of ℝ (ULift.{0} ℝ))).d (j + 1) j)
        (((pair (TopCat.of T) A).chainComplexπ (ModuleCat.of ℝ (ULift.{0} ℝ))).f (j + 1)
          (ssetChainCoeffMap (hamelCoord k) (j + 1) w)) =
      ((pair (TopCat.of T) A).chainComplexπ (ModuleCat.of ℝ (ULift.{0} ℝ))).f j
        ((ssetChains (TopCat.toSSet.obj (TopCat.of T))).d (j + 1) j
          (ssetChainCoeffMap (hamelCoord k) (j + 1) w)) at hc
    rw [hc]
    erw [ssetChains_d_ssetChainCoeffMap, ← ha, ssetChainCoeffMap_chainComplexMap]
    exact congrArg (fun F => F (ssetChainCoeffMap (hamelCoord k) j a)) (congrArg
      ModuleCat.Hom.hom ((pair (TopCat.of T) A).chainComplex_condition_f
        (ModuleCat.of ℝ (ULift.{0} ℝ)) j))
  have hsum : (⟨_, hwz⟩ : complexCycles ((pair (TopCat.of T) A).chainComplex
      (ModuleCat.of ℝ (ULift.{0} ℝ))) (j + 1)) =
      ∑ k ∈ S, hamel k • (⟨_, hcyc k⟩ : complexCycles ((pair (TopCat.of T) A).chainComplex
        (ModuleCat.of ℝ (ULift.{0} ℝ))) (j + 1)) := by
    apply Subtype.ext
    rw [Submodule.coe_sum]
    simp only [Submodule.coe_smul]
    conv_lhs => rw [hS]
    erw [map_sum]
    exact Finset.sum_congr rfl fun k _ => by erw [map_smul]; rfl
  rw [hz, hsum, map_sum]
  refine Finset.sum_eq_zero fun k _ => ?_
  rw [map_smul, coeff_realRelativeClass_eq_zero A B hAB j hint htors w a ha hloc k (hcyc k),
    smul_zero]

/-- Realification commutes with enlarging the subspace. -/
theorem realRelativeClass_map_id (A B : Set T) (hAB : A ⊆ B) (j : ℕ)
    (α : integralRelativeHomology (j + 1) A) :
    SSetPair.homologyMap (pairMap (𝟙 (TopCat.of T))
        (show Set.MapsTo (𝟙 (TopCat.of T)) A B from fun _ hx => hAB hx))
        (ModuleCat.of ℝ (ULift.{0} ℝ)) (j + 1) (realRelativeClass A j α) =
      realRelativeClass B j (integralRelativeHomologyMap (j + 1) (ContinuousMap.id T)
        (show MapsTo (ContinuousMap.id T) A B from hAB) α) := by
  obtain ⟨c, hc, hclass, hcℝ⟩ := exists_integralRelativeCycle_rep A j α
  have hcB : (integralRelativeChainSequence B).g.f (j + 1) c ∈
      LinearMap.ker ((integralRelativeChains B).sc (j + 1)).g.hom := by
    have h0 : (integralRelativeChainSequence A).g.f j ((integralSingularChains T).d (j + 1) j c) =
        0 := by
      have h : ((integralRelativeChains A).sc (j + 1)).g.hom
          ((integralRelativeChainSequence A).g.f (j + 1) c) = 0 := hc
      change ((integralRelativeChains A).d (j + 1) ((ComplexShape.down ℕ).next (j + 1))).hom
        ((integralRelativeChainSequence A).g.f (j + 1) c) = 0 at h
      rw [ChainComplex.next_nat_succ] at h
      exact (congrArg (fun F => F c) (congrArg ModuleCat.Hom.hom
        ((integralRelativeChainSequence A).g.comm (j + 1) j))).symm.trans h
    obtain ⟨a₀, ha₀⟩ := (ShortComplex.moduleCat_exact_iff _).mp
      (integralRelativeChainSequence_eval_shortExact A j).exact _ h0
    let a : (integralSingularChains (A : Set T)).X j := a₀
    have ha : (integralSingularChainMap (singularSubspaceInclusion A)).f j a =
        (integralSingularChains T).d (j + 1) j c := ha₀
    apply integralRelativeCycle_of_d_eq B j c _
    rw [← ha, integralSingularChainMap_subspaceInclusion_factor A B hAB]
  have hcℝB : ((pair (TopCat.of T) B).chainComplexπ (ModuleCat.of ℝ (ULift.{0} ℝ))).f (j + 1)
      (intChainToReal (j + 1) c) ∈
      complexCycles ((pair (TopCat.of T) B).chainComplex (ModuleCat.of ℝ (ULift.{0} ℝ)))
        (j + 1) := by
    rw [← pairMap_id_chainComplexπ A B hAB]
    exact complexCycles_map _ (j + 1) hcℝ
  rw [realRelativeClass_eq A j α c hc hcℝ hclass,
    pairMap_id_homologyMap_complexCycleClass A B hAB j _ hcℝ hcℝB]
  refine (realRelativeClass_eq B j _ c hcB hcℝB ?_).symm
  rw [← hclass]
  exact (integralRelativeHomologyMap_id_class A B hAB j c hc hcB).symm

end Lifts

end RealUniqueness

end IndexTheory.DeRham

namespace IndexTheory.Topology

open Set TopologicalSpace CategoryTheory
open DifferentialGeometry DifferentialGeometry.Topology
open scoped Manifold ContDiff

section IntegralDetection

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  [IsManifold (𝓡∂ (n + 1)) ∞ M] [T2Space M] [CompactSpace M]

omit [T2Space M] [CompactSpace M] in
private theorem eq_zero_of_local_of_unique {N₀ N : ℕ} (h : N₀ = N)
    (μ : ∀ x : interiorOpens (n := n) (M := M), integralLocalHomology N₀ x)
    (α₀ : integralRelativeHomology N₀ ((𝓡∂ (n + 1)).boundary M))
    (hα₀ : ∀ x : interiorOpens (n := n) (M := M),
      integralRelativeHomologyMap N₀ (ContinuousMap.id M)
          (show MapsTo (ContinuousMap.id M) ((𝓡∂ (n + 1)).boundary M) ({x.val}ᶜ : Set M) from
            fun _y hy hyx => x.property ((mem_singleton_iff.mp hyx) ▸ hy)) α₀ =
        integralRelativeHomologyMap N₀
          (⟨Subtype.val, continuous_subtype_val⟩ : C(interiorOpens (n := n) (M := M), M))
          (show MapsTo Subtype.val ({x}ᶜ : Set (interiorOpens (n := n) (M := M)))
            ({x.val}ᶜ : Set M) from
            fun _y hy hyx => hy (Subtype.ext (mem_singleton_iff.mp hyx))) (μ x))
    (hu : ∀ γ : integralRelativeHomology N₀ ((𝓡∂ (n + 1)).boundary M),
      (∀ x : interiorOpens (n := n) (M := M),
        integralRelativeHomologyMap N₀ (ContinuousMap.id M)
            (show MapsTo (ContinuousMap.id M) ((𝓡∂ (n + 1)).boundary M) ({x.val}ᶜ : Set M) from
              fun _y hy hyx => x.property ((mem_singleton_iff.mp hyx) ▸ hy)) γ =
          integralRelativeHomologyMap N₀
            (⟨Subtype.val, continuous_subtype_val⟩ : C(interiorOpens (n := n) (M := M), M))
            (show MapsTo Subtype.val ({x}ᶜ : Set (interiorOpens (n := n) (M := M)))
              ({x.val}ᶜ : Set M) from
              fun _y hy hyx => hy (Subtype.ext (mem_singleton_iff.mp hyx))) (μ x)) → γ = α₀)
    (β : integralRelativeHomology N ((𝓡∂ (n + 1)).boundary M))
    (hβ : ∀ (p : M) (hp : p ∉ (𝓡∂ (n + 1)).boundary M),
      integralRelativeHomologyMap N (ContinuousMap.id M)
        (show MapsTo (ContinuousMap.id M) ((𝓡∂ (n + 1)).boundary M) ({p}ᶜ : Set M) from
          fun _y hy hyp => hp ((mem_singleton_iff.mp hyp) ▸ hy)) β = 0) :
    β = 0 := by
  subst h
  have h1 := hu (α₀ + β) (fun x => by rw [map_add, hβ x.val x.property, add_zero, hα₀ x])
  exact add_eq_left.mp h1

/-- **Integral relative classes of an orientable `(M, ∂M)` are detected by their local images**
at interior points. -/
theorem integralRelativeHomology_eq_zero_of_local
    (o : ManifoldOrientation (𝓡∂ (n + 1)) M (n + 1))
    (β : integralRelativeHomology (n + 1) ((𝓡∂ (n + 1)).boundary M))
    (hβ : ∀ (p : M) (hp : p ∉ (𝓡∂ (n + 1)).boundary M),
      integralRelativeHomologyMap (n + 1) (ContinuousMap.id M)
        (show MapsTo (ContinuousMap.id M) ((𝓡∂ (n + 1)).boundary M) ({p}ᶜ : Set M) from
          fun _y hy hyp => hp ((mem_singleton_iff.mp hyp) ▸ hy)) β = 0) :
    β = 0 := by
  have hU := (existsUnique_integralRelativeFundamentalClassOf o (standardOrientation n)
    (canonicalLocalGenerator n) (canonicalLocalGenerator_bijective n)).choose_spec.2.2
  exact eq_zero_of_local_of_unique finrank_euclideanSpace_fin (orientationLocalClass o)
    (integralRelativeFundamentalClassAux o) (integralRelativeFundamentalClassAux_local o)
    (fun γ hγ => hU.unique hγ (integralRelativeFundamentalClassAux_local o)) β hβ

/-- The local integral homology at an interior point is torsion free. -/
theorem integralLocalHomology_boundary_torsionFree
    (o : ManifoldOrientation (𝓡∂ (n + 1)) M (n + 1)) (p : M)
    (hp : p ∉ (𝓡∂ (n + 1)).boundary M) (β : integralRelativeHomology (n + 1) ({p}ᶜ : Set M))
    (N : ℕ) (hN : N ≠ 0) (h : ((N : ℤ)) • β = 0) : β = 0 := by
  have hg := integralRelativeFundamentalClass_localGenerator o p hp
  obtain ⟨z, rfl⟩ := hg.2 β
  have hz : ((N : ℤ) * z) = 0 := by
    apply hg.1
    change ((N : ℤ) * z) • _ = (0 : ℤ) • _
    rw [mul_smul, h, zero_smul]
  rcases mul_eq_zero.mp hz with h' | h'
  · exact absurd (Int.natCast_eq_zero.mp h') hN
  · change z • _ = 0
    rw [h', zero_smul]

end IntegralDetection

end IndexTheory.Topology

namespace IndexTheory.DeRham

open Set TopologicalSpace CategoryTheory
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.SingularPair
open scoped Manifold ContDiff

section RealCharacterization

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  [IsManifold (𝓡∂ (n + 1)) ∞ M] [T2Space M] [CompactSpace M]

/-- The real local orientation class at an interior point: the real image of the local image of
the integral relative fundamental class (a generator of `H_{n+1}(M, M ∖ p; ℤ)`). -/
noncomputable def realLocalOrientationClass (o : ManifoldOrientation (𝓡∂ (n + 1)) M (n + 1))
    (p : M) (hp : p ∉ (𝓡∂ (n + 1)).boundary M) :
    (pair (TopCat.of M) ({p}ᶜ : Set M)).homology (C := ModuleCat.{0} ℝ)
      (ModuleCat.of ℝ (ULift.{0} ℝ)) (n + 1) :=
  realRelativeClass ({p}ᶜ : Set M) n (integralRelativeHomologyMap (n + 1) (ContinuousMap.id M)
    (show MapsTo (ContinuousMap.id M) ((𝓡∂ (n + 1)).boundary M) ({p}ᶜ : Set M) from
      fun _y hy hyp => hp ((mem_singleton_iff.mp hyp) ▸ hy))
    (IndexTheory.Topology.integralRelativeFundamentalClass o))

/-- **Local characterization:** the image of `[M, ∂M]_ℝ` at every interior point is the real
local orientation class. -/
theorem realRelativeFundamentalClass_local (o : ManifoldOrientation (𝓡∂ (n + 1)) M (n + 1))
    (p : M) (hp : p ∉ (𝓡∂ (n + 1)).boundary M) :
    SSetPair.homologyMap (pairMap (𝟙 (TopCat.of M))
        (show Set.MapsTo (𝟙 (TopCat.of M)) ((𝓡∂ (n + 1)).boundary M) ({p}ᶜ : Set M) from
          fun _y hy hyp => hp ((mem_singleton_iff.mp hyp) ▸ hy)))
        (ModuleCat.of ℝ (ULift.{0} ℝ)) (n + 1) (realRelativeFundamentalClass o) =
      realLocalOrientationClass o p hp :=
  realRelativeClass_map_id ((𝓡∂ (n + 1)).boundary M) ({p}ᶜ : Set M)
    (fun _y hy hyp => hp ((mem_singleton_iff.mp hyp) ▸ hy)) n _

/-- **Uniqueness over `ℝ`:** a real relative class whose image at every interior point is the
real local orientation class is the real relative fundamental class. -/
theorem eq_realRelativeFundamentalClass_of_local
    (o : ManifoldOrientation (𝓡∂ (n + 1)) M (n + 1))
    (y : (pair (TopCat.of M) ((𝓡∂ (n + 1)).boundary M)).homology (C := ModuleCat.{0} ℝ)
      (ModuleCat.of ℝ (ULift.{0} ℝ)) (n + 1))
    (hy : ∀ (p : M) (hp : p ∉ (𝓡∂ (n + 1)).boundary M),
      SSetPair.homologyMap (pairMap (𝟙 (TopCat.of M))
          (show Set.MapsTo (𝟙 (TopCat.of M)) ((𝓡∂ (n + 1)).boundary M) ({p}ᶜ : Set M) from
            fun _y hy hyp => hp ((mem_singleton_iff.mp hyp) ▸ hy)))
          (ModuleCat.of ℝ (ULift.{0} ℝ)) (n + 1) y = realLocalOrientationClass o p hp) :
    y = realRelativeFundamentalClass o := by
  have h := realRelativeHomology_eq_zero_of_local (T := M)
    (ι := {p : M // p ∉ (𝓡∂ (n + 1)).boundary M}) ((𝓡∂ (n + 1)).boundary M)
    (fun i => ({i.val}ᶜ : Set M))
    (fun i _y hy hyp => i.property ((mem_singleton_iff.mp hyp) ▸ hy)) n
    (fun α hα => IndexTheory.Topology.integralRelativeHomology_eq_zero_of_local o α
      (fun p hp => hα ⟨p, hp⟩))
    (fun i β N hN hβ =>
      IndexTheory.Topology.integralLocalHomology_boundary_torsionFree o i.val i.property β N hN hβ)
    (y - realRelativeFundamentalClass o)
    (fun i => by
      rw [map_sub, hy i.val i.property, realRelativeFundamentalClass_local o i.val i.property,
        sub_self])
  exact sub_eq_zero.mp h

end RealCharacterization

end IndexTheory.DeRham

namespace IndexTheory.Topology

open Set TopologicalSpace CategoryTheory
open DifferentialGeometry DifferentialGeometry.Topology
open scoped Manifold ContDiff

section Normalization

variable (n) in
/-- The positive integer `k` with `[τ] = k • positiveLocalGenerator n`: the local degree of the
standard positively oriented simplex.  (Classically `k = 1`; this is not proved here.) -/
noncomputable def tauLocalDegree (n : ℕ) : ℤ :=
  (positiveLocalGenerator_spec n).2.choose

theorem tauLocalDegree_pos (n : ℕ) : 0 < tauLocalDegree n :=
  (positiveLocalGenerator_spec n).2.choose_spec.1

theorem euclideanTauClass_eq_tauLocalDegree_smul (n : ℕ) :
    euclideanTauClass n = tauLocalDegree n • positiveLocalGenerator n :=
  (positiveLocalGenerator_spec n).2.choose_spec.2

theorem degreeTransport_euclideanTauClass (n : ℕ) :
    localHomologyDegreeTransport _ finrank_euclideanSpace_fin.symm (euclideanTauClass n) =
      tauLocalDegree n • canonicalLocalGenerator n := by
  rw [euclideanTauClass_eq_tauLocalDegree_smul, map_zsmul]
  rfl

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  [IsManifold (𝓡∂ (n + 1)) ∞ M] [T2Space M] [CompactSpace M]

open Classical in
/-- **Chart normalization of the local orientation classes.** In the normalized coordinates of
any interior chart, the local orientation class at `x` is the canonical (positive) local generator
if the chart carries the orientation `o` at `x` to the standard orientation, and its negative
otherwise. -/
theorem orientationLocalClass_chart (o : ManifoldOrientation (𝓡∂ (n + 1)) M (n + 1)) :
    let _ := interiorOpensChartedSpace (n := n) (M := M)
    let _ : IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) 1
        (interiorOpens (n := n) (M := M)) :=
      (DifferentialGeometry.Manifold.interiorIsManifold (𝓡∂ (n + 1)) ∞
        (M := interiorOpens (n := n) (M := M))).of_le (by simp)
    ∀ (p x : interiorOpens (n := n) (M := M))
      (hx : x ∈ (chartAt (EuclideanSpace ℝ (Fin (n + 1))) p).source),
      ((integralRelativeHomologyMap (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))))
        (toContinuousMap (Homeomorph.subRight (chartAt (EuclideanSpace ℝ (Fin (n + 1))) p x)))
        (show MapsTo (Homeomorph.subRight (chartAt (EuclideanSpace ℝ (Fin (n + 1))) p x))
          ({chartAt (EuclideanSpace ℝ (Fin (n + 1))) p x}ᶜ :
            Set (EuclideanSpace ℝ (Fin (n + 1))))
          ({0}ᶜ : Set (EuclideanSpace ℝ (Fin (n + 1)))) from
            fun _ hz => sub_ne_zero.mpr hz)).comp
        (integralLocalHomologyOpenPartialHomeomorphIso
          (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))))
          (chartAt (EuclideanSpace ℝ (Fin (n + 1))) p) x hx).hom.hom) (orientationLocalClass o x) =
        if (Orientation.map _
          ((trivializationAt (EuclideanSpace ℝ (Fin (n + 1)))
            (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1)))) p).continuousLinearEquivAt ℝ x
            (by simpa only [TangentBundle.trivializationAt_baseSet] using hx)).toLinearEquiv
          (interiorTangentOrientation o x)) =
            standardOrientation n then canonicalLocalGenerator n
        else -canonicalLocalGenerator n :=
  (existsUnique_integralRelativeFundamentalClassOf o (standardOrientation n)
    (canonicalLocalGenerator n) (canonicalLocalGenerator_bijective n)).choose_spec.1

open Classical in
/-- **Normalization by the positively oriented simplex.** In the normalized coordinates of an
interior chart that carries `o` at `x` to the standard orientation, `k` times the local
orientation class at `x` is the class of the standard positively oriented simplex, where
`k = tauLocalDegree n > 0` does not depend on `M`, `o`, `x` or the chart. -/
theorem tauLocalDegree_smul_orientationLocalClass_chart
    (o : ManifoldOrientation (𝓡∂ (n + 1)) M (n + 1)) :
    let _ := interiorOpensChartedSpace (n := n) (M := M)
    let _ : IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) 1
        (interiorOpens (n := n) (M := M)) :=
      (DifferentialGeometry.Manifold.interiorIsManifold (𝓡∂ (n + 1)) ∞
        (M := interiorOpens (n := n) (M := M))).of_le (by simp)
    ∀ (p x : interiorOpens (n := n) (M := M))
      (hx : x ∈ (chartAt (EuclideanSpace ℝ (Fin (n + 1))) p).source),
      Orientation.map _
          ((trivializationAt (EuclideanSpace ℝ (Fin (n + 1)))
            (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1)))) p).continuousLinearEquivAt ℝ x
            (by simpa only [TangentBundle.trivializationAt_baseSet] using hx)).toLinearEquiv
          (interiorTangentOrientation o x) = standardOrientation n →
      ((integralRelativeHomologyMap (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))))
        (toContinuousMap (Homeomorph.subRight (chartAt (EuclideanSpace ℝ (Fin (n + 1))) p x)))
        (show MapsTo (Homeomorph.subRight (chartAt (EuclideanSpace ℝ (Fin (n + 1))) p x))
          ({chartAt (EuclideanSpace ℝ (Fin (n + 1))) p x}ᶜ :
            Set (EuclideanSpace ℝ (Fin (n + 1))))
          ({0}ᶜ : Set (EuclideanSpace ℝ (Fin (n + 1)))) from
            fun _ hz => sub_ne_zero.mpr hz)).comp
        (integralLocalHomologyOpenPartialHomeomorphIso
          (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))))
          (chartAt (EuclideanSpace ℝ (Fin (n + 1))) p) x hx).hom.hom)
        (tauLocalDegree n • orientationLocalClass o x) =
        localHomologyDegreeTransport _ finrank_euclideanSpace_fin.symm (euclideanTauClass n) := by
  intro _ _ p x hx hpos
  rw [map_zsmul, orientationLocalClass_chart o p x hx, ite_eq_left hpos,
    degreeTransport_euclideanTauClass]

end Normalization

end IndexTheory.Topology

namespace IndexTheory.Topology

open Set TopologicalSpace CategoryTheory
open DifferentialGeometry DifferentialGeometry.Topology

section SimplexClass

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

/-- All codimension-one faces of the singular simplex `σ` lie in `A`. -/
def FacesIn (k : ℕ) (σ : C(Convexity.StdSimplex ℝ (Fin (k + 2)), X)) (A : Set X) : Prop :=
  ∀ (i : Fin (k + 2)) (t : Convexity.StdSimplex ℝ (Fin (k + 1))),
    σ (Convexity.StdSimplex.map i.succAbove t) ∈ A

/-- The coefficient-one chain of a singular simplex given as a continuous map. -/
noncomputable def simplexChainOf (k : ℕ) (σ : C(Convexity.StdSimplex ℝ (Fin (k + 2)), X)) :
    (integralSingularChains X).X (k + 1) :=
  integralSimplexChain (k + 1) ((integralSingularSimplexEquiv (k + 1) X).symm σ)

theorem simplexChainOf_boundary_mem (k : ℕ) (σ : C(Convexity.StdSimplex ℝ (Fin (k + 2)), X))
    (A : Set X) (hσ : FacesIn k σ A) :
    (integralSingularChains X).d (k + 1) k (simplexChainOf k σ) ∈
      integralSingularChainsIn k A := by
  rw [simplexChainOf, integralSimplexChain_boundary]
  refine Submodule.sum_mem _ fun i _ => zsmul_mem ?_ _
  refine Submodule.subset_span ⟨_, ?_, rfl⟩
  rintro _ ⟨t, rfl⟩
  show (integralSingularSimplexEquiv (k + 1) X ((integralSingularSimplexEquiv (k + 1) X).symm σ))
    (Convexity.StdSimplex.map i.succAbove t) ∈ A
  rw [Equiv.apply_symm_apply]
  exact hσ i t

theorem simplexChainOf_mem_cycles (k : ℕ) (σ : C(Convexity.StdSimplex ℝ (Fin (k + 2)), X))
    (A : Set X) (hσ : FacesIn k σ A) :
    (integralRelativeChainSequence A).g.f (k + 1) (simplexChainOf k σ) ∈
      LinearMap.ker ((integralRelativeChains A).sc (k + 1)).g.hom := by
  have hmem := simplexChainOf_boundary_mem k σ A hσ
  rw [integralSingularChainsIn_eq_range] at hmem
  obtain ⟨a, ha⟩ := hmem
  change ((integralRelativeChains A).d (k + 1) ((ComplexShape.down ℕ).next (k + 1))).hom
    ((integralRelativeChainSequence A).g.f (k + 1) (simplexChainOf k σ)) = 0
  rw [ChainComplex.next_nat_succ]
  have hcomm := congrArg (fun F => F (simplexChainOf k σ))
    (congrArg ModuleCat.Hom.hom ((integralRelativeChainSequence A).g.comm (k + 1) k))
  change (integralRelativeChains A).d (k + 1) k
      ((integralRelativeChainSequence A).g.f (k + 1) (simplexChainOf k σ)) =
    (integralRelativeChainSequence A).g.f k
      ((integralSingularChains X).d (k + 1) k (simplexChainOf k σ)) at hcomm
  erw [hcomm, ← ha]
  exact congrArg (fun F => F a) (congrArg ModuleCat.Hom.hom
    (congrArg (fun φ => HomologicalComplex.Hom.f φ k) (integralRelativeChainSequence A).zero))

/-- The relative class `[σ] ∈ H_{k+1}(X, A; ℤ)` of a singular simplex with faces in `A`. -/
noncomputable def simplexRelClass (k : ℕ) (σ : C(Convexity.StdSimplex ℝ (Fin (k + 2)), X))
    (A : Set X) (hσ : FacesIn k σ A) : integralRelativeHomology (k + 1) A :=
  moduleHomologyClass ((integralRelativeChains A).sc (k + 1))
    ⟨_, simplexChainOf_mem_cycles k σ A hσ⟩

/-- Naturality: a map of pairs sends the class of `σ` to the class of `f ∘ σ`. -/
theorem simplexRelClass_map (k : ℕ) (σ : C(Convexity.StdSimplex ℝ (Fin (k + 2)), X))
    (A : Set X) (hσ : FacesIn k σ A) (f : C(X, Y)) (B : Set Y) (hf : MapsTo f A B) :
    integralRelativeHomologyMap (k + 1) f hf (simplexRelClass k σ A hσ) =
      simplexRelClass k (f.comp σ) B (fun i t => hf (hσ i t)) := by
  have hm := moduleHomologyClass_map ((HomologicalComplex.shortComplexFunctor _ _ (k + 1)).map
    (integralRelativeChainMap f hf)) ⟨_, simplexChainOf_mem_cycles k σ A hσ⟩
  refine hm.trans (congrArg _ (Subtype.ext ?_))
  have hcomm := congrArg (fun F => F (simplexChainOf k σ)) (congrArg ModuleCat.Hom.hom
    (congrArg (fun φ => HomologicalComplex.Hom.f φ (k + 1))
      (integralRelativeSequenceMap f hf).comm₂₃))
  change (integralRelativeChainSequence B).g.f (k + 1)
      ((integralSingularChainMap f).f (k + 1) (simplexChainOf k σ)) =
    (integralRelativeChainMap f hf).f (k + 1)
      ((integralRelativeChainSequence A).g.f (k + 1) (simplexChainOf k σ)) at hcomm
  have hchain : (integralSingularChainMap f).f (k + 1) (simplexChainOf k σ) =
      simplexChainOf k (f.comp σ) := by
    rw [simplexChainOf, integralSimplexChain_map]
    rfl
  rw [hchain] at hcomm
  exact hcomm.symm

/-- The boundary of the standard simplex. -/
def stdSimplexBoundary (k : ℕ) : Set (Convexity.StdSimplex ℝ (Fin (k + 2))) :=
  {t | ∃ i, t.weights i = 0}

theorem facesIn_id (k : ℕ) :
    FacesIn k (ContinuousMap.id (Convexity.StdSimplex ℝ (Fin (k + 2)))) (stdSimplexBoundary k) :=
  fun i t => ⟨i, by
    change (t.weights.mapDomain i.succAbove) i = 0
    exact Finsupp.mapDomain_of_notMem_range _ _ (fun ⟨j, hj⟩ => Fin.succAbove_ne i j hj)⟩

theorem simplexRelClass_eq_map_id (k : ℕ) (σ : C(Convexity.StdSimplex ℝ (Fin (k + 2)), X))
    (A : Set X) (hσ' : MapsTo σ (stdSimplexBoundary k) A) :
    simplexRelClass k σ A (fun i t => hσ' (facesIn_id k i t)) =
      integralRelativeHomologyMap (k + 1) σ hσ'
        (simplexRelClass k (ContinuousMap.id _) (stdSimplexBoundary k) (facesIn_id k)) := by
  rw [simplexRelClass_map]
  rfl

/-- **Homotopy invariance of simplex classes in a target with vanishing homology.** -/
theorem simplexRelClass_eq_of_homotopic (k : ℕ)
    [Subsingleton (integralSingularHomology (k + 1) Y)]
    (σ₀ σ₁ : C(Convexity.StdSimplex ℝ (Fin (k + 2)), Y)) (A : Set Y)
    (h₀ : MapsTo σ₀ (stdSimplexBoundary k) A) (h₁ : MapsTo σ₁ (stdSimplexBoundary k) A)
    (H : (singularPairRestriction σ₀ h₀).Homotopic (singularPairRestriction σ₁ h₁)) :
    simplexRelClass k σ₀ A (fun i t => h₀ (facesIn_id k i t)) =
      simplexRelClass k σ₁ A (fun i t => h₁ (facesIn_id k i t)) := by
  rw [simplexRelClass_eq_map_id k σ₀ A h₀, simplexRelClass_eq_map_id k σ₁ A h₁,
    integralRelativeHomologyMap_eq_of_restriction_homotopic k σ₀ σ₁ _ A h₀ h₁ H]

/-- **Local homeomorphism isomorphisms on simplex classes.** -/
theorem openPartialHomeomorphIso_simplexRelClass [T1Space X] [T1Space Y] (k : ℕ)
    (e : OpenPartialHomeomorph X Y) (a : X) (ha : a ∈ e.source)
    (σ : C(Convexity.StdSimplex ℝ (Fin (k + 2)), X)) (hσs : ∀ t, σ t ∈ e.source)
    (hσ : FacesIn k σ ({a}ᶜ : Set X)) :
    (integralLocalHomologyOpenPartialHomeomorphIso (k + 1) e a ha).hom.hom
        (simplexRelClass k σ ({a}ᶜ : Set X) hσ) =
      simplexRelClass k ⟨fun t => e (σ t), e.continuousOn.comp_continuous σ.continuous hσs⟩
        ({e a}ᶜ : Set Y) (fun i t h => hσ i t (e.injOn (hσs _) ha h)) := by
  let σ' : C(Convexity.StdSimplex ℝ (Fin (k + 2)), e.source) :=
    ⟨fun t => ⟨σ t, hσs t⟩, σ.continuous.subtype_mk _⟩
  have hσ' : FacesIn k σ' ({(⟨a, ha⟩ : e.source)}ᶜ : Set e.source) :=
    fun i t h => hσ i t (congrArg Subtype.val h)
  have h1 : simplexRelClass k σ ({a}ᶜ : Set X) hσ =
      (integralLocalHomologyNeighborhoodIso (k + 1) a e.source e.open_source ha).hom.hom
        (simplexRelClass k σ' _ hσ') := by
    rw [integralLocalHomologyNeighborhoodIso_hom, simplexRelClass_map]
    rfl
  rw [h1, ← LinearMap.comp_apply,
    integralLocalHomologyOpenPartialHomeomorphIso_comp_neighborhood (k + 1) e a e.source
      e.open_source ha subset_rfl, simplexRelClass_map]
  rfl

end SimplexClass

end IndexTheory.Topology

namespace IndexTheory.Topology

open Set TopologicalSpace CategoryTheory Filter
open DifferentialGeometry DifferentialGeometry.Topology IndexTheory.DeRham

section BallChart

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  [IsManifold (𝓡∂ (n + 1)) ∞ M] {o : ManifoldOrientation (𝓡∂ (n + 1)) M (n + 1)}

open Classical in
/-- The map of an oriented ball parametrization with values in the interior, into the interior
(extended by a constant off the domain). -/
noncomputable def ballInteriorMap (ψ : OrientedBallParam n o)
    (hψ : ∀ z ∈ ψ.domain, ψ.toFun z ∉ (𝓡∂ (n + 1)).boundary M) :
    (Fin (n + 1) → ℝ) → interiorOpens (n := n) (M := M) := fun z =>
  if h : ψ.toFun z ∉ (𝓡∂ (n + 1)).boundary M then ⟨ψ.toFun z, h⟩
  else ⟨ψ.toFun 0, hψ 0 (ψ.closedBall_subset (Metric.mem_closedBall_self zero_le_one))⟩

theorem ballInteriorMap_val (ψ : OrientedBallParam n o)
    (hψ : ∀ z ∈ ψ.domain, ψ.toFun z ∉ (𝓡∂ (n + 1)).boundary M) {z : Fin (n + 1) → ℝ}
    (hz : z ∈ ψ.domain) : (ballInteriorMap ψ hψ z : M) = ψ.toFun z := by
  simp only [ballInteriorMap, hψ z hz, not_false_eq_true, ↓reduceDIte]

theorem ballInteriorMap_injOn (ψ : OrientedBallParam n o)
    (hψ : ∀ z ∈ ψ.domain, ψ.toFun z ∉ (𝓡∂ (n + 1)).boundary M) :
    InjOn (ballInteriorMap ψ hψ) ψ.domain := fun z hz w hw h =>
  ψ.injOn hz hw (by
    rw [← ballInteriorMap_val ψ hψ hz, ← ballInteriorMap_val ψ hψ hw, h])

theorem ballInteriorMap_continuousOn (ψ : OrientedBallParam n o)
    (hψ : ∀ z ∈ ψ.domain, ψ.toFun z ∉ (𝓡∂ (n + 1)).boundary M) :
    ContinuousOn (ballInteriorMap ψ hψ) ψ.domain := by
  rw [continuousOn_iff_continuous_domRestrict]
  have he : ψ.domain.domRestrict (ballInteriorMap ψ hψ) =
      fun z : ψ.domain => (⟨ψ.toFun z, hψ z z.property⟩ : interiorOpens (n := n) (M := M)) := by
    funext z
    exact Subtype.ext (ballInteriorMap_val ψ hψ z.property)
  rw [he]
  exact (continuousOn_iff_continuous_domRestrict.mp ψ.contMDiffOn.continuousOn).subtype_mk _

theorem ballInteriorMap_isOpenMap (ψ : OrientedBallParam n o)
    (hψ : ∀ z ∈ ψ.domain, ψ.toFun z ∉ (𝓡∂ (n + 1)).boundary M) :
    IsOpenMap (ψ.domain.domRestrict (ballInteriorMap ψ hψ)) := by
  intro W hW
  have hU := (interiorOpens (n := n) (M := M)).isOpen.isOpenEmbedding_subtypeVal
  rw [hU.isOpen_iff_image_isOpen]
  have hWo : IsOpen ((Subtype.val : ψ.domain → _) '' W) :=
    ψ.isOpen_domain.isOpenEmbedding_subtypeVal.isOpenMap W hW
  have himg : (Subtype.val : interiorOpens (n := n) (M := M) → M) ''
      (ψ.domain.domRestrict (ballInteriorMap ψ hψ) '' W) =
      ψ.toFun '' ((Subtype.val : ψ.domain → _) '' W) := by
    ext p
    constructor
    · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
      exact ⟨z, ⟨z, hz, rfl⟩, (ballInteriorMap_val ψ hψ z.property).symm⟩
    · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
      exact ⟨_, ⟨z, hz, rfl⟩, ballInteriorMap_val ψ hψ z.property⟩
  convert ψ.isOpen_image _ (by rintro _ ⟨z, -, rfl⟩; exact z.property) hWo using 1

/-- The oriented ball parametrization as an open partial homeomorphism into the interior. -/
noncomputable def ballInteriorChart (ψ : OrientedBallParam n o)
    (hψ : ∀ z ∈ ψ.domain, ψ.toFun z ∉ (𝓡∂ (n + 1)).boundary M) :
    OpenPartialHomeomorph (Fin (n + 1) → ℝ) (interiorOpens (n := n) (M := M)) :=
  OpenPartialHomeomorph.ofContinuousOpenRestrict
    ((ballInteriorMap_injOn ψ hψ).toPartialEquiv _ _)
    (ballInteriorMap_continuousOn ψ hψ) (ballInteriorMap_isOpenMap ψ hψ) ψ.isOpen_domain

theorem ballInteriorChart_source (ψ : OrientedBallParam n o)
    (hψ : ∀ z ∈ ψ.domain, ψ.toFun z ∉ (𝓡∂ (n + 1)).boundary M) :
    (ballInteriorChart ψ hψ).source = ψ.domain := rfl

theorem ballInteriorChart_apply (ψ : OrientedBallParam n o)
    (hψ : ∀ z ∈ ψ.domain, ψ.toFun z ∉ (𝓡∂ (n + 1)).boundary M) (z : Fin (n + 1) → ℝ) :
    ballInteriorChart ψ hψ z = ballInteriorMap ψ hψ z := rfl

theorem hasFDerivAt_extChart_comp (ψ : OrientedBallParam n o) {y : Fin (n + 1) → ℝ}
    (hy : y ∈ ψ.domain) :
    HasFDerivAt (extChartAt (𝓡∂ (n + 1)) (ψ.toFun y) ∘ ψ.toFun)
      (mfderiv 𝓘(ℝ, Fin (n + 1) → ℝ) (𝓡∂ (n + 1)) ψ.toFun y) y := by
  have hmd : MDifferentiableAt 𝓘(ℝ, Fin (n + 1) → ℝ) (𝓡∂ (n + 1)) ψ.toFun y :=
    (ψ.contMDiffOn.contMDiffAt (ψ.isOpen_domain.mem_nhds hy)).mdifferentiableAt (by simp)
  have h := hmd.hasMFDerivAt.2
  simp only [writtenInExtChartAt, extChartAt_model_space_eq_id, PartialEquiv.refl_symm,
    PartialEquiv.refl_coe, Function.comp_id, modelWithCornersSelf_coe, range_id,
    hasFDerivWithinAt_univ, id_eq] at h
  exact h

theorem chartAt_interiorOpens_apply (x w : interiorOpens (n := n) (M := M)) :
    let _ := interiorOpensChartedSpace (n := n) (M := M)
    (chartAt (EuclideanSpace ℝ (Fin (n + 1))) x) w = extChartAt (𝓡∂ (n + 1)) x.val w.val := by
  intro _
  rfl

/-- The coordinate expression `φ ∘ ψ ∘ L` (with `L = EuclideanSpace.equiv`) of an oriented ball
parametrization near `ψ (L a)`, as an open partial homeomorphism of
`E = EuclideanSpace ℝ (Fin (n+1))`. -/
noncomputable def ballEuclideanChart (ψ : OrientedBallParam n o)
    (hψ : ∀ z ∈ ψ.domain, ψ.toFun z ∉ (𝓡∂ (n + 1)).boundary M)
    (a : EuclideanSpace ℝ (Fin (n + 1))) :
    OpenPartialHomeomorph (EuclideanSpace ℝ (Fin (n + 1))) (EuclideanSpace ℝ (Fin (n + 1))) :=
  let _ := interiorOpensChartedSpace (n := n) (M := M)
  (EuclideanSpace.equiv (Fin (n + 1)) ℝ).toHomeomorph.toOpenPartialHomeomorph.trans
    ((ballInteriorChart ψ hψ).trans
      (chartAt (EuclideanSpace ℝ (Fin (n + 1)))
        (ballInteriorMap ψ hψ (EuclideanSpace.equiv (Fin (n + 1)) ℝ a))))

theorem mem_ballEuclideanChart_source (ψ : OrientedBallParam n o)
    (hψ : ∀ z ∈ ψ.domain, ψ.toFun z ∉ (𝓡∂ (n + 1)).boundary M)
    {a : EuclideanSpace ℝ (Fin (n + 1))} (ha : EuclideanSpace.equiv (Fin (n + 1)) ℝ a ∈ ψ.domain) :
    a ∈ (ballEuclideanChart ψ hψ a).source := by
  let _ := interiorOpensChartedSpace (n := n) (M := M)
  refine ⟨mem_univ _, ha, ?_⟩
  change ballInteriorMap ψ hψ ((EuclideanSpace.equiv (Fin (n + 1)) ℝ) a) ∈
    (chartAt (EuclideanSpace ℝ (Fin (n + 1)))
      (ballInteriorMap ψ hψ ((EuclideanSpace.equiv (Fin (n + 1)) ℝ) a))).source
  exact mem_chart_source _ _

theorem ballEuclideanChart_eventuallyEq (ψ : OrientedBallParam n o)
    (hψ : ∀ z ∈ ψ.domain, ψ.toFun z ∉ (𝓡∂ (n + 1)).boundary M)
    {a : EuclideanSpace ℝ (Fin (n + 1))} (ha : EuclideanSpace.equiv (Fin (n + 1)) ℝ a ∈ ψ.domain) :
    (ballEuclideanChart ψ hψ a) =ᶠ[𝓝 a]
      ((extChartAt (𝓡∂ (n + 1)) (ψ.toFun (EuclideanSpace.equiv (Fin (n + 1)) ℝ a)) ∘ ψ.toFun) ∘
        (EuclideanSpace.equiv (Fin (n + 1)) ℝ)) := by
  have hopen : IsOpen ((EuclideanSpace.equiv (Fin (n + 1)) ℝ) ⁻¹' ψ.domain) :=
    ψ.isOpen_domain.preimage (EuclideanSpace.equiv (Fin (n + 1)) ℝ).continuous
  filter_upwards [hopen.mem_nhds ha] with z hz
  let _ := interiorOpensChartedSpace (n := n) (M := M)
  change (chartAt (EuclideanSpace ℝ (Fin (n + 1)))
      (ballInteriorMap ψ hψ (EuclideanSpace.equiv (Fin (n + 1)) ℝ a)))
      (ballInteriorMap ψ hψ ((EuclideanSpace.equiv (Fin (n + 1)) ℝ) z)) = _
  rw [chartAt_interiorOpens_apply, ballInteriorMap_val ψ hψ ha, ballInteriorMap_val ψ hψ hz]
  rfl

theorem hasFDerivAt_ballEuclideanChart (ψ : OrientedBallParam n o)
    (hψ : ∀ z ∈ ψ.domain, ψ.toFun z ∉ (𝓡∂ (n + 1)).boundary M)
    {a : EuclideanSpace ℝ (Fin (n + 1))} (ha : EuclideanSpace.equiv (Fin (n + 1)) ℝ a ∈ ψ.domain) :
    HasFDerivAt (ballEuclideanChart ψ hψ a)
      ((mfderiv 𝓘(ℝ, Fin (n + 1) → ℝ) (𝓡∂ (n + 1)) ψ.toFun
          (EuclideanSpace.equiv (Fin (n + 1)) ℝ a)).comp
        (EuclideanSpace.equiv (Fin (n + 1)) ℝ).toContinuousLinearMap) a := by
  have h1 := hasFDerivAt_extChart_comp ψ ha
  have h2 := h1.comp a (EuclideanSpace.equiv (Fin (n + 1)) ℝ).hasFDerivAt
  exact h2.congr_of_eventuallyEq (ballEuclideanChart_eventuallyEq ψ hψ ha)

theorem orientation_map_euclideanEquiv_basisFun (n : ℕ) :
    Orientation.map (Fin (n + 1)) (EuclideanSpace.equiv (Fin (n + 1)) ℝ).toLinearEquiv
        (EuclideanSpace.basisFun (Fin (n + 1)) ℝ).toBasis.orientation =
      (Pi.basisFun ℝ (Fin (n + 1))).orientation := by
  rw [← Module.Basis.orientation_map]
  rfl

/-- The derivative of the coordinate expression of an oriented ball parametrization is a linear
isomorphism carrying the standard orientation of `E` to the orientation `o`. -/
theorem exists_hasFDerivAt_ballEuclideanChart (ψ : OrientedBallParam n o)
    (hψ : ∀ z ∈ ψ.domain, ψ.toFun z ∉ (𝓡∂ (n + 1)).boundary M)
    {a : EuclideanSpace ℝ (Fin (n + 1))} (ha : EuclideanSpace.equiv (Fin (n + 1)) ℝ a ∈ ψ.domain) :
    ∃ A : EuclideanSpace ℝ (Fin (n + 1)) ≃L[ℝ] EuclideanSpace ℝ (Fin (n + 1)),
      HasFDerivAt (ballEuclideanChart ψ hψ a) (A : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] _) a ∧
      Orientation.map (Fin (n + 1)) A.toLinearEquiv
          (EuclideanSpace.basisFun (Fin (n + 1)) ℝ).toBasis.orientation =
        o.orientation (ψ.toFun (EuclideanSpace.equiv (Fin (n + 1)) ℝ a)) := by
  obtain ⟨e', he', hor⟩ := ψ.orientation_eq _ ha
  refine ⟨(EuclideanSpace.equiv (Fin (n + 1)) ℝ).trans e', ?_, ?_⟩
  · have h := hasFDerivAt_ballEuclideanChart ψ hψ ha
    have hA : (((EuclideanSpace.equiv (Fin (n + 1)) ℝ).trans e' :
          EuclideanSpace ℝ (Fin (n + 1)) ≃L[ℝ] EuclideanSpace ℝ (Fin (n + 1))) :
          EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1))) =
        (mfderiv 𝓘(ℝ, Fin (n + 1) → ℝ) (𝓡∂ (n + 1)) ψ.toFun
            (EuclideanSpace.equiv (Fin (n + 1)) ℝ a)).comp
          (EuclideanSpace.equiv (Fin (n + 1)) ℝ).toContinuousLinearMap := by
      refine ContinuousLinearMap.ext fun v => ?_
      exact he' _
    rw [hA]
    exact h
  · change Orientation.map (Fin (n + 1))
      ((EuclideanSpace.equiv (Fin (n + 1)) ℝ).toLinearEquiv.trans e'.toLinearEquiv) _ = _
    rw [DifferentialGeometry.orientation_map_trans, orientation_map_euclideanEquiv_basisFun]
    exact hor

/-- The DG local degree theorem for the coordinate expression of an oriented ball
parametrization: in translated coordinates its local homology map is `sign det A` times the
translation, where `A` is its derivative. -/
theorem ballEuclideanChart_translation_eq (ψ : OrientedBallParam n o)
    (hψ : ∀ z ∈ ψ.domain, ψ.toFun z ∉ (𝓡∂ (n + 1)).boundary M)
    {a : EuclideanSpace ℝ (Fin (n + 1))} (ha : EuclideanSpace.equiv (Fin (n + 1)) ℝ a ∈ ψ.domain) :
    ∃ A : EuclideanSpace ℝ (Fin (n + 1)) ≃L[ℝ] EuclideanSpace ℝ (Fin (n + 1)),
      Orientation.map (Fin (n + 1)) A.toLinearEquiv
          (EuclideanSpace.basisFun (Fin (n + 1)) ℝ).toBasis.orientation =
        o.orientation (ψ.toFun (EuclideanSpace.equiv (Fin (n + 1)) ℝ a)) ∧
      (integralRelativeHomologyMap (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))))
          (toContinuousMap (Homeomorph.subRight (ballEuclideanChart ψ hψ a a)))
          (show MapsTo (Homeomorph.subRight (ballEuclideanChart ψ hψ a a))
            ({ballEuclideanChart ψ hψ a a}ᶜ : Set (EuclideanSpace ℝ (Fin (n + 1))))
            ({0}ᶜ : Set (EuclideanSpace ℝ (Fin (n + 1))))
            from fun _ hx => sub_ne_zero.mpr hx)).comp
          (integralLocalHomologyOpenPartialHomeomorphIso
            (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1)))) (ballEuclideanChart ψ hψ a) a
            (mem_ballEuclideanChart_source ψ hψ ha)).hom.hom =
        (SignType.sign (LinearMap.det A.toLinearMap) : ℤ) •
          integralRelativeHomologyMap (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))))
            (toContinuousMap (Homeomorph.subRight a))
            (show MapsTo (Homeomorph.subRight a) ({a}ᶜ : Set (EuclideanSpace ℝ (Fin (n + 1))))
              ({0}ᶜ : Set (EuclideanSpace ℝ (Fin (n + 1))))
              from fun _ hx => sub_ne_zero.mpr hx) := by
  obtain ⟨A, hA, hor⟩ := exists_hasFDerivAt_ballEuclideanChart ψ hψ ha
  let e := ballEuclideanChart ψ hψ a
  have has : a ∈ e.source := mem_ballEuclideanChart_source ψ hψ ha
  have he : DifferentiableAt ℝ e a := hA.differentiableAt
  have hA' : HasFDerivAt e (A : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] _) (e.symm (e a)) := by
    rw [e.left_inv has]
    exact hA
  have he' : DifferentiableAt ℝ e.symm (e a) :=
    (HasFDerivAt.of_local_left_inverse (e.continuousAt_symm (e.map_source has)) hA'
      (e.eventually_right_inverse' has)).differentiableAt
  have h := integralLocalHomologyOpenPartialHomeomorphIso_translation_eq_det_sign e a has he he'
  rw [hA.fderiv] at h
  exact ⟨A, hor, h⟩

theorem sign_det_eq_ite {N : ℕ} {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    (A : V ≃ₗ[ℝ] V) (ω₀ : Orientation ℝ V (Fin N)) (hN : Fintype.card (Fin N) = Module.finrank ℝ V)
    [Decidable (Orientation.map (Fin N) A ω₀ = ω₀)] :
    (SignType.sign (LinearMap.det (A : V →ₗ[ℝ] V)) : ℤ) =
      if Orientation.map (Fin N) A ω₀ = ω₀ then 1 else -1 := by
  by_cases h : Orientation.map (Fin N) A ω₀ = ω₀
  · rw [ite_eq_left h, sign_pos ((Orientation.map_eq_iff_det_pos ω₀ A hN).mp h)]
    rfl
  · rw [ite_eq_right h]
    rcases Orientation.eq_or_eq_neg (Orientation.map (Fin N) A ω₀) ω₀ (by rw [← hN]) with h' | h'
    · exact absurd h' h
    · rw [sign_neg ((Orientation.map_eq_neg_iff_det_neg ω₀ A hN).mp h')]
      rfl

end BallChart

end IndexTheory.Topology

namespace IndexTheory.Topology

open Set TopologicalSpace CategoryTheory Filter
open DifferentialGeometry DifferentialGeometry.Topology IndexTheory.DeRham

section TauEuclidean

variable (n : ℕ)

theorem tau_boundary_norm (t : Convexity.StdSimplex ℝ (Fin (n + 2)))
    (ht : t ∈ stdSimplexBoundary n) :
    1 / ((n : ℝ) + 1) ≤ ‖(tauSimplex (n + 1)).toContinuousSimplex t‖ := by
  obtain ⟨i, hi⟩ := ht
  set x := ((stdSimplexAffHomeomorph (n + 1)).symm t).1 with hx
  have hval : (tauSimplex (n + 1)).toContinuousSimplex t = tauMap (n + 1) x := rfl
  have hxj : ∀ j : Fin (n + 1), x j = t.weights j.succ := fun j => rfl
  have htot : ∑ i : Fin (n + 2), t.weights i = 1 := by
    have h := t.total
    rwa [Finsupp.sum_fintype _ _ (fun _ => rfl)] at h
  rw [Fin.sum_univ_succ] at htot
  have hm : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hcoord : ∀ j : Fin (n + 1), tauMap (n + 1) x j = ((n : ℝ) + 2) * x j - 1 := by
    intro j
    simp only [tauMap, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    push_cast
    ring
  rw [hval]
  refine Fin.cases (fun hi => ?_) (fun j hi => ?_) i hi
  · -- the slanted face: coordinates sum to one
    have hsum : ∑ j, x j = 1 := by
      simp only [hxj]
      linarith
    by_contra hlt
    push Not at hlt
    have hj : ∀ j : Fin (n + 1), tauMap (n + 1) x j < 1 / ((n : ℝ) + 1) := fun j =>
      lt_of_le_of_lt (le_trans (le_abs_self _) ((Real.norm_eq_abs _).symm.le.trans
        (norm_le_pi_norm _ j))) hlt
    have hlt2 : ∑ j, tauMap (n + 1) x j < ∑ _j : Fin (n + 1), 1 / ((n : ℝ) + 1) :=
      Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun j _ => hj j
    have hs : ∑ j, tauMap (n + 1) x j = 1 := by
      simp only [hcoord, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      push_cast
      ring
    rw [hs, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hlt2
    push_cast at hlt2
    rw [mul_one_div_cancel hm.ne'] at hlt2
    exact lt_irrefl _ hlt2
  · have h0 : x j = 0 := by rw [hxj]; exact hi
    have hc : tauMap (n + 1) x j = -1 := by rw [hcoord, h0]; ring
    have h1 : (1 : ℝ) ≤ ‖tauMap (n + 1) x‖ := by
      have := norm_le_pi_norm (tauMap (n + 1) x) j
      rw [hc, norm_neg, norm_one] at this
      exact this
    have h2 : 1 / ((n : ℝ) + 1) ≤ 1 := by
      rw [div_le_one hm]
      linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    linarith

/-- The positively oriented affine simplex `τ` in `E = EuclideanSpace ℝ (Fin (n+1))`. -/
noncomputable def euclideanTauSimplex :
    C(Convexity.StdSimplex ℝ (Fin (n + 2)), EuclideanSpace ℝ (Fin (n + 1))) :=
  ⟨fun t => (EuclideanSpace.equiv (Fin (n + 1)) ℝ).symm ((tauSimplex (n + 1)).toContinuousSimplex t),
    (EuclideanSpace.equiv (Fin (n + 1)) ℝ).symm.continuous.comp
      (tauSimplex (n + 1)).toContinuousSimplex.continuous⟩

theorem euclideanTauSimplex_mapsTo (c : ℝ) (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (a : EuclideanSpace ℝ (Fin (n + 1)))
    (ha : ‖EuclideanSpace.equiv (Fin (n + 1)) ℝ a‖ < 1 / ((n : ℝ) + 1))
    (t : Convexity.StdSimplex ℝ (Fin (n + 2))) (ht : t ∈ stdSimplexBoundary n) :
    euclideanTauSimplex n t - c • a ≠ 0 := by
  intro h
  have h2 := congrArg (EuclideanSpace.equiv (Fin (n + 1)) ℝ) h
  rw [map_sub, map_smul, map_zero] at h2
  change (EuclideanSpace.equiv (Fin (n + 1)) ℝ) ((EuclideanSpace.equiv (Fin (n + 1)) ℝ).symm
    ((tauSimplex (n + 1)).toContinuousSimplex t)) - _ = 0 at h2
  rw [ContinuousLinearEquiv.apply_symm_apply, sub_eq_zero] at h2
  have hb := tau_boundary_norm n t ht
  rw [h2, norm_smul, Real.norm_eq_abs, abs_of_nonneg hc0] at hb
  have : c * ‖EuclideanSpace.equiv (Fin (n + 1)) ℝ a‖ ≤ ‖EuclideanSpace.equiv (Fin (n + 1)) ℝ a‖ :=
    mul_le_of_le_one_left (norm_nonneg _) hc1
  linarith

theorem euclideanTauSimplex_facesIn (a : EuclideanSpace ℝ (Fin (n + 1)))
    (ha : ‖EuclideanSpace.equiv (Fin (n + 1)) ℝ a‖ < 1 / ((n : ℝ) + 1)) :
    MapsTo (euclideanTauSimplex n) (stdSimplexBoundary n)
      ({a}ᶜ : Set (EuclideanSpace ℝ (Fin (n + 1)))) := fun t ht h => by
  have := euclideanTauSimplex_mapsTo n 1 zero_le_one le_rfl a ha t ht
  rw [one_smul, sub_ne_zero] at this
  exact this h

/-- **Translation of the simplex class.** For a point `a` inside `τ`, translating the class of
`τ` at `a` to the origin gives the class of `τ` at the origin. -/
theorem translate_euclideanTauClass (a : EuclideanSpace ℝ (Fin (n + 1)))
    (ha : ‖EuclideanSpace.equiv (Fin (n + 1)) ℝ a‖ < 1 / ((n : ℝ) + 1)) :
    integralRelativeHomologyMap (n + 1) (toContinuousMap (Homeomorph.subRight a))
        (show MapsTo (Homeomorph.subRight a) ({a}ᶜ : Set (EuclideanSpace ℝ (Fin (n + 1))))
          ({0}ᶜ : Set (EuclideanSpace ℝ (Fin (n + 1)))) from fun _ hx => sub_ne_zero.mpr hx)
        (simplexRelClass n (euclideanTauSimplex n) _
          (fun i t => euclideanTauSimplex_facesIn n a ha (facesIn_id n i t))) =
      simplexRelClass n (euclideanTauSimplex n) _
        (fun i t => euclideanTauSimplex_facesIn n 0 (by rw [map_zero, norm_zero]; positivity)
          (facesIn_id n i t)) := by
  have : Subsingleton (integralSingularHomology (n + 1) (EuclideanSpace ℝ (Fin (n + 1)))) :=
    integralSingularHomology_subsingleton_of_contractible (n + 1) (by omega) _
  refine (simplexRelClass_map n _ _ _ _ _ _).trans ?_
  have h₀ : MapsTo ((toContinuousMap (Homeomorph.subRight a)).comp (euclideanTauSimplex n))
      (stdSimplexBoundary n) ({0}ᶜ : Set (EuclideanSpace ℝ (Fin (n + 1)))) := fun t ht => by
    have := euclideanTauSimplex_mapsTo n 1 zero_le_one le_rfl a ha t ht
    rw [one_smul] at this
    exact this
  have h₁ : MapsTo (euclideanTauSimplex n) (stdSimplexBoundary n)
      ({0}ᶜ : Set (EuclideanSpace ℝ (Fin (n + 1)))) := fun t ht => by
    have := euclideanTauSimplex_mapsTo n 0 le_rfl zero_le_one a ha t ht
    rw [zero_smul, sub_zero] at this
    exact this
  let H : ContinuousMap.Homotopy (singularPairRestriction _ h₀) (singularPairRestriction _ h₁) :=
    { toFun := fun p => ⟨euclideanTauSimplex n p.2.val - (1 - (p.1 : ℝ)) • a,
        euclideanTauSimplex_mapsTo n (1 - (p.1 : ℝ)) (by linarith [p.1.2.2])
          (by linarith [p.1.2.1]) a ha p.2.val p.2.property⟩
      continuous_toFun := by
        apply Continuous.subtype_mk
        exact ((euclideanTauSimplex n).continuous.comp
          (continuous_subtype_val.comp continuous_snd)).sub
          ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
            continuous_const)
      map_zero_left := fun t => by
        apply Subtype.ext
        change euclideanTauSimplex n t.val - (1 - (0 : ℝ)) • a = euclideanTauSimplex n t.val - a
        rw [sub_zero, one_smul]
      map_one_left := fun t => by
        apply Subtype.ext
        change euclideanTauSimplex n t.val - (1 - (1 : ℝ)) • a = euclideanTauSimplex n t.val
        rw [sub_self, zero_smul, sub_zero] }
  exact simplexRelClass_eq_of_homotopic n _ _ _ h₀ h₁ ⟨H⟩

end TauEuclidean

end IndexTheory.Topology

namespace IndexTheory.Topology

open Set TopologicalSpace CategoryTheory Filter
open DifferentialGeometry DifferentialGeometry.Topology IndexTheory.DeRham

section ChartComparison

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  [IsManifold (𝓡∂ (n + 1)) ∞ M] [T2Space M] {o : ManifoldOrientation (𝓡∂ (n + 1)) M (n + 1)}

theorem simplexRelClass_congr {X : Type} [TopologicalSpace X] (k : ℕ)
    {σ σ' : C(Convexity.StdSimplex ℝ (Fin (k + 2)), X)} (h : σ = σ') (A : Set X)
    (hσ : FacesIn k σ A) (hσ' : FacesIn k σ' A) :
    simplexRelClass k σ A hσ = simplexRelClass k σ' A hσ' := by
  subst h
  rfl

theorem orientationCast_inj {V : Type} [AddCommGroup V] [Module ℝ V] {a b : ℕ} (h h' : a = b)
    (v w : Orientation ℝ V (Fin a)) :
    orientationCast h v = orientationCast h' w ↔ v = w := by
  subst h
  rfl

omit [T2Space M] in
theorem trivializationAt_self_interiorOpens (x : interiorOpens (n := n) (M := M)) :
    let _ := interiorOpensChartedSpace (n := n) (M := M)
    let _ : IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) 1
        (interiorOpens (n := n) (M := M)) :=
      (DifferentialGeometry.Manifold.interiorIsManifold (𝓡∂ (n + 1)) ∞
        (M := interiorOpens (n := n) (M := M))).of_le (by simp)
    ∀ (h : x ∈ (trivializationAt (EuclideanSpace ℝ (Fin (n + 1)))
        (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1)))) x).baseSet),
      ((trivializationAt (EuclideanSpace ℝ (Fin (n + 1)))
        (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1)))) x).continuousLinearEquivAt ℝ x
          h).toLinearEquiv = LinearEquiv.refl ℝ _ := by
  intro _ _ h
  apply LinearEquiv.ext
  intro v
  change ((trivializationAt (EuclideanSpace ℝ (Fin (n + 1)))
    (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1)))) x).continuousLinearEquivAt ℝ x h) v = v
  rw [Bundle.Trivialization.coe_continuousLinearEquivAt_eq,
    TangentBundle.continuousLinearMapAt_trivializationAt_eq_core (mem_chart_source _ x)]
  exact tangentCoordChange_self (mem_extChartAt_source x)

/-- The simplex `ψ ∘ τ` as a singular simplex of the interior. -/
noncomputable def ballInteriorSimplex (ψ : OrientedBallParam n o)
    (hψ : ∀ z ∈ ψ.domain, ψ.toFun z ∉ (𝓡∂ (n + 1)).boundary M) :
    C(Convexity.StdSimplex ℝ (Fin (n + 2)), interiorOpens (n := n) (M := M)) :=
  ⟨fun t => ballInteriorMap ψ hψ ((tauSimplex (n + 1)).toContinuousSimplex t),
    (ballInteriorMap_continuousOn ψ hψ).comp_continuous
      (tauSimplex (n + 1)).toContinuousSimplex.continuous
      (fun t => ψ.tauMap_mem _ ((stdSimplexAffHomeomorph (n + 1)).symm t).2)⟩

omit [T2Space M] in
theorem ballInteriorSimplex_facesIn (ψ : OrientedBallParam n o)
    (hψ : ∀ z ∈ ψ.domain, ψ.toFun z ∉ (𝓡∂ (n + 1)).boundary M)
    (a : EuclideanSpace ℝ (Fin (n + 1)))
    (ha : ‖EuclideanSpace.equiv (Fin (n + 1)) ℝ a‖ < 1 / ((n : ℝ) + 1))
    (had : EuclideanSpace.equiv (Fin (n + 1)) ℝ a ∈ ψ.domain) :
    FacesIn n (ballInteriorSimplex ψ hψ)
      ({ballInteriorMap ψ hψ (EuclideanSpace.equiv (Fin (n + 1)) ℝ a)}ᶜ :
        Set (interiorOpens (n := n) (M := M))) := fun i t h => by
  have hτ := euclideanTauSimplex_facesIn n a ha (facesIn_id n i t)
  apply hτ
  have hinj := ballInteriorMap_injOn ψ hψ
    (ψ.tauMap_mem _ ((stdSimplexAffHomeomorph (n + 1)).symm
      (Convexity.StdSimplex.map i.succAbove t)).2) had h
  change (EuclideanSpace.equiv (Fin (n + 1)) ℝ).symm
    ((tauSimplex (n + 1)).toContinuousSimplex (Convexity.StdSimplex.map i.succAbove t)) = a
  rw [show (tauSimplex (n + 1)).toContinuousSimplex (Convexity.StdSimplex.map i.succAbove t) =
      EuclideanSpace.equiv (Fin (n + 1)) ℝ a from hinj, ContinuousLinearEquiv.symm_apply_apply]

theorem moduleCat_comp_hom_apply {A B C : ModuleCat.{0} ℤ} (f : A ⟶ B) (g : B ⟶ C) (x : A) :
    (f ≫ g).hom x = g.hom (f.hom x) := rfl

/-- The local homology isomorphism of the coordinate expression of `ψ`, applied to the class of
the Euclidean simplex `τ` at `a`, is the chart image of the class of `ψ ∘ τ` at `ψ (L a)`. -/
theorem ballEuclideanChart_iso_tauClass (ψ : OrientedBallParam n o)
    (hψ : ∀ z ∈ ψ.domain, ψ.toFun z ∉ (𝓡∂ (n + 1)).boundary M)
    (a : EuclideanSpace ℝ (Fin (n + 1)))
    (ha : ‖EuclideanSpace.equiv (Fin (n + 1)) ℝ a‖ < 1 / ((n : ℝ) + 1))
    (had : EuclideanSpace.equiv (Fin (n + 1)) ℝ a ∈ ψ.domain) :
    let _ := interiorOpensChartedSpace (n := n) (M := M)
    (integralLocalHomologyOpenPartialHomeomorphIso (n + 1) (ballEuclideanChart ψ hψ a) a
        (mem_ballEuclideanChart_source ψ hψ had)).hom.hom
      (simplexRelClass n (euclideanTauSimplex n) ({a}ᶜ : Set (EuclideanSpace ℝ (Fin (n + 1))))
        (fun i t => euclideanTauSimplex_facesIn n a ha (facesIn_id n i t))) =
    (integralLocalHomologyOpenPartialHomeomorphIso (n + 1)
        (chartAt (EuclideanSpace ℝ (Fin (n + 1)))
          (ballInteriorMap ψ hψ (EuclideanSpace.equiv (Fin (n + 1)) ℝ a)))
        (ballInteriorMap ψ hψ (EuclideanSpace.equiv (Fin (n + 1)) ℝ a))
        (mem_chart_source _ _)).hom.hom
      (simplexRelClass n (ballInteriorSimplex ψ hψ) _ (ballInteriorSimplex_facesIn ψ hψ a ha had)) := by
  intro _
  let L := (EuclideanSpace.equiv (Fin (n + 1)) ℝ).toHomeomorph.toOpenPartialHomeomorph
  let x := ballInteriorMap ψ hψ (EuclideanSpace.equiv (Fin (n + 1)) ℝ a)
  let φ := chartAt (EuclideanSpace ℝ (Fin (n + 1))) x
  let F := (ballInteriorChart ψ hψ).trans φ
  have hF : L a ∈ F.source :=
    ⟨had, show ballInteriorMap ψ hψ (EuclideanSpace.equiv (Fin (n + 1)) ℝ a) ∈ φ.source from
      mem_chart_source _ _⟩
  have h1 := integralLocalHomologyOpenPartialHomeomorphIso_trans (n + 1) L F a (mem_univ a) hF
  have h2 := integralLocalHomologyOpenPartialHomeomorphIso_trans (n + 1) (ballInteriorChart ψ hψ) φ
    (L a) had (mem_chart_source _ _)
  change (integralLocalHomologyOpenPartialHomeomorphIso (n + 1) (L.trans F) a ⟨mem_univ a, hF⟩).hom.hom
    _ = _
  rw [h1, Iso.trans_hom]
  erw [moduleCat_comp_hom_apply]
  erw [openPartialHomeomorphIso_simplexRelClass n L a (mem_univ a) (euclideanTauSimplex n)
      (fun _ => mem_univ _) (fun i t => euclideanTauSimplex_facesIn n a ha (facesIn_id n i t))]
  have hτ : (⟨fun t => L (euclideanTauSimplex n t),
      L.continuousOn.comp_continuous (euclideanTauSimplex n).continuous (fun _ => mem_univ _)⟩ :
        C(Convexity.StdSimplex ℝ (Fin (n + 2)), Fin (n + 1) → ℝ)) =
      (tauSimplex (n + 1)).toContinuousSimplex := by
    ext t i
    change (EuclideanSpace.equiv (Fin (n + 1)) ℝ) ((EuclideanSpace.equiv (Fin (n + 1)) ℝ).symm
      ((tauSimplex (n + 1)).toContinuousSimplex t)) i = _
    rw [ContinuousLinearEquiv.apply_symm_apply]
  have hτfaces : FacesIn n (tauSimplex (n + 1)).toContinuousSimplex
      ({L a} ᶜ : Set (Fin (n + 1) → ℝ)) := hτ ▸ (fun i t h => euclideanTauSimplex_facesIn n a ha
        (facesIn_id n i t) (L.injOn (mem_univ _) (mem_univ _) h))
  erw [simplexRelClass_congr n hτ _ _ hτfaces]
  change (integralLocalHomologyOpenPartialHomeomorphIso (n + 1) ((ballInteriorChart ψ hψ).trans φ)
    (L a) hF).hom.hom _ = _
  rw [h2, Iso.trans_hom]
  erw [moduleCat_comp_hom_apply]
  erw [openPartialHomeomorphIso_simplexRelClass n (ballInteriorChart ψ hψ) (L a) had
      (tauSimplex (n + 1)).toContinuousSimplex
      (fun t => ψ.tauMap_mem _ ((stdSimplexAffHomeomorph (n + 1)).symm t).2) hτfaces]
  rfl

end ChartComparison

end IndexTheory.Topology

namespace IndexTheory.Topology

open Set TopologicalSpace CategoryTheory Filter
open DifferentialGeometry DifferentialGeometry.Topology IndexTheory.DeRham

section BallNormalization

theorem smul_linearMap_apply' {A B : Type*} [AddCommGroup A] [AddCommGroup B] [Module ℤ A]
    [Module ℤ B] (c : ℤ) (f : A →ₗ[ℤ] B) (x : A) : (c • f) x = c • f x := rfl

theorem localHomologyPointTransport_simplexRelClass {X : Type} [TopologicalSpace X] (k : ℕ)
    (σ : C(Convexity.StdSimplex ℝ (Fin (k + 2)), X)) {p q : X} (h : p = q)
    (hσ : FacesIn k σ ({p}ᶜ : Set X)) (hσ' : FacesIn k σ ({q}ᶜ : Set X)) :
    localHomologyPointTransport (k + 1) h (simplexRelClass k σ _ hσ) =
      simplexRelClass k σ _ hσ' := by
  subst h
  rfl

theorem localHomologyDegreeTransport_symm_apply {X : Type} [TopologicalSpace X] (x : X)
    {a b : ℕ} (h : a = b) (c : integralLocalHomology b x) :
    localHomologyDegreeTransport x h (localHomologyDegreeTransport x h.symm c) = c := by
  subst h
  rfl

theorem euclideanTauClass_eq_simplexRelClass (n : ℕ) :
    euclideanTauClass n = simplexRelClass n (euclideanTauSimplex n) _
      (fun i t => euclideanTauSimplex_facesIn n 0 (by rw [map_zero, norm_zero]; positivity)
        (facesIn_id n i t)) := by
  have h1 : IndexTheory.DeRham.tauIntegralClass n = simplexRelClass n
      (tauSimplex (n + 1)).toContinuousSimplex ({0}ᶜ : Set (Fin (n + 1) → ℝ))
      (fun i t => tauRelCycle_punctured_hyp n _ (tau_boundary_norm n _ (facesIn_id n i t))) := rfl
  unfold euclideanTauClass
  rw [h1]
  refine (congrArg (localHomologyPointTransport (n + 1) (euclideanCoordinateHomeomorph_zero n))
    (simplexRelClass_map n _ _ _ ⟨euclideanCoordinateHomeomorph n,
      (euclideanCoordinateHomeomorph n).continuous⟩ _
      (fun _ hy => (euclideanCoordinateHomeomorph n).injective.ne hy))).trans ?_
  exact localHomologyPointTransport_simplexRelClass n _ _ _ _

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  [IsManifold (𝓡∂ (n + 1)) ∞ M] [T2Space M] [CompactSpace M]

open Classical in
/-- **Oriented ball normalization (integral, at the centre of the chart point).** For an oriented
ball parametrization `ψ` with values in the interior and a point `L a` of its domain inside the
test simplex `τ`, the class of the simplex `ψ ∘ τ` in `H_{n+1}(M°, M° ∖ ψ(L a); ℤ)` is
`tauLocalDegree n` times the local orientation class. -/
theorem ballInteriorSimplex_class_eq (o : ManifoldOrientation (𝓡∂ (n + 1)) M (n + 1))
    (ψ : OrientedBallParam n o)
    (hψ : ∀ z ∈ ψ.domain, ψ.toFun z ∉ (𝓡∂ (n + 1)).boundary M)
    (a : EuclideanSpace ℝ (Fin (n + 1)))
    (ha : ‖EuclideanSpace.equiv (Fin (n + 1)) ℝ a‖ < 1 / ((n : ℝ) + 1))
    (had : EuclideanSpace.equiv (Fin (n + 1)) ℝ a ∈ ψ.domain) :
    simplexRelClass n (ballInteriorSimplex ψ hψ) _ (ballInteriorSimplex_facesIn ψ hψ a ha had) =
      tauLocalDegree n • localHomologyDegreeTransport _ finrank_euclideanSpace_fin
        (orientationLocalClass o (ballInteriorMap ψ hψ (EuclideanSpace.equiv (Fin (n + 1)) ℝ a))) := by
  let E := EuclideanSpace ℝ (Fin (n + 1))
  let _ := interiorOpensChartedSpace (n := n) (M := M)
  let _ : IsManifold 𝓘(ℝ, E) 1 (interiorOpens (n := n) (M := M)) :=
    (DifferentialGeometry.Manifold.interiorIsManifold (𝓡∂ (n + 1)) ∞
      (M := interiorOpens (n := n) (M := M))).of_le (by simp)
  let x := ballInteriorMap ψ hψ (EuclideanSpace.equiv (Fin (n + 1)) ℝ a)
  let φ := chartAt E x
  have hfr : Module.finrank ℝ E = n + 1 := finrank_euclideanSpace_fin
  -- the engine statement, transported to degree `n + 1`
  have hE : ∀ (N : ℕ) (hN : Module.finrank ℝ E = N),
      ((integralRelativeHomologyMap N (toContinuousMap (Homeomorph.subRight (φ x)))
          (show MapsTo (Homeomorph.subRight (φ x)) ({φ x}ᶜ : Set E) ({0}ᶜ : Set E) from
            fun _ hz => sub_ne_zero.mpr hz)).comp
        (integralLocalHomologyOpenPartialHomeomorphIso N φ x (mem_chart_source E x)).hom.hom)
        (localHomologyDegreeTransport x hN (orientationLocalClass o x)) =
      localHomologyDegreeTransport (0 : E) hN
        (if (Orientation.map _
          ((trivializationAt E (TangentSpace 𝓘(ℝ, E)) x).continuousLinearEquivAt ℝ x
            (by simpa only [TangentBundle.trivializationAt_baseSet] using
              (mem_chart_source E x))).toLinearEquiv
          (interiorTangentOrientation o x)) = standardOrientation n
        then canonicalLocalGenerator n else -canonicalLocalGenerator n) := by
    rintro N rfl
    exact orientationLocalClass_chart o x x (mem_chart_source E x)
  have hE' := hE (n + 1) hfr
  -- the DG local degree statement, transported to degree `n + 1`
  obtain ⟨A, hor, hDG⟩ := ballEuclideanChart_translation_eq ψ hψ had
  have hDG' : ∀ (N : ℕ) (hN : Module.finrank ℝ E = N),
      (integralRelativeHomologyMap N
          (toContinuousMap (Homeomorph.subRight (ballEuclideanChart ψ hψ a a)))
          (show MapsTo (Homeomorph.subRight (ballEuclideanChart ψ hψ a a))
            ({ballEuclideanChart ψ hψ a a}ᶜ : Set E) ({0}ᶜ : Set E)
            from fun _ hx => sub_ne_zero.mpr hx)).comp
          (integralLocalHomologyOpenPartialHomeomorphIso N (ballEuclideanChart ψ hψ a) a
            (mem_ballEuclideanChart_source ψ hψ had)).hom.hom =
        (SignType.sign (LinearMap.det A.toLinearMap) : ℤ) •
          integralRelativeHomologyMap N (toContinuousMap (Homeomorph.subRight a))
            (show MapsTo (Homeomorph.subRight a) ({a}ᶜ : Set E) ({0}ᶜ : Set E)
              from fun _ hx => sub_ne_zero.mpr hx) := by
    rintro N rfl
    exact hDG
  have hDG'' := LinearMap.congr_fun (hDG' (n + 1) hfr)
    (simplexRelClass n (euclideanTauSimplex n) ({a}ᶜ : Set E)
      (fun i t => euclideanTauSimplex_facesIn n a ha (facesIn_id n i t)))
  rw [LinearMap.comp_apply, ballEuclideanChart_iso_tauClass ψ hψ a ha had] at hDG''
  rw [smul_linearMap_apply'] at hDG''
  rw [translate_euclideanTauClass n a ha, ← euclideanTauClass_eq_simplexRelClass,
    euclideanTauClass_eq_tauLocalDegree_smul] at hDG''
  -- the orientation condition
  have hcond : (Orientation.map _
      ((trivializationAt E (TangentSpace 𝓘(ℝ, E)) x).continuousLinearEquivAt ℝ x
        (by simpa only [TangentBundle.trivializationAt_baseSet] using
          (mem_chart_source E x))).toLinearEquiv
      (interiorTangentOrientation o x) = standardOrientation n) ↔
      Orientation.map (Fin (n + 1)) A.toLinearEquiv
        (EuclideanSpace.basisFun (Fin (n + 1)) ℝ).toBasis.orientation =
      (EuclideanSpace.basisFun (Fin (n + 1)) ℝ).toBasis.orientation := by
    rw [trivializationAt_self_interiorOpens x]
    erw [Orientation.map_refl]
    erw [Equiv.refl_apply]
    unfold interiorTangentOrientation standardOrientation
    erw [orientationCast_inj]
    rw [hor]
    have hx : (x : M) = ψ.toFun (EuclideanSpace.equiv (Fin (n + 1)) ℝ a) :=
      ballInteriorMap_val ψ hψ had
    rw [hx]
  have hsign := sign_det_eq_ite A.toLinearEquiv
    (EuclideanSpace.basisFun (Fin (n + 1)) ℝ).toBasis.orientation (by simp)
  -- injectivity of the chart map in degree `n + 1`
  have hinj : Function.Injective
      ((integralRelativeHomologyMap (n + 1) (toContinuousMap (Homeomorph.subRight (φ x)))
          (show MapsTo (Homeomorph.subRight (φ x)) ({φ x}ᶜ : Set E) ({0}ᶜ : Set E) from
            fun _ hz => sub_ne_zero.mpr hz)).comp
        (integralLocalHomologyOpenPartialHomeomorphIso (n + 1) φ x (mem_chart_source E x)).hom.hom) := by
    rw [LinearMap.coe_comp]
    refine Function.Injective.comp ?_ ?_
    · exact (ModuleCat.mono_iff_injective (integralRelativeHomologyHomeomorphIso
        (n + 1) (Homeomorph.subRight (φ x)) ({φ x}ᶜ : Set E)
        ({0}ᶜ : Set E) (fun _ hz => sub_ne_zero.mpr hz)
        (fun z hz heq => by
          apply hz
          change z + φ x = φ x at heq
          exact add_right_cancel (heq.trans (zero_add _).symm))).hom).mp inferInstance
    · exact (ModuleCat.mono_iff_injective _).mp inferInstance
  apply hinj
  rw [map_zsmul, hE']
  change _ = tauLocalDegree n • localHomologyDegreeTransport (0 : E) hfr _
  have hcanon : localHomologyDegreeTransport (0 : E) hfr (canonicalLocalGenerator n) =
      positiveLocalGenerator n := localHomologyDegreeTransport_symm_apply _ hfr _
  by_cases hA : Orientation.map (Fin (n + 1)) A.toLinearEquiv
      (EuclideanSpace.basisFun (Fin (n + 1)) ℝ).toBasis.orientation =
      (EuclideanSpace.basisFun (Fin (n + 1)) ℝ).toBasis.orientation
  · rw [ite_eq_left (hcond.mpr hA), hcanon]
    rw [hsign, ite_eq_left hA, one_smul] at hDG''
    exact hDG''
  · rw [ite_eq_right (fun h => hA (hcond.mp h)), map_neg, hcanon]
    rw [hsign, ite_eq_right hA] at hDG''
    refine hDG''.trans ?_
    simp

open Classical in
/-- Local images of the integral relative fundamental class, in degree `n + 1`. -/
theorem integralRelativeFundamentalClass_local_succ
    (o : ManifoldOrientation (𝓡∂ (n + 1)) M (n + 1)) (u : interiorOpens (n := n) (M := M)) :
    integralRelativeHomologyMap (n + 1) (ContinuousMap.id M)
        (show MapsTo (ContinuousMap.id M) ((𝓡∂ (n + 1)).boundary M) ({u.val}ᶜ : Set M) from
          fun _y hy hyx => u.property ((mem_singleton_iff.mp hyx) ▸ hy))
        (integralRelativeFundamentalClass o) =
      integralRelativeHomologyMap (n + 1)
        (⟨Subtype.val, continuous_subtype_val⟩ : C(interiorOpens (n := n) (M := M), M))
        (show MapsTo Subtype.val ({u}ᶜ : Set (interiorOpens (n := n) (M := M)))
          ({u.val}ᶜ : Set M) from
          fun _y hy hyx => hy (Subtype.ext (mem_singleton_iff.mp hyx)))
        (localHomologyDegreeTransport u finrank_euclideanSpace_fin (orientationLocalClass o u)) := by
  have key : ∀ (N : ℕ) (h : Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) = N),
      integralRelativeHomologyMap N (ContinuousMap.id M)
          (show MapsTo (ContinuousMap.id M) ((𝓡∂ (n + 1)).boundary M) ({u.val}ᶜ : Set M) from
            fun _y hy hyx => u.property ((mem_singleton_iff.mp hyx) ▸ hy))
          (cast (congrArg (fun N => (integralRelativeHomology N ((𝓡∂ (n + 1)).boundary M) : Type))
            h) (integralRelativeFundamentalClassAux o)) =
        integralRelativeHomologyMap N
          (⟨Subtype.val, continuous_subtype_val⟩ : C(interiorOpens (n := n) (M := M), M))
          (show MapsTo Subtype.val ({u}ᶜ : Set (interiorOpens (n := n) (M := M)))
            ({u.val}ᶜ : Set M) from
            fun _y hy hyx => hy (Subtype.ext (mem_singleton_iff.mp hyx)))
          (localHomologyDegreeTransport u h (orientationLocalClass o u)) := by
    rintro N rfl
    exact integralRelativeFundamentalClassAux_local o u
  exact key _ _

omit [CompactSpace M] in
/-- Open excision for the interior: `H(U, U ∖ K) → H(M, M ∖ K)` is bijective for compact `K ⊆ U`. -/
theorem interiorExcision_bijective (k : ℕ) (K : Set M) (hK : IsCompact K)
    (hKU : K ⊆ ((𝓡∂ (n + 1)).boundary M)ᶜ) :
    Function.Bijective (integralRelativeHomologyMap k
      (⟨Subtype.val, continuous_subtype_val⟩ : C(interiorOpens (n := n) (M := M), M))
      (show MapsTo Subtype.val {u : interiorOpens (n := n) (M := M) | u.val ∈ Kᶜ} Kᶜ from
        fun _ h => h)) := by
  have hcover : Kᶜ ∪ (((𝓡∂ (n + 1)).boundary M)ᶜ : Set M) = univ := by
    apply eq_univ_of_forall
    intro p
    by_cases hp : p ∈ K
    · exact Or.inr (hKU hp)
    · exact Or.inl hp
  have := integralRelativeChainMap_openExcision Kᶜ (((𝓡∂ (n + 1)).boundary M)ᶜ : Set M)
    hK.isClosed.isOpen_compl (interiorOpens (n := n) (M := M)).isOpen hcover
  exact (ConcreteCategory.isIso_iff_bijective _).mp
    (inferInstanceAs (IsIso (HomologicalComplex.homologyMap
      (integralRelativeChainMap (singularSubspaceInclusion (((𝓡∂ (n + 1)).boundary M)ᶜ : Set M))
        (subspaceIntersection_mapsTo Kᶜ (((𝓡∂ (n + 1)).boundary M)ᶜ : Set M))) k)))

theorem integralRelativeHomologyMap_comp_apply_eq {X Y Y' Z : Type} [TopologicalSpace X]
    [TopologicalSpace Y] [TopologicalSpace Y'] [TopologicalSpace Z] (k : ℕ)
    (f : C(X, Y)) (g : C(Y, Z)) (f' : C(X, Y')) (g' : C(Y', Z))
    {A : Set X} {B : Set Y} {B' : Set Y'} {D : Set Z}
    (hf : MapsTo f A B) (hg : MapsTo g B D) (hf' : MapsTo f' A B') (hg' : MapsTo g' B' D)
    (h : g.comp f = g'.comp f') (x : integralRelativeHomology k A) :
    integralRelativeHomologyMap k g hg (integralRelativeHomologyMap k f hf x) =
      integralRelativeHomologyMap k g' hg' (integralRelativeHomologyMap k f' hf' x) := by
  rw [← LinearMap.comp_apply, ← integralRelativeHomologyMap_comp, ← LinearMap.comp_apply,
    ← integralRelativeHomologyMap_comp]
  have key : ∀ (F : C(X, Z)) (hF : MapsTo F A D) (hF' : MapsTo (g'.comp f') A D),
      F = g'.comp f' → integralRelativeHomologyMap k F hF = integralRelativeHomologyMap k _ hF' := by
    rintro F hF hF' rfl
    rfl
  rw [key _ _ (hg'.comp hf') h]

/-- The singular simplex `ψ ∘ τ` of `M` (the continuous simplex underlying `ψ.simplex`). -/
noncomputable def ballSimplexM {o : ManifoldOrientation (𝓡∂ (n + 1)) M (n + 1)}
    (ψ : OrientedBallParam n o) : C(Convexity.StdSimplex ℝ (Fin (n + 2)), M) :=
  ψ.simplex.toContinuousSimplex

omit [T2Space M] [CompactSpace M] in
theorem ballSimplexM_apply {o : ManifoldOrientation (𝓡∂ (n + 1)) M (n + 1)}
    (ψ : OrientedBallParam n o) (t : Convexity.StdSimplex ℝ (Fin (n + 2))) :
    ballSimplexM ψ t = ψ.toFun ((tauSimplex (n + 1)).toContinuousSimplex t) := rfl

omit [T2Space M] [CompactSpace M] in
theorem ballImage_subset_interior {o : ManifoldOrientation (𝓡∂ (n + 1)) M (n + 1)}
    (ψ : OrientedBallParam n o)
    (hψ : ∀ z ∈ ψ.domain, ψ.toFun z ∉ (𝓡∂ (n + 1)).boundary M) {r : ℝ} (hr : r ≤ 1) :
    ψ.ballImage r ⊆ ((𝓡∂ (n + 1)).boundary M)ᶜ := by
  rintro _ ⟨z, hz, rfl⟩
  exact hψ z (ψ.closedBall_subset (Metric.closedBall_subset_closedBall hr hz))

omit [T2Space M] [CompactSpace M] in
theorem ballSimplexM_facesIn {o : ManifoldOrientation (𝓡∂ (n + 1)) M (n + 1)}
    (ψ : OrientedBallParam n o) {r : ℝ} (hr : r < 1 / ((n : ℝ) + 1)) :
    FacesIn n (ballSimplexM ψ) (ψ.ballImage r)ᶜ := by
  intro i t ⟨z, hz, hzt⟩
  have hr1 : r ≤ 1 := hr.le.trans (by
    rw [div_le_one (by positivity)]
    linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
  have hzd : z ∈ ψ.domain := ψ.closedBall_subset (Metric.closedBall_subset_closedBall hr1 hz)
  have htd : (tauSimplex (n + 1)).toContinuousSimplex (Convexity.StdSimplex.map i.succAbove t) ∈
      ψ.domain := ψ.tauMap_mem _ ((stdSimplexAffHomeomorph (n + 1)).symm _).2
  have heq := ψ.injOn hzd htd hzt
  have hb := tau_boundary_norm n _ (facesIn_id n i t)
  change 1 / ((n : ℝ) + 1) ≤ ‖(tauSimplex (n + 1)).toContinuousSimplex
    (Convexity.StdSimplex.map i.succAbove t)‖ at hb
  rw [← heq] at hb
  have := mem_closedBall_zero_iff.mp hz
  linarith

/-- **Oriented ball normalization (integral, ball level).** For an oriented ball parametrization
`ψ` with values in the interior and `r < 1/(n+1)`, the image of `k • [M, ∂M]` in
`H_{n+1}(M, M ∖ ψ(B̄(0,r)); ℤ)` is the class of the simplex `ψ ∘ τ`, where
`k = tauLocalDegree n`. -/
theorem integralRelativeFundamentalClass_ball (o : ManifoldOrientation (𝓡∂ (n + 1)) M (n + 1))
    (ψ : OrientedBallParam n o)
    (hψ : ∀ z ∈ ψ.domain, ψ.toFun z ∉ (𝓡∂ (n + 1)).boundary M) {r : ℝ}
    (hr : r < 1 / ((n : ℝ) + 1)) :
    integralRelativeHomologyMap (n + 1) (ContinuousMap.id M)
        (show MapsTo (ContinuousMap.id M) ((𝓡∂ (n + 1)).boundary M) (ψ.ballImage r)ᶜ from
          fun _p hp hpK => (ballImage_subset_interior ψ hψ (hr.le.trans (by
            rw [div_le_one (by positivity)]
            linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]))) hpK hp)
        (tauLocalDegree n • integralRelativeFundamentalClass o) =
      simplexRelClass n (ballSimplexM ψ) _ (ballSimplexM_facesIn ψ hr) := by
  let E := EuclideanSpace ℝ (Fin (n + 1))
  let _ := interiorOpensChartedSpace (n := n) (M := M)
  let U := interiorOpens (n := n) (M := M)
  have hr1 : r ≤ 1 := hr.le.trans (by
    rw [div_le_one (by positivity)]
    linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
  let K := ψ.ballImage r
  have hKc : IsCompact K := ψ.isCompact_ballImage hr1
  have hKU : K ⊆ ((𝓡∂ (n + 1)).boundary M)ᶜ := ballImage_subset_interior ψ hψ hr1
  let incl : C(U, M) := ⟨Subtype.val, continuous_subtype_val⟩
  let KU : Set U := {u | u.val ∈ K}
  have hKUc : IsCompact KU := by
    rw [Subtype.isCompact_iff]
    convert hKc using 1
    ext p
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact hu
    · intro hp
      exact ⟨⟨p, hKU hp⟩, hp, rfl⟩
  obtain ⟨b, hb⟩ := (interiorExcision_bijective (n + 1) K hKc hKU).2
    (integralRelativeHomologyMap (n + 1) (ContinuousMap.id M)
        (show MapsTo (ContinuousMap.id M) ((𝓡∂ (n + 1)).boundary M) Kᶜ from
          fun _p hp hpK => hKU hpK hp)
        (tauLocalDegree n • integralRelativeFundamentalClass o))
  have hfacesU : FacesIn n (ballInteriorSimplex ψ hψ) KUᶜ := fun i t h =>
    ballSimplexM_facesIn ψ hr i t (by
      change ((ballInteriorSimplex ψ hψ) (Convexity.StdSimplex.map i.succAbove t)).val ∈ K at h
      rwa [show ((ballInteriorSimplex ψ hψ) (Convexity.StdSimplex.map i.succAbove t)).val =
          ballSimplexM ψ (Convexity.StdSimplex.map i.succAbove t) from
        ballInteriorMap_val ψ hψ (ψ.tauMap_mem _ ((stdSimplexAffHomeomorph (n + 1)).symm _).2)] at h)
  have hR : simplexRelClass n (ballSimplexM ψ) _ (ballSimplexM_facesIn ψ hr) =
      integralRelativeHomologyMap (n + 1) incl (show MapsTo incl KUᶜ Kᶜ from fun _ h => h)
        (simplexRelClass n (ballInteriorSimplex ψ hψ) KUᶜ hfacesU) := by
    rw [simplexRelClass_map]
    apply simplexRelClass_congr
    ext t
    exact (ballInteriorMap_val ψ hψ (ψ.tauMap_mem _ ((stdSimplexAffHomeomorph (n + 1)).symm t).2)).symm
  rw [hR, ← hb]
  congr 1
  apply integralRelativeHomology_eq_of_local_restrictions (E := E) (X := U) (n + 1)
    (by rw [finrank_euclideanSpace_fin]) KU hKUc
  intro u hu
  -- the local inclusion at `u` is injective
  have hJ : Function.Injective (integralRelativeHomologyMap (n + 1) incl
      (show MapsTo Subtype.val ({u}ᶜ : Set U) ({u.val}ᶜ : Set M) from
        fun _y hy hyx => hy (Subtype.ext (mem_singleton_iff.mp hyx)))) :=
    (ModuleCat.mono_iff_injective
      (integralLocalHomologyNeighborhoodIso (n + 1) u.val U U.isOpen u.property).hom).mp
      inferInstance
  apply hJ
  -- left side
  refine (integralRelativeHomologyMap_comp_apply_eq (n + 1) (ContinuousMap.id U) incl incl
      (ContinuousMap.id M) _ _ (show MapsTo incl KUᶜ Kᶜ from fun _ h => h)
      (show MapsTo (ContinuousMap.id M) Kᶜ ({u.val}ᶜ : Set M) from
        compl_subset_compl.mpr (singleton_subset_iff.mpr hu)) rfl b).trans ?_
  refine ((congrArg _ hb).trans ?_).trans (integralRelativeHomologyMap_comp_apply_eq (n + 1)
      (ContinuousMap.id U) incl incl (ContinuousMap.id M) _ _
      (show MapsTo incl KUᶜ Kᶜ from fun _ h => h)
      (show MapsTo (ContinuousMap.id M) Kᶜ ({u.val}ᶜ : Set M) from
        compl_subset_compl.mpr (singleton_subset_iff.mpr hu)) rfl _).symm
  -- the point normalization at `u`
  obtain ⟨y, hy, hyu⟩ := hu
  have hyd : y ∈ ψ.domain := ψ.closedBall_subset (Metric.closedBall_subset_closedBall hr1 hy)
  let a := (EuclideanSpace.equiv (Fin (n + 1)) ℝ).symm y
  have hay : EuclideanSpace.equiv (Fin (n + 1)) ℝ a = y :=
    ContinuousLinearEquiv.apply_symm_apply _ _
  have ha : ‖EuclideanSpace.equiv (Fin (n + 1)) ℝ a‖ < 1 / ((n : ℝ) + 1) := by
    rw [hay]
    exact lt_of_le_of_lt (mem_closedBall_zero_iff.mp hy) hr
  have had : EuclideanSpace.equiv (Fin (n + 1)) ℝ a ∈ ψ.domain := by rw [hay]; exact hyd
  have key := ballInteriorSimplex_class_eq o ψ hψ a ha had
  have hp₀ : ballInteriorMap ψ hψ (EuclideanSpace.equiv (Fin (n + 1)) ℝ a) = u := by
    apply Subtype.ext
    rw [ballInteriorMap_val ψ hψ had, hay]
    exact hyu
  have gen : ∀ (p : U) (hp : ballInteriorMap ψ hψ (EuclideanSpace.equiv (Fin (n + 1)) ℝ a) = p)
      (hfp : FacesIn n (ballInteriorSimplex ψ hψ) ({p}ᶜ : Set U)),
      simplexRelClass n (ballInteriorSimplex ψ hψ) _ hfp = tauLocalDegree n •
        localHomologyDegreeTransport p finrank_euclideanSpace_fin (orientationLocalClass o p) := by
    rintro p rfl hfp
    exact key
  have hfu : FacesIn n (ballInteriorSimplex ψ hψ) ({u}ᶜ : Set U) :=
    hp₀ ▸ ballInteriorSimplex_facesIn ψ hψ a ha had
  rw [← LinearMap.comp_apply, ← integralRelativeHomologyMap_comp, map_zsmul]
  erw [integralRelativeFundamentalClass_local_succ o u]
  rw [← map_zsmul, ← gen u hp₀ hfu, simplexRelClass_map]
  refine Eq.trans ?_ (congrArg (integralRelativeHomologyMap (n + 1) (ContinuousMap.id M) _)
    (simplexRelClass_map n _ _ _ incl _ _)).symm
  refine Eq.trans ?_ (simplexRelClass_map n _ _ _ (ContinuousMap.id M) _ _).symm
  exact simplexRelClass_congr n (ContinuousMap.id_comp _).symm _ _ _

end BallNormalization

end IndexTheory.Topology

namespace IndexTheory.Topology

open Set TopologicalSpace CategoryTheory Filter
open DifferentialGeometry DifferentialGeometry.Topology IndexTheory.DeRham
open Convexity.StdSimplex (coordinateSet coordinateEquiv coordinateHomeomorph coordinateMap
  coordinateBarycenter)

section FourSimplexGenerator

/-- If `f` is a linear bijection and `f x` is a generator, then `x` is a generator. -/
theorem bijective_zsmul_of_bijective_map {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    [Module ℤ A] [Module ℤ B] (f : A →ₗ[ℤ] B) (hf : Function.Bijective f) (x : A)
    (h : Function.Bijective (fun z : ℤ => z • f x)) :
    Function.Bijective (fun z : ℤ => z • x) := by
  have he : (fun z : ℤ => z • f x) = f ∘ (fun z : ℤ => z • x) := by
    funext z
    simp only [Function.comp_apply, map_zsmul]
  rw [he] at h
  exact (Function.Bijective.of_comp_iff' hf _).mp h

/-- The coordinate 4-simplex punctured at its barycentre. -/
abbrev punct5 : Set (coordinateSet ℝ (Fin 5)) := {coordinateBarycenter}ᶜ

/-- The identity singular simplex of the coordinate 4-simplex. -/
noncomputable def coordIdSimplex : C(Convexity.StdSimplex ℝ (Fin 5), coordinateSet ℝ (Fin 5)) :=
  ⟨coordinateHomeomorph ℝ (Fin 5), (coordinateHomeomorph ℝ (Fin 5)).continuous⟩

theorem coordIdSimplex_facesIn :
    FacesIn 3 coordIdSimplex punct5 :=
  fun i t h => by
    have hz : (coordIdSimplex (Convexity.StdSimplex.map i.succAbove t)).val i = 0 := by
      change ((Convexity.StdSimplex.map i.succAbove t).weights) i = 0
      exact Finsupp.mapDomain_of_notMem_range _ _ (fun ⟨j, hj⟩ => Fin.succAbove_ne i j hj)
    rw [mem_singleton_iff.mp h] at hz
    change ((Fintype.card (Fin 5) : ℝ))⁻¹ = 0 at hz
    norm_num at hz

/-- The boundary sphere of the 4-simplex, included in the punctured simplex. -/
noncomputable def boundaryToPunctured :
    C(ULift.{0} (Simplex.boundary (Fin 5)),
      punct5) :=
  ⟨fun p => ⟨p.down.val, Simplex.boundary_ne_barycenter p.down.property⟩,
    ((continuous_subtype_val.comp continuous_uliftDown).subtype_mk _)⟩

/-- The inclusion of the punctured coordinate simplex. -/
noncomputable def puncturedIncl :
    C(punct5, coordinateSet ℝ (Fin 5)) :=
  singularSubspaceInclusion _

theorem boundaryToPunctured_chain :
    (integralSingularChainMap (puncturedIncl.comp boundaryToPunctured)).f 3
      (simplexBoundaryChain.{0} 2) =
      (integralSingularChains (coordinateSet ℝ (Fin 5))).d (3 + 1) 3
        (simplexChainOf 3 coordIdSimplex) := by
  rw [simplexBoundaryChain, map_sum, simplexChainOf, integralSimplexChain_boundary]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_zsmul, integralSimplexChain_map]
  congr 2
  apply (integralSingularSimplexEquiv 3 _).injective
  apply ContinuousMap.ext
  intro p
  rw [integralSingularSimplexMap_apply, Equiv.apply_symm_apply]
  change (simplexBoundaryFace.{0} 2 i p).down.val =
    coordinateEquiv ℝ (Fin 5) (Convexity.StdSimplex.map i.succAbove p)
  rw [Convexity.StdSimplex.coordinateEquiv_map]
  rfl

/-- The boundary cycle of the standard 4-simplex generates `H_3(∂Δ⁴; ℤ)`. -/
theorem simplexBoundaryClass_generator :
    Function.Bijective (fun z : ℤ => z • integralHomologyClass 2 (simplexBoundaryChain.{0} 2)
      (simplexBoundaryChain_boundary 2)) := by
  have hS : integralSingularHomologyMap 3 (simplexBoundarySphereMap.{0} 2)
      (integralHomologyClass 2 (simplexBoundaryChain.{0} 2) (simplexBoundaryChain_boundary 2)) =
      simplexBoundarySphereClass.{0} 2 := by
    rw [simplexBoundarySphereClass, ← integralHomologyClass_eq_integralSingularCycleClass,
      integralSingularHomologyMap_integralHomologyClass]
    rfl
  have hgen := (isSphereHomologyGenerator_iff_bijective_zsmul 2 _).mp
    isSphereHomologyGenerator_simplexBoundarySphereClass_three
  let e : ULift.{0} (Simplex.boundary (Fin 5)) ≃ₜ liftedHomotopySphere.{0} 2 :=
    Homeomorph.ulift.trans ((Simplex.stdSimplexNormedBoundarySphereHomeomorph
      (EuclideanSpace.equiv (Fin 4) ℝ).symm).trans Homeomorph.ulift.symm)
  have hbij : Function.Bijective (integralSingularHomologyMap 3 (simplexBoundarySphereMap.{0} 2)) :=
    (integralSingularHomologyHomotopyEquiv 3 e.toHomotopyEquiv).bijective
  rw [← hS] at hgen
  exact bijective_zsmul_of_bijective_map _ hbij _ hgen

theorem boundaryToPunctured_bijective :
    Function.Bijective (integralSingularHomologyMap 3 boundaryToPunctured) := by
  have h1 : Function.Bijective (integralSingularHomologyMap 3
      (⟨ULift.down, continuous_uliftDown⟩ :
        C(ULift.{0} (Simplex.boundary (Fin 5)), Simplex.boundary (Fin 5)))) :=
    (integralSingularHomologyHomotopyEquiv 3 (Homeomorph.ulift.{0, 0}).toHomotopyEquiv).bijective
  have h2 : Function.Bijective (integralSingularHomologyMap 3
      (Simplex.boundaryInclusion (I := Fin 5))) :=
    (integralSingularHomologyHomotopyEquiv 3 (Simplex.radialHomotopyEquiv (I := Fin 5)).symm).bijective
  have h := integralSingularHomologyMap_comp 3
    (⟨ULift.down, continuous_uliftDown⟩ :
      C(ULift.{0} (Simplex.boundary (Fin 5)), Simplex.boundary (Fin 5)))
    (Simplex.boundaryInclusion (I := Fin 5))
  have heq : integralSingularHomologyMap 3 boundaryToPunctured =
      integralSingularHomologyMap 3 ((Simplex.boundaryInclusion (I := Fin 5)).comp
        ⟨ULift.down, continuous_uliftDown⟩) := rfl
  rw [heq, h]
  exact h2.comp h1

theorem boundaryToPunctured_chain_cycle :
    (integralSingularChains punct5).d (2 + 1) 2
      ((integralSingularChainMap boundaryToPunctured).f (2 + 1) (simplexBoundaryChain.{0} 2)) = 0 := by
  rw [integralSingularChainMap_d, simplexBoundaryChain_boundary, map_zero]

/-- The connecting homomorphism sends the identity simplex class to the boundary class. -/
theorem connecting_coordIdClass :
    integralRelativeConnecting 3 punct5
        (simplexRelClass 3 coordIdSimplex _ coordIdSimplex_facesIn) =
      integralSingularHomologyMap 3 boundaryToPunctured
        (integralHomologyClass 2 (simplexBoundaryChain.{0} 2) (simplexBoundaryChain_boundary 2)) := by
  rw [integralSingularHomologyMap_integralHomologyClass, integralHomologyClass_eq_moduleHomologyClass]
  refine moduleHomologyClass_connecting (integralRelativeChainSequence_shortExact _) (3 + 1) 3
    (by rfl) _ (simplexChainOf 3 coordIdSimplex) rfl _ ?_
  rw [integralSingularCycleOfChain_val]
  have hc := congrArg (fun k => k.f 3)
    (integralSingularChainMap_comp boundaryToPunctured puncturedIncl)
  change (integralSingularChainMap (puncturedIncl.comp boundaryToPunctured)).f 3 =
    (integralSingularChainMap boundaryToPunctured).f 3 ≫
      (integralSingularChainMap puncturedIncl).f 3 at hc
  have h1 := congrArg (fun F => F (simplexBoundaryChain.{0} 2)) (congrArg ModuleCat.Hom.hom hc)
  exact h1.symm.trans boundaryToPunctured_chain

theorem bijective_zsmul_map_of_bijective {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    [Module ℤ A] [Module ℤ B] (f : A →ₗ[ℤ] B) (hf : Function.Bijective f) (x : A)
    (h : Function.Bijective (fun z : ℤ => z • x)) :
    Function.Bijective (fun z : ℤ => z • f x) := by
  have he : (fun z : ℤ => z • f x) = f ∘ (fun z : ℤ => z • x) := by
    funext z
    simp only [Function.comp_apply, map_zsmul]
  rw [he]
  exact hf.comp h

/-- **The identity simplex generates** `H_4(Δ⁴, Δ⁴ ∖ b; ℤ)`. -/
theorem coordIdClass_generator :
    Function.Bijective (fun z : ℤ => z • simplexRelClass 3 coordIdSimplex punct5
      coordIdSimplex_facesIn) := by
  have : ContractibleSpace (coordinateSet ℝ (Fin 5)) :=
    (Convexity.StdSimplex.convex_coordinateSet ℝ (Fin 5)).contractibleSpace
      ⟨_, (coordinateBarycenter : coordinateSet ℝ (Fin 5)).property⟩
  let δ := integralRelativeConnectingEquivOfContractible 3 (by norm_num) punct5
  apply bijective_zsmul_of_bijective_map δ.toLinearMap δ.bijective
  change Function.Bijective (fun z : ℤ => z • integralRelativeConnecting 3 punct5
    (simplexRelClass 3 coordIdSimplex punct5 coordIdSimplex_facesIn))
  rw [connecting_coordIdClass]
  exact bijective_zsmul_map_of_bijective _ boundaryToPunctured_bijective _
    simplexBoundaryClass_generator

/-- The affine map `x ↦ 5 x - 𝟙` of `ℝ⁴`. -/
noncomputable def tauAffineHomeomorph : (Fin 4 → ℝ) ≃ₜ (Fin 4 → ℝ) :=
  (Homeomorph.smulOfNeZero (5 : ℝ) (by norm_num)).trans (Homeomorph.addRight (-1 : Fin 4 → ℝ))

theorem tauAffineHomeomorph_barycenter :
    tauAffineHomeomorph (simplexCoordinateInclusion 4 coordinateBarycenter) = 0 := by
  funext j
  change (5 : ℝ) * (Fintype.card (Fin 5) : ℝ)⁻¹ + -1 = 0
  norm_num

theorem tauAffineHomeomorph_comp :
    (⟨tauAffineHomeomorph, tauAffineHomeomorph.continuous⟩ : C(Fin 4 → ℝ, Fin 4 → ℝ)).comp
        ((simplexCoordinateInclusion 4).comp coordIdSimplex) =
      (tauSimplex 4).toContinuousSimplex := by
  ext t j
  change (5 : ℝ) * t.weights j.succ + -1 =
    (((4 : ℕ) : ℝ) + 1) * ((stdSimplexAffHomeomorph 4).symm t).1 j - 1
  rw [stdSimplexAffHomeomorph_symm_apply]
  push_cast
  ring

/-- The class of `τ` at the point `A(ι b)` (equal to the origin) is a generator. -/
theorem tauClass_four_generator :
    Function.Bijective (fun z : ℤ => z • simplexRelClass 3
      ((⟨tauAffineHomeomorph, tauAffineHomeomorph.continuous⟩ : C(Fin 4 → ℝ, Fin 4 → ℝ)).comp
        ((simplexCoordinateInclusion 4).comp coordIdSimplex))
      ({tauAffineHomeomorph (simplexCoordinateInclusion 4 coordinateBarycenter)}ᶜ : Set (Fin 4 → ℝ))
      (fun i t h => coordIdSimplex_facesIn i t (simplexCoordinateInclusion_injective 4
        (tauAffineHomeomorph.injective h)))) := by
  have hι := integralRelativeHomologyMap_simplexCoordinateInclusion_bijective 4 4
    coordinateBarycenter Simplex.barycenter_mem_openCell
  have hA := (integralLocalHomologyHomeomorphIso 4 tauAffineHomeomorph
    (simplexCoordinateInclusion 4 coordinateBarycenter)).toLinearEquiv.bijective
  have h1 := bijective_zsmul_map_of_bijective _ hι _ coordIdClass_generator
  have h2 := bijective_zsmul_map_of_bijective _ hA _ h1
  have h3 : Function.Bijective (fun z : ℤ => z • integralRelativeHomologyMap (3 + 1)
      ⟨tauAffineHomeomorph, tauAffineHomeomorph.continuous⟩
      (fun _ hy => tauAffineHomeomorph.injective.ne hy)
      (integralRelativeHomologyMap (3 + 1) (simplexCoordinateInclusion 4)
        (simplexCoordinateInclusion_mapsTo_pointComplement 4 coordinateBarycenter)
        (simplexRelClass 3 coordIdSimplex punct5 coordIdSimplex_facesIn))) := h2
  rw [simplexRelClass_map] at h3
  erw [simplexRelClass_map] at h3
  exact h3

end FourSimplexGenerator

end IndexTheory.Topology

namespace IndexTheory.Topology

open Set TopologicalSpace CategoryTheory Filter
open DifferentialGeometry DifferentialGeometry.Topology IndexTheory.DeRham
open Convexity.StdSimplex (coordinateSet coordinateEquiv coordinateHomeomorph coordinateMap
  coordinateBarycenter)

section DegreeOne

/-- In dimension four the integral class of the positively oriented simplex `τ` generates
`H_4(ℝ⁴, ℝ⁴ ∖ 0; ℤ)`. -/
theorem tauIntegralClass_three_generator :
    Function.Bijective (fun z : ℤ => z • IndexTheory.DeRham.tauIntegralClass 3) := by
  have h1 : IndexTheory.DeRham.tauIntegralClass 3 = simplexRelClass 3
      (tauSimplex 4).toContinuousSimplex ({0}ᶜ : Set (Fin 4 → ℝ))
      (fun i t => tauRelCycle_punctured_hyp 3 _ (tau_boundary_norm 3 _ (facesIn_id 3 i t))) := rfl
  have h2 : simplexRelClass 3 (tauSimplex 4).toContinuousSimplex ({0}ᶜ : Set (Fin 4 → ℝ))
      (fun i t => tauRelCycle_punctured_hyp 3 _ (tau_boundary_norm 3 _ (facesIn_id 3 i t))) =
      localHomologyPointTransport (3 + 1) tauAffineHomeomorph_barycenter
        (simplexRelClass 3
          ((⟨tauAffineHomeomorph, tauAffineHomeomorph.continuous⟩ : C(Fin 4 → ℝ, Fin 4 → ℝ)).comp
            ((simplexCoordinateInclusion 4).comp coordIdSimplex))
          ({tauAffineHomeomorph (simplexCoordinateInclusion 4 coordinateBarycenter)}ᶜ :
            Set (Fin 4 → ℝ))
          (fun i t h => coordIdSimplex_facesIn i t (simplexCoordinateInclusion_injective 4
            (tauAffineHomeomorph.injective h)))) := by
    refine Eq.trans ?_ (localHomologyPointTransport_simplexRelClass 3 _
      tauAffineHomeomorph_barycenter _ (by
        rw [tauAffineHomeomorph_comp]
        exact fun i t => tauRelCycle_punctured_hyp 3 _
          (tau_boundary_norm 3 _ (facesIn_id 3 i t)))).symm
    exact simplexRelClass_congr 3 tauAffineHomeomorph_comp.symm _ _ _
  rw [h1, h2]
  exact bijective_zsmul_linearEquiv _ _ tauClass_four_generator

theorem euclideanTauClass_three_generator :
    Function.Bijective (fun z : ℤ => z • euclideanTauClass 3) := by
  unfold euclideanTauClass
  exact bijective_zsmul_linearEquiv _ _ (bijective_zsmul_linearEquiv _ _
    tauIntegralClass_three_generator)

/-- **Local degree one.** In dimension four the positively oriented simplex has local degree
one: `tauLocalDegree 3 = 1`. -/
theorem tauLocalDegree_three : tauLocalDegree 3 = 1 := by
  have hgen := euclideanTauClass_three_generator
  have hpos := (positiveLocalGenerator_spec 3).1
  obtain ⟨m, hm⟩ := hgen.2 (positiveLocalGenerator 3)
  simp only at hm
  have h := euclideanTauClass_eq_tauLocalDegree_smul 3
  have hmk : (m * tauLocalDegree 3) • positiveLocalGenerator 3 = (1 : ℤ) • positiveLocalGenerator 3 := by
    rw [mul_smul, ← h, hm, one_smul]
  have h1 : m * tauLocalDegree 3 = 1 := hpos.1 hmk
  have hk := tauLocalDegree_pos 3
  have hm0 : 0 < m := by
    by_contra hc
    push Not at hc
    nlinarith
  nlinarith

/-- **The positive local generator in dimension four is the class of the positively oriented
standard simplex.** -/
theorem positiveLocalGenerator_three : positiveLocalGenerator 3 = euclideanTauClass 3 := by
  have h := euclideanTauClass_eq_tauLocalDegree_smul 3
  rw [tauLocalDegree_three, one_smul] at h
  exact h.symm

end DegreeOne

section DegreeOneNormalization

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 4) M]
  [IsManifold (𝓡∂ 4) ∞ M] [T2Space M] [CompactSpace M]

/-- **Exact normalization in dimension four (integral, ball level).** For every positively
oriented ball parametrization `ψ` of the interior and `r < 1/4`, the image of `[M, ∂M]` in
`H_4(M, M ∖ ψ(B̄(0, r)); ℤ)` is the class of the oriented test simplex `ψ ∘ τ`. -/
theorem integralRelativeFundamentalClass_ball_four (o : ManifoldOrientation (𝓡∂ 4) M 4)
    (ψ : OrientedBallParam 3 o)
    (hψ : ∀ z ∈ ψ.domain, ψ.toFun z ∉ (𝓡∂ 4).boundary M) {r : ℝ}
    (hr : r < 1 / ((3 : ℕ) + 1 : ℝ)) :
    integralRelativeHomologyMap (3 + 1) (ContinuousMap.id M)
        (show MapsTo (ContinuousMap.id M) ((𝓡∂ (3 + 1)).boundary M) (ψ.ballImage r)ᶜ from
          fun _p hp hpK => (ballImage_subset_interior ψ hψ (hr.le.trans (by
            rw [div_le_one (by positivity)]
            linarith [(Nat.cast_nonneg 3 : (0 : ℝ) ≤ 3)]))) hpK hp)
        (integralRelativeFundamentalClass (n := 3) o) =
      simplexRelClass 3 (ballSimplexM ψ) _ (ballSimplexM_facesIn ψ hr) := by
  have h := integralRelativeFundamentalClass_ball (n := 3) o ψ hψ hr
  rw [tauLocalDegree_three, one_smul] at h
  exact h

end DegreeOneNormalization

section RealNormalization

open DifferentialGeometry.Topology.SingularPair

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 4) M]
  [IsManifold (𝓡∂ 4) ∞ M] [T2Space M] [CompactSpace M]

/-- The open complement of a small ball image of an oriented ball parametrization. -/
def ballExteriorOpens {o : ManifoldOrientation (𝓡∂ 4) M 4} (ψ : OrientedBallParam 3 o) {r : ℝ}
    (hr : r < 1 / ((3 : ℕ) + 1 : ℝ)) : Opens M :=
  ⟨(ψ.ballImage r)ᶜ, (ψ.isCompact_ballImage (hr.le.trans (by norm_num))).isClosed.isOpen_compl⟩

omit [CompactSpace M] in
theorem ballSimplex_real_mem_cycles {o : ManifoldOrientation (𝓡∂ 4) M 4}
    (ψ : OrientedBallParam 3 o) {r : ℝ} (hr : r < 1 / ((3 : ℕ) + 1 : ℝ)) :
    ((pair (TopCat.of M) (ψ.ballImage r)ᶜ).chainComplexπ (ModuleCat.of ℝ (ULift.{0} ℝ))).f
        (3 + 1) (intChainToReal (3 + 1) (simplexChainOf 3 (ballSimplexM ψ))) ∈
      complexCycles ((pair (TopCat.of M) (ψ.ballImage r)ᶜ).chainComplex
        (ModuleCat.of ℝ (ULift.{0} ℝ))) (3 + 1) := by
  have hchain : intChainToReal (3 + 1) (simplexChainOf 3 (ballSimplexM ψ)) =
      smoothToSingularChain (3 + 1) (Finsupp.single ψ.simplex (1 : ℝ)) := by
    rw [smoothToSingularChain_single, one_smul, simplexChainOf, intChainToReal_simplex]
    rfl
  have hDG := singularRelativeProjection_mem_cycles' (I := 𝓡∂ 4) (ballExteriorOpens ψ hr) (3 + 1)
    ⟨_, ψ.simplex_mem_locRelCycles hr⟩
  have hπ := congrArg (fun F => F (smoothToSingularChain (3 + 1) (Finsupp.single ψ.simplex (1 : ℝ))))
    (congrArg ModuleCat.Hom.hom (congrArg (fun φ => HomologicalComplex.Hom.f φ (3 + 1))
      (DifferentialGeometry.Homology.relativeProjection_singularPairIso_hom (TopCat.of M)
        (ψ.ballImage r)ᶜ (ModuleCat.of ℝ (ULift.{0} ℝ)))))
  rw [hchain]
  have h2 := complexCycles_map (DifferentialGeometry.Homology.relativeChainComplexSingularPairIso
    (TopCat.of M) (ψ.ballImage r)ᶜ (ModuleCat.of ℝ (ULift.{0} ℝ))).hom (3 + 1) hDG
  convert h2 using 1
  exact hπ.symm

omit [CompactSpace M] in
/-- In the simplicial-pair model, the oriented ball class `ψ.singularLocalClass` is the class of
the real image of the integral simplex `ψ ∘ τ`. -/
theorem singularPairIso_singularLocalClass {o : ManifoldOrientation (𝓡∂ 4) M 4}
    (ψ : OrientedBallParam 3 o) {r : ℝ} (hr : r < 1 / ((3 : ℕ) + 1 : ℝ))
    (hcℝ : ((pair (TopCat.of M) (ψ.ballImage r)ᶜ).chainComplexπ (ModuleCat.of ℝ (ULift.{0} ℝ))).f
        (3 + 1) (intChainToReal (3 + 1) (simplexChainOf 3 (ballSimplexM ψ))) ∈
      complexCycles ((pair (TopCat.of M) (ψ.ballImage r)ᶜ).chainComplex
        (ModuleCat.of ℝ (ULift.{0} ℝ))) (3 + 1)) :
    (DifferentialGeometry.Homology.relativeHomologySingularPairIso (TopCat.of M) (ψ.ballImage r)ᶜ
        (ModuleCat.of ℝ (ULift.{0} ℝ)) (3 + 1)).hom.hom (ψ.singularLocalClass r hr) =
      complexCycleClass _ (3 + 1) ⟨_, hcℝ⟩ := by
  have hchain : intChainToReal (3 + 1) (simplexChainOf 3 (ballSimplexM ψ)) =
      smoothToSingularChain (3 + 1) (Finsupp.single ψ.simplex (1 : ℝ)) := by
    rw [smoothToSingularChain_single, one_smul, simplexChainOf, intChainToReal_simplex]
    rfl
  have hDG := singularRelativeProjection_mem_cycles' (I := 𝓡∂ 4) (ballExteriorOpens ψ hr) (3 + 1)
    ⟨_, ψ.simplex_mem_locRelCycles hr⟩
  have hsl : ψ.singularLocalClass r hr = complexCycleClass _ (3 + 1) ⟨_, hDG⟩ := by
    unfold OrientedBallParam.singularLocalClass
    congr 1
    apply Subtype.ext
    simp only [smoothToSingularChain_single, one_smul]
    rfl
  rw [hsl]
  have h := homologyMap_complexCycleClass
    (DifferentialGeometry.Homology.relativeChainComplexSingularPairIso (TopCat.of M)
      (ψ.ballImage r)ᶜ (ModuleCat.of ℝ (ULift.{0} ℝ))).hom (3 + 1) ⟨_, hDG⟩
  refine h.trans (congrArg _ (Subtype.ext ?_))
  have hπ := congrArg (fun F => F (smoothToSingularChain (3 + 1) (Finsupp.single ψ.simplex (1 : ℝ))))
    (congrArg ModuleCat.Hom.hom (congrArg (fun φ => HomologicalComplex.Hom.f φ (3 + 1))
      (DifferentialGeometry.Homology.relativeProjection_singularPairIso_hom (TopCat.of M)
        (ψ.ballImage r)ᶜ (ModuleCat.of ℝ (ULift.{0} ℝ)))))
  change _ = ((pair (TopCat.of M) (ψ.ballImage r)ᶜ).chainComplexπ
    (ModuleCat.of ℝ (ULift.{0} ℝ))).f (3 + 1) (intChainToReal (3 + 1)
      (simplexChainOf 3 (ballSimplexM ψ)))
  rw [hchain]
  exact hπ

/-- **Exact real normalization in dimension four.** For every positively oriented ball
parametrization `ψ` of the interior of a compact oriented 4-manifold with boundary and every
`r < 1/4`, the image of the real relative fundamental class `[M, ∂M]_ℝ` in
`H_4(M, M ∖ ψ(B̄(0, r)); ℝ)` is IndexTheory's oriented ball class `ψ.singularLocalClass r`
(read in the simplicial-pair model). -/
theorem realRelativeFundamentalClass_ball (o : ManifoldOrientation (𝓡∂ 4) M 4)
    (ψ : OrientedBallParam 3 o)
    (hψ : ∀ z ∈ ψ.domain, ψ.toFun z ∉ (𝓡∂ 4).boundary M) {r : ℝ}
    (hr : r < 1 / ((3 : ℕ) + 1 : ℝ)) :
    SSetPair.homologyMap (pairMap (𝟙 (TopCat.of M))
        (show Set.MapsTo (𝟙 (TopCat.of M)) ((𝓡∂ 4).boundary M) (ψ.ballImage r)ᶜ from
          fun _p hp hpK => (ballImage_subset_interior ψ hψ (hr.le.trans (by norm_num))) hpK hp))
        (ModuleCat.of ℝ (ULift.{0} ℝ)) (3 + 1) (realRelativeFundamentalClass (n := 3) o) =
      (DifferentialGeometry.Homology.relativeHomologySingularPairIso (TopCat.of M)
        (ψ.ballImage r)ᶜ (ModuleCat.of ℝ (ULift.{0} ℝ)) (3 + 1)).hom.hom
        (ψ.singularLocalClass r hr) := by
  have hKU := ballImage_subset_interior ψ hψ (hr.le.trans (by norm_num))
  unfold realRelativeFundamentalClass
  rw [realRelativeClass_map_id _ _ (fun _p hp hpK => hKU hpK hp)]
  have hball := integralRelativeFundamentalClass_ball_four o ψ hψ hr
  refine (congrArg (realRelativeClass (ψ.ballImage r)ᶜ 3) hball).trans ?_
  refine (realRelativeClass_eq _ 3 (simplexRelClass 3 (ballSimplexM ψ) _ (ballSimplexM_facesIn ψ hr))
      (simplexChainOf 3 (ballSimplexM ψ)) (simplexChainOf_mem_cycles 3 _ _ (ballSimplexM_facesIn ψ hr))
      (ballSimplex_real_mem_cycles ψ hr) rfl).trans ?_
  exact (singularPairIso_singularLocalClass ψ hr (ballSimplex_real_mem_cycles ψ hr)).symm

end RealNormalization

section EmptyPairs

open DifferentialGeometry.Topology.SingularPair
open scoped Simplicial

theorem isEmpty_toSSet_simplex (A : Type) [TopologicalSpace A] [IsEmpty A] (n : ℕ) :
    IsEmpty ((TopCat.toSSet.obj (TopCat.of A)) _⦋n⦌) :=
  ⟨fun x => isEmptyElim ((TopCat.of A).toSSetObjEquiv _ x
    (Convexity.StdSimplex.single (0 : Fin (n + 1))))⟩

theorem toSSet_hasDimensionLT_of_isEmpty (A : Type) [TopologicalSpace A] [IsEmpty A] :
    (TopCat.toSSet.obj (TopCat.of A)).HasDimensionLT 0 :=
  ⟨fun n _ => by
    ext x
    exact (isEmpty_toSSet_simplex A n).elim x⟩

/-- For an empty subspace, projection to relative homology is bijective. -/
theorem homologyπ_bijective_of_isEmpty (T : Type) [TopologicalSpace T] (A : Set T) [IsEmpty A]
    (k : ℕ) :
    Function.Bijective ((pair (TopCat.of T) A).homologyπ (C := ModuleCat.{0} ℝ)
      (ModuleCat.of ℝ (ULift.{0} ℝ)) k) := by
  have : (pair (TopCat.of T) A).left.HasDimensionLT 0 := toSSet_hasDimensionLT_of_isEmpty A
  exact ConcreteCategory.bijective_of_isIso _

/-- For an empty subspace, every absolute class is the image of a relative class. -/
theorem relativeToAbsolute_surjective_of_isEmpty (T : Type) [TopologicalSpace T] (A : Set T)
    [IsEmpty A] (k : ℕ) :
    Function.Surjective (ssetRelativeToAbsoluteCohomology (pair (TopCat.of T) A) k) := by
  intro y
  obtain ⟨β, rfl⟩ := ssetCocycleClass_surjective k y
  have hrel : (β : SSetCochain (pair (TopCat.of T) A).right k) ∈
      ssetRelativeCochains (pair (TopCat.of T) A) k := by
    rw [mem_ssetRelativeCochains]
    funext x
    exact (isEmpty_toSSet_simplex A k).elim x
  let α : (ssetRelativeCoboundary (pair (TopCat.of T) A) k).ker :=
    ⟨⟨β.val, hrel⟩, Subtype.ext (congrArg id β.property)⟩
  refine ⟨ssetRelativeCocycleClass _ k α, ?_⟩
  rw [ssetRelativeToAbsoluteCohomology_class]
  rfl

end EmptyPairs

section ClosedCase

open DifferentialGeometry.Topology.SingularPair

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 4) M]
  [IsManifold (𝓡∂ 4) ∞ M] [T2Space M] [CompactSpace M]

/-- **The real fundamental class of a closed oriented 4-manifold** (boundary empty): the unique
absolute class lifting the real relative fundamental class. -/
noncomputable def closedRealFundamentalClass (o : ManifoldOrientation (𝓡∂ 4) M 4)
    (hbd : (𝓡∂ 4).boundary M = ∅) :
    ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℝ) 4).obj
      (ModuleCat.of ℝ (ULift.{0} ℝ))).obj (TopCat.of M) :=
  haveI : IsEmpty ((𝓡∂ 4).boundary M) := Set.isEmpty_coe_sort.mpr hbd
  (Equiv.ofBijective _ (homologyπ_bijective_of_isEmpty M ((𝓡∂ 4).boundary M) 4)).symm
    (realRelativeFundamentalClass (n := 3) o)

theorem homologyπ_closedRealFundamentalClass (o : ManifoldOrientation (𝓡∂ 4) M 4)
    (hbd : (𝓡∂ 4).boundary M = ∅) :
    (pair (TopCat.of M) ((𝓡∂ 4).boundary M)).homologyπ (C := ModuleCat.{0} ℝ)
        (ModuleCat.of ℝ (ULift.{0} ℝ)) 4 (closedRealFundamentalClass o hbd) =
      realRelativeFundamentalClass (n := 3) o := by
  have : IsEmpty ((𝓡∂ 4).boundary M) := Set.isEmpty_coe_sort.mpr hbd
  exact (Equiv.ofBijective _ (homologyπ_bijective_of_isEmpty M ((𝓡∂ 4).boundary M) 4)).apply_symm_apply _

/-- **Closed case: the normalized class is IndexTheory's singular fundamental class.** For a
compact oriented 4-manifold (in the `𝓡∂ 4` model) with empty boundary, the absolute lift of
`[M, ∂M]_ℝ` satisfies `IsSingularFundamentalClass o`. -/
theorem isSingularFundamentalClass_closedRealFundamentalClass
    (o : ManifoldOrientation (𝓡∂ 4) M 4) (hbd : (𝓡∂ 4).boundary M = ∅) :
    IsSingularFundamentalClass o (closedRealFundamentalClass o hbd) := by
  intro ψ r _hr0 hr
  have hψ : ∀ z ∈ ψ.domain, ψ.toFun z ∉ (𝓡∂ 4).boundary M := by
    intro z _
    rw [hbd]
    exact Set.notMem_empty _
  have key := realRelativeFundamentalClass_ball o ψ hψ hr
  apply (DifferentialGeometry.Homology.relativeHomologySingularPairIso (TopCat.of M)
    (ψ.ballImage r)ᶜ (ModuleCat.of ℝ (ULift.{0} ℝ)) (3 + 1)).toLinearEquiv.injective
  change (DifferentialGeometry.Homology.relativeHomologySingularPairIso (TopCat.of M)
    (ψ.ballImage r)ᶜ (ModuleCat.of ℝ (ULift.{0} ℝ)) (3 + 1)).hom.hom _ =
      (DifferentialGeometry.Homology.relativeHomologySingularPairIso (TopCat.of M)
        (ψ.ballImage r)ᶜ (ModuleCat.of ℝ (ULift.{0} ℝ)) (3 + 1)).hom.hom _
  rw [← key, ← homologyπ_closedRealFundamentalClass o hbd]
  have h1 := congrArg (fun F => F.hom (closedRealFundamentalClass o hbd))
    (DifferentialGeometry.Homology.homologyProjection_singularPairIso_hom (TopCat.of M)
      (ψ.ballImage r)ᶜ (ModuleCat.of ℝ (ULift.{0} ℝ)) (3 + 1))
  refine h1.trans ?_
  have hsub : (𝓡∂ 4).boundary M ⊆ (ψ.ballImage r)ᶜ :=
    fun _p hp hpK => (ballImage_subset_interior ψ hψ (hr.le.trans (by norm_num))) hpK hp
  have hcomp : (pair (TopCat.of M) ((𝓡∂ 4).boundary M)).chainComplexπ
        (ModuleCat.of ℝ (ULift.{0} ℝ)) ≫
      SSetPair.chainComplexMap (pairMap (𝟙 (TopCat.of M))
        (show Set.MapsTo (𝟙 (TopCat.of M)) ((𝓡∂ 4).boundary M) (ψ.ballImage r)ᶜ from
          fun _ hx => hsub hx)) (ModuleCat.of ℝ (ULift.{0} ℝ)) =
      (pair (TopCat.of M) (ψ.ballImage r)ᶜ).chainComplexπ (ModuleCat.of ℝ (ULift.{0} ℝ)) :=
    HomologicalComplex.hom_ext _ _ fun j => ModuleCat.hom_ext (LinearMap.ext fun w =>
      IndexTheory.DeRham.pairMap_id_chainComplexπ _ _ hsub j w)
  have h3 : SSetPair.homologyMap (pairMap (𝟙 (TopCat.of M))
        (show Set.MapsTo (𝟙 (TopCat.of M)) ((𝓡∂ 4).boundary M) (ψ.ballImage r)ᶜ from
          fun _ hx => hsub hx)) (ModuleCat.of ℝ (ULift.{0} ℝ)) (3 + 1)
        ((pair (TopCat.of M) ((𝓡∂ 4).boundary M)).homologyπ (C := ModuleCat.{0} ℝ)
          (ModuleCat.of ℝ (ULift.{0} ℝ)) (3 + 1) (closedRealFundamentalClass o hbd)) =
      (pair (TopCat.of M) (ψ.ballImage r)ᶜ).homologyπ (C := ModuleCat.{0} ℝ)
        (ModuleCat.of ℝ (ULift.{0} ℝ)) (3 + 1) (closedRealFundamentalClass o hbd) := by
    change (HomologicalComplex.homologyMap ((pair (TopCat.of M) ((𝓡∂ 4).boundary M)).chainComplexπ
        (ModuleCat.of ℝ (ULift.{0} ℝ))) (3 + 1) ≫ HomologicalComplex.homologyMap
        (SSetPair.chainComplexMap (pairMap (𝟙 (TopCat.of M))
          (show Set.MapsTo (𝟙 (TopCat.of M)) ((𝓡∂ 4).boundary M) (ψ.ballImage r)ᶜ from
            fun _ hx => hsub hx)) (ModuleCat.of ℝ (ULift.{0} ℝ))) (3 + 1)).hom
        (closedRealFundamentalClass o hbd) = _
    rw [← HomologicalComplex.homologyMap_comp, hcomp]
    rfl
  exact h3.symm


end ClosedCase

end IndexTheory.Topology
