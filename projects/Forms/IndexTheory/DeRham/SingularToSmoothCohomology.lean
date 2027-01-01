import IndexTheory.DeRham.SSetCupProduct
import IndexTheory.DeRham.SmoothSignatureTheorem

/-! # Restriction from continuous to smooth singular cochains

Evaluating a continuous singular cochain on smooth simplices is a cochain map that preserves
cup products and is compatible with the Kronecker pairings.
-/

noncomputable section

open Manifold CategoryTheory
open scoped Manifold ContDiff Simplicial

namespace IndexTheory.DeRham

universe u

/-! ### Restriction from continuous singular cochains to smooth singular cochains -/

/-- The barycentric homeomorphism carries the vertex-shift embedding `Δ^a → Δ^N`
(`v_j ↦ v_{s+j}`) to the topological simplex map induced by `j ↦ j + s`. -/
theorem stdSimplexAffHomeomorph_symm_map_shift {s a N : ℕ} (h : s + a ≤ N)
    (g : Fin (a + 1) → Fin (N + 1)) (hg : ∀ j, (g j : ℕ) = j + s)
    (x : Convexity.StdSimplex ℝ (Fin (a + 1))) :
    (stdSimplexAffHomeomorph N).symm (Convexity.StdSimplex.map g x) =
      ⟨vertexShift s ((stdSimplexAffHomeomorph a).symm x).1,
        vertexShift_mapsTo s h ((stdSimplexAffHomeomorph a).symm x).2⟩ := by
  have hginj : Function.Injective g := fun j j' hjj' =>
    Fin.ext (by have := congrArg Fin.val hjj'; rw [hg, hg] at this; omega)
  apply (stdSimplexAffHomeomorph N).injective
  rw [Homeomorph.apply_symm_apply]
  apply Convexity.StdSimplex.ext
  apply Finsupp.ext
  intro m
  change Finsupp.mapDomain g x.weights m =
    baryCoord (vertexShift s ((stdSimplexAffHomeomorph a).symm x).1 : Fin N → ℝ) m
  rw [baryCoord_vertexShift s h]
  have hy : baryCoord ((stdSimplexAffHomeomorph a).symm x).1 = ⇑x.weights := by
    have := congrArg (fun w => ⇑(Convexity.StdSimplex.weights w))
      ((stdSimplexAffHomeomorph a).apply_symm_apply x)
    exact this
  rw [hy]
  have hm := m.isLt
  simp only [shiftTo]
  split_ifs with hms
  · have hgm : g ⟨m - s, hms.2⟩ = m := Fin.ext (by rw [hg]; dsimp only; omega)
    have h2 := Finsupp.mapDomain_apply_of_injective hginj x.weights ⟨m - s, hms.2⟩
    rw [hgm] at h2
    exact h2
  · apply Finsupp.mapDomain_of_notMem_range
    rintro ⟨j, hj⟩
    have h1 := congrArg Fin.val hj
    rw [hg] at h1
    have := j.isLt
    exact hms ⟨by omega, by omega⟩

section Restriction

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type u} [TopologicalSpace M] [ChartedSpace H M]

/-- Forgetting smoothness commutes with taking the sub-simplex on consecutive vertices. -/
theorem SmoothSimplex.toSingularSimplex_sub {N : ℕ} (σ : SmoothSimplex I M N) (s a : ℕ)
    (h : s + a ≤ N) :
    (σ.sub s a h).toSingularSimplex = ssetSub σ.toSingularSimplex s a h := by
  apply ((TopCat.of M).toSSetObjEquiv (Opposite.op ⦋a⦌)).injective
  apply ContinuousMap.ext
  intro x
  rw [SmoothSimplex.toSSetObjEquiv_toSingularSimplex, ssetSub, SmoothSimplex.toSingularSimplex,
    TopCat.toSSetObjEquiv_symm_naturality, Equiv.apply_symm_apply, ContinuousMap.comp_apply,
    SmoothSimplex.toContinuousSimplex_apply, SmoothSimplex.toContinuousSimplex_apply,
    SmoothSimplex.sub_apply]
  exact congrArg σ.1 (stdSimplexAffHomeomorph_symm_map_shift h
    (⇑(ConcreteCategory.hom (SimplexCategory.subinterval s a h))) (fun _ => rfl) x).symm

variable (I M) in
/-- Restriction of continuous singular cochains to smooth singular simplices:
`f ↦ (σ ↦ f σ)`, where a smooth simplex is regarded as a continuous one. -/
def singularToSmoothCochain (k : ℕ) :
    SSetCochain (TopCat.toSSet.obj (TopCat.of M)) k →ₗ[ℝ] SmoothCochain I M k :=
  LinearMap.funLeft ℝ ℝ SmoothSimplex.toSingularSimplex

theorem singularToSmoothCochain_apply (k : ℕ)
    (f : SSetCochain (TopCat.toSSet.obj (TopCat.of M)) k) (σ : SmoothSimplex I M k) :
    singularToSmoothCochain I M k f σ = f σ.toSingularSimplex :=
  rfl

/-- Restriction to smooth simplices is a cochain map. -/
theorem smoothCoboundary_singularToSmoothCochain (k : ℕ)
    (f : SSetCochain (TopCat.toSSet.obj (TopCat.of M)) k) :
    smoothCoboundary k (singularToSmoothCochain I M k f) =
      singularToSmoothCochain I M (k + 1) (ssetCoboundary _ k f) := by
  funext σ
  rw [smoothCoboundary_apply, singularToSmoothCochain_apply, ssetCoboundary_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [singularToSmoothCochain_apply, SmoothSimplex.toSingularSimplex_face]

/-- Restriction to smooth simplices preserves the Alexander–Whitney cup product. -/
theorem cupTo_singularToSmoothCochain (p q N : ℕ) (hN : p + q = N)
    (f : SSetCochain (TopCat.toSSet.obj (TopCat.of M)) p)
    (g : SSetCochain (TopCat.toSSet.obj (TopCat.of M)) q) :
    cupTo N hN (singularToSmoothCochain I M p f) (singularToSmoothCochain I M q g) =
      singularToSmoothCochain I M N (ssetCupTo N hN f g) := by
  funext σ
  rw [cupTo_apply, singularToSmoothCochain_apply, singularToSmoothCochain_apply,
    singularToSmoothCochain_apply, ssetCupTo_apply, SmoothSimplex.toSingularSimplex_sub,
    SmoothSimplex.toSingularSimplex_sub]

variable (I M) in
/-- Restriction of cocycles. -/
def singularToSmoothCocycle (k : ℕ) :
    (ssetCoboundary (TopCat.toSSet.obj (TopCat.of M)) k).ker →ₗ[ℝ]
      (smoothCoboundary (I := I) (M := M) k).ker :=
  (singularToSmoothCochain I M k).restrict fun f hf => by
    rw [LinearMap.mem_ker] at hf ⊢
    rw [smoothCoboundary_singularToSmoothCochain, hf, map_zero]

theorem singularToSmoothCocycle_coe (k : ℕ)
    (α : (ssetCoboundary (TopCat.toSSet.obj (TopCat.of M)) k).ker) :
    (singularToSmoothCocycle I M k α : SmoothCochain I M k) =
      singularToSmoothCochain I M k α :=
  rfl

private theorem smoothCocycleClass_singularToSmoothCocycle_eq_zero (k : ℕ)
    (α : (ssetCoboundary (TopCat.toSSet.obj (TopCat.of M)) k).ker)
    (hα : ssetCocycleClass k α = 0) :
    smoothCocycleClass k (singularToSmoothCocycle I M k α) = 0 := by
  cases k with
  | zero =>
    have h0 : α = 0 := ssetCocycleClass_zero_injective (hα.trans (map_zero _).symm)
    rw [h0, map_zero, map_zero]
  | succ k =>
    obtain ⟨γ, hγ⟩ := (ssetCocycleClass_eq_iff k α 0).1 (by rw [hα, map_zero])
    have hα' : singularToSmoothCocycle I M (k + 1) α =
        ⟨smoothCoboundary k (singularToSmoothCochain I M k γ),
          LinearMap.mem_ker.2 (smoothCoboundary_smoothCoboundary _ _)⟩ := by
      apply Subtype.ext
      rw [singularToSmoothCocycle_coe]
      change _ = smoothCoboundary k (singularToSmoothCochain I M k γ)
      rw [smoothCoboundary_singularToSmoothCochain, ← hγ, ZeroMemClass.coe_zero, sub_zero]
    rw [hα']
    exact smoothCocycleClass_coboundary k _

variable (I M) in
/-- The restriction map from continuous singular cohomology to smooth singular cohomology. -/
def singularToSmoothCohomology (k : ℕ) :
    ssetCohomology (TopCat.toSSet.obj (TopCat.of M)) k →ₗ[ℝ] smoothSingularCohomology I M k :=
  descSurjective (ssetCocycleClass k) (ssetCocycleClass_surjective k)
    ((smoothCocycleClass k).comp (singularToSmoothCocycle I M k))
    (smoothCocycleClass_singularToSmoothCocycle_eq_zero k)

theorem singularToSmoothCohomology_ssetCocycleClass (k : ℕ)
    (α : (ssetCoboundary (TopCat.toSSet.obj (TopCat.of M)) k).ker) :
    singularToSmoothCohomology I M k (ssetCocycleClass k α) =
      smoothCocycleClass k (singularToSmoothCocycle I M k α) := by
  rw [singularToSmoothCohomology, descSurjective_apply, LinearMap.comp_apply]

/-- **Restriction is multiplicative**: it carries the continuous cup product to the smooth one. -/
theorem singularToSmoothCohomology_cup (p q N : ℕ) (hN : p + q = N)
    (x : ssetCohomology (TopCat.toSSet.obj (TopCat.of M)) p)
    (y : ssetCohomology (TopCat.toSSet.obj (TopCat.of M)) q) :
    singularToSmoothCohomology I M N (ssetCohomologyCup _ p q N hN x y) =
      smoothCohomologyCup p q N hN (singularToSmoothCohomology I M p x)
        (singularToSmoothCohomology I M q y) := by
  obtain ⟨α, rfl⟩ := ssetCocycleClass_surjective p x
  obtain ⟨β, rfl⟩ := ssetCocycleClass_surjective q y
  rw [ssetCohomologyCup_ssetCocycleClass, singularToSmoothCohomology_ssetCocycleClass,
    singularToSmoothCohomology_ssetCocycleClass, singularToSmoothCohomology_ssetCocycleClass,
    smoothCohomologyCup_smoothCocycleClass]
  congr 1
  apply Subtype.ext
  rw [cocycleCup_coe, singularToSmoothCocycle_coe, singularToSmoothCocycle_coe,
    singularToSmoothCocycle_coe, ssetCocycleCup_coe, cupTo_singularToSmoothCochain]

/-- Kronecker compatibility at chain level: `⟨f|smooth, c⟩ = ⟨f, c as continuous chain⟩`. -/
theorem kroneckerChain_singularToSmoothCochain (k : ℕ)
    (f : SSetCochain (TopCat.toSSet.obj (TopCat.of M)) k) (c : SmoothChain I M k) :
    kroneckerChain I M k (singularToSmoothCochain I M k f) c =
      ssetKronecker _ k f (smoothToSingularChain k c) := by
  have h : kroneckerChain I M k (singularToSmoothCochain I M k f) =
      (ssetKronecker _ k f).comp (smoothToSingularChain k) := by
    apply Finsupp.lhom_ext
    intro σ a
    rw [kroneckerChain_single, LinearMap.comp_apply, smoothToSingularChain_single, map_smul,
      SmoothSimplex.toSingularChain, ssetKronecker_ι, singularToSmoothCochain_apply,
      smul_eq_mul, one_mul]
  exact LinearMap.congr_fun h c

theorem smoothToSingularChain_mem_ssetCycles (k : ℕ) (z : smoothCycles I M k) :
    smoothToSingularChain k (z : SmoothChain I M k) ∈
      ssetCycles (TopCat.toSSet.obj (TopCat.of M)) k := by
  have h := congrArg (fun φ => φ.hom (z : SmoothChain I M k))
    ((smoothToSingularChainMap (I := I) (M := M)).comm k ((ComplexShape.down ℕ).next k))
  change ((ssetChains (TopCat.toSSet.obj (TopCat.of M))).d k
    ((ComplexShape.down ℕ).next k)).hom (smoothToSingularChain k (z : SmoothChain I M k)) =
      (smoothToSingularChain _) (((smoothChainComplex I M).d k
        ((ComplexShape.down ℕ).next k)).hom (z : SmoothChain I M k)) at h
  change ((ssetChains (TopCat.toSSet.obj (TopCat.of M))).d k
    ((ComplexShape.down ℕ).next k)).hom (smoothToSingularChain k (z : SmoothChain I M k)) = 0
  rw [h]
  have hz : ((smoothChainComplex I M).d k ((ComplexShape.down ℕ).next k)).hom
      (z : SmoothChain I M k) = 0 := z.2
  exact (congrArg (smoothToSingularChain (I := I) (M := M) ((ComplexShape.down ℕ).next k))
    hz).trans (map_zero _)

theorem smoothToSingularHomologyMap_smoothCycleClass (k : ℕ) (z : smoothCycles I M k) :
    smoothToSingularHomologyMap k (smoothCycleClass k z) =
      ssetCycleClass k ⟨smoothToSingularChain k (z : SmoothChain I M k),
        smoothToSingularChain_mem_ssetCycles k z⟩ := by
  apply (ModuleCat.mono_iff_injective
    ((ssetChains (TopCat.toSSet.obj (TopCat.of M))).homologyι k)).mp inferInstance
  rw [ssetCycleClass_homologyι]
  exact smoothToSingularHomologyMap_homologyι k z

/-- **Kronecker compatibility**: `⟨x|smooth, h⟩ = ⟨x, h as continuous class⟩`. -/
theorem kroneckerPairing_singularToSmoothCohomology (k : ℕ)
    (x : ssetCohomology (TopCat.toSSet.obj (TopCat.of M)) k)
    (h : smoothSingularHomology I M k) :
    kroneckerPairing I M k (singularToSmoothCohomology I M k x) h =
      ssetKroneckerPairing _ k x (smoothToSingularHomologyMap k h) := by
  obtain ⟨α, rfl⟩ := ssetCocycleClass_surjective k x
  obtain ⟨z, rfl⟩ := smoothCycleClass_surjective k h
  rw [singularToSmoothCohomology_ssetCocycleClass, kroneckerPairing_apply,
    smoothToSingularHomologyMap_smoothCycleClass, ssetKroneckerPairing_apply,
    singularToSmoothCocycle_coe, kroneckerChain_singularToSmoothCochain]

end Restriction

end IndexTheory.DeRham
