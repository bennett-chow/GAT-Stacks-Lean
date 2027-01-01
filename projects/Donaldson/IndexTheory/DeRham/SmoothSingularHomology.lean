import IndexTheory.DeRham.SmoothSingularCochains

/-! # Smooth singular homology, the Kronecker pairing and universal coefficients

On top of `IndexTheory.DeRham.SmoothSingularCochains` (smooth singular simplices in the sense of
Lee, cochains, coboundary, `smoothSingularCohomology`):

* chains `SmoothChain I M k = SmoothSimplex I M k →₀ ℝ`, the boundary `smoothBoundary`
  (`∂σ = ∑ i, (-1)^i σ.face i`), `∂ ∘ ∂ = 0`, the chain complex `smoothChainComplex`, homology
  `smoothSingularHomology`, cycles `smoothCycles` and cycle classes `smoothCycleClass`;
* the Kronecker evaluation `kroneckerChain` (`⟨f, c⟩ = ∑ σ, c σ * f σ`, i.e. cochains are the dual
  of chains via `Finsupp.llift`), adjointness `⟨δf, c⟩ = ⟨f, ∂c⟩`, and the pairing
  `kroneckerPairing : H^k(M) →ₗ[ℝ] Module.Dual ℝ (H_k(M))`;
* universal coefficients over `ℝ`: `kroneckerPairingEquiv` (the pairing is a linear
  isomorphism); a cocycle vanishing on all cycles is a coboundary
  (`exists_smoothCoboundary_eq_of_forall_cycles`), and a class vanishes iff it pairs to zero
  with every cycle (`smoothCocycleClass_eq_zero_iff_forall_cycles`);
* naturality under smooth maps: `smoothChainMap`, `smoothHomologyMap`, `homCohomologyMap`,
  `kroneckerPairing_smoothCohomologyMap`, and functoriality.
-/

noncomputable section

open Manifold DifferentialGeometry CategoryTheory
open scoped Manifold ContDiff

namespace IndexTheory.DeRham

section Homology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

variable (I M) in
/-- Smooth singular real `k`-chains: finitely supported real combinations of smooth singular
`k`-simplices. -/
abbrev SmoothChain (k : ℕ) :=
  SmoothSimplex I M k →₀ ℝ

/-- The boundary of a single smooth simplex, `∑ i, (-1)^i σ.face i`. -/
def simplexBoundary {k : ℕ} (σ : SmoothSimplex I M (k + 1)) : SmoothChain I M k :=
  ∑ i : Fin (k + 2), (-1 : ℝ) ^ (i : ℕ) • Finsupp.single (σ.face i) 1

/-- The boundary of smooth singular chains. -/
def smoothBoundary (k : ℕ) : SmoothChain I M (k + 1) →ₗ[ℝ] SmoothChain I M k :=
  Finsupp.linearCombination ℝ simplexBoundary

theorem smoothBoundary_single {k : ℕ} (σ : SmoothSimplex I M (k + 1)) (a : ℝ) :
    smoothBoundary k (Finsupp.single σ a) = a • simplexBoundary σ :=
  Finsupp.linearCombination_single ℝ a σ

variable (I M) in
/-- The Kronecker evaluation of cochains on chains, `⟨f, c⟩ = ∑ σ, c σ * f σ`; this is the
identification of cochains with the dual of chains (`Finsupp.llift`). -/
def kroneckerChain (k : ℕ) : SmoothCochain I M k →ₗ[ℝ] SmoothChain I M k →ₗ[ℝ] ℝ :=
  (Finsupp.llift ℝ ℝ ℝ (SmoothSimplex I M k)).toLinearMap

theorem kroneckerChain_apply (k : ℕ) (f : SmoothCochain I M k) (c : SmoothChain I M k) :
    kroneckerChain I M k f c = c.sum fun σ r => r * f σ :=
  rfl

theorem kroneckerChain_single (k : ℕ) (f : SmoothCochain I M k) (σ : SmoothSimplex I M k)
    (a : ℝ) : kroneckerChain I M k f (Finsupp.single σ a) = a * f σ := by
  rw [kroneckerChain_apply, Finsupp.sum_single_index (zero_mul _)]

theorem kroneckerChain_injective (k : ℕ) : Function.Injective (kroneckerChain I M k) :=
  (Finsupp.llift ℝ ℝ ℝ (SmoothSimplex I M k)).injective

theorem kroneckerChain_surjective (k : ℕ) : Function.Surjective (kroneckerChain I M k) :=
  (Finsupp.llift ℝ ℝ ℝ (SmoothSimplex I M k)).surjective

/-- Adjointness of the coboundary and the boundary: `⟨δf, c⟩ = ⟨f, ∂c⟩`. -/
theorem kroneckerChain_smoothCoboundary (k : ℕ) (f : SmoothCochain I M k)
    (c : SmoothChain I M (k + 1)) :
    kroneckerChain I M (k + 1) (smoothCoboundary k f) c =
      kroneckerChain I M k f (smoothBoundary k c) := by
  have h : kroneckerChain I M (k + 1) (smoothCoboundary k f) =
      (kroneckerChain I M k f).comp (smoothBoundary k) := by
    apply Finsupp.lhom_ext
    intro σ a
    rw [LinearMap.comp_apply, smoothBoundary_single, LinearMap.map_smul, kroneckerChain_single,
      smoothCoboundary_apply, simplexBoundary, map_sum (kroneckerChain I M k f), smul_eq_mul]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [LinearMap.map_smul, kroneckerChain_single, smul_eq_mul, one_mul]
  exact congrArg (fun L => L c) h

/-- `∂ ∘ ∂ = 0`, deduced from `δ ∘ δ = 0` by duality. -/
theorem smoothBoundary_smoothBoundary (k : ℕ) (c : SmoothChain I M (k + 2)) :
    smoothBoundary k (smoothBoundary (k + 1) c) = 0 := by
  ext τ
  obtain ⟨g, hg⟩ := kroneckerChain_surjective (I := I) (M := M) k (Finsupp.lapply τ)
  have h1 : kroneckerChain I M k g (smoothBoundary k (smoothBoundary (k + 1) c)) = 0 := by
    rw [← kroneckerChain_smoothCoboundary, ← kroneckerChain_smoothCoboundary,
      smoothCoboundary_smoothCoboundary, map_zero, LinearMap.zero_apply]
  rw [hg, Finsupp.lapply_apply] at h1
  rw [h1, Finsupp.coe_zero, Pi.zero_apply]

theorem smoothBoundary_comp_smoothBoundary (k : ℕ) :
    (smoothBoundary (I := I) (M := M) k).comp (smoothBoundary (k + 1)) = 0 :=
  LinearMap.ext fun c => smoothBoundary_smoothBoundary k c

variable (I M) in
/-- The smooth singular real chain complex of `M`. -/
def smoothChainComplex : ChainComplex (ModuleCat ℝ) ℕ :=
  ChainComplex.of (fun k => ModuleCat.of ℝ (SmoothChain I M k))
    (fun k => ModuleCat.ofHom (smoothBoundary k))
    (fun k => by
      show ModuleCat.ofHom (smoothBoundary (k + 1)) ≫ ModuleCat.ofHom (smoothBoundary k) = 0
      rw [← ModuleCat.ofHom_comp, smoothBoundary_comp_smoothBoundary, ModuleCat.ofHom_zero])

theorem smoothChainComplex_X (k : ℕ) :
    (smoothChainComplex I M).X k = ModuleCat.of ℝ (SmoothChain I M k) :=
  rfl

theorem smoothChainComplex_d (k : ℕ) :
    (smoothChainComplex I M).d (k + 1) k = ModuleCat.ofHom (smoothBoundary k) :=
  ChainComplex.of_d (X := fun k => ModuleCat.of ℝ (SmoothChain I M k))
    (d := fun k => ModuleCat.ofHom (smoothBoundary k)) k

variable (I M) in
/-- Smooth singular real homology of `M` in degree `k`. -/
def smoothSingularHomology (k : ℕ) : ModuleCat ℝ :=
  (smoothChainComplex I M).homology k

variable (I M) in
/-- The smooth singular `k`-cycles: the kernel of the outgoing differential. -/
def smoothCycles (k : ℕ) : Submodule ℝ (SmoothChain I M k) :=
  LinearMap.ker ((smoothChainComplex I M).d k ((ComplexShape.down ℕ).next k)).hom

theorem smoothCycles_zero : smoothCycles I M 0 = ⊤ := by
  refine eq_top_iff.mpr fun c _ => ?_
  change ((smoothChainComplex I M).d 0 ((ComplexShape.down ℕ).next 0)).hom c = 0
  rw [ChainComplex.next_nat_zero, (smoothChainComplex I M).shape 0 0 (by simp)]
  rfl

theorem mem_smoothCycles_succ {k : ℕ} {c : SmoothChain I M (k + 1)} :
    c ∈ smoothCycles I M (k + 1) ↔ smoothBoundary k c = 0 := by
  rw [smoothCycles, ChainComplex.next_nat_succ, smoothChainComplex_d]
  rfl

theorem smoothBoundary_mem_smoothCycles (k : ℕ) (c : SmoothChain I M (k + 1)) :
    smoothBoundary k c ∈ smoothCycles I M k := by
  have h := congrArg (fun φ => φ.hom c)
    ((smoothChainComplex I M).d_comp_d (k + 1) k ((ComplexShape.down ℕ).next k))
  rw [smoothChainComplex_d] at h
  exact h

/-- The homology class of a smooth singular cycle. -/
def smoothCycleClass (k : ℕ) : smoothCycles I M k →ₗ[ℝ] smoothSingularHomology I M k := by
  let C := smoothChainComplex I M
  let incl : ModuleCat.of ℝ (smoothCycles I M k) ⟶ C.X k :=
    ModuleCat.ofHom (smoothCycles I M k).subtype
  have hi : incl ≫ C.d k ((ComplexShape.down ℕ).next k) = 0 := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro α
    exact α.property
  exact ((C.liftCycles incl _ rfl hi) ≫ C.homologyπ k).hom

theorem smoothCycleClass_homologyι (k : ℕ) (α : smoothCycles I M k) :
    (smoothChainComplex I M).homologyι k (smoothCycleClass k α) =
      (smoothChainComplex I M).pOpcycles k (α : SmoothChain I M k) := by
  let C := smoothChainComplex I M
  let incl : ModuleCat.of ℝ (smoothCycles I M k) ⟶ C.X k :=
    ModuleCat.ofHom (smoothCycles I M k).subtype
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

/-- Every smooth singular homology class is the class of a cycle. -/
theorem smoothCycleClass_surjective (k : ℕ) :
    Function.Surjective (smoothCycleClass (I := I) (M := M) k) := by
  let C := smoothChainComplex I M
  intro η
  obtain ⟨z, hz⟩ := (ModuleCat.epi_iff_surjective (C.homologyπ k)).mp inferInstance η
  have hd : C.iCycles k z ∈ smoothCycles I M k := by
    have h := congrArg (fun f => f z) (C.iCycles_d k ((ComplexShape.down ℕ).next k))
    exact h
  refine ⟨⟨C.iCycles k z, hd⟩, ?_⟩
  apply (ModuleCat.mono_iff_injective (C.homologyι k)).mp inferInstance
  rw [smoothCycleClass_homologyι, ← hz]
  exact (congrArg (fun f => f z) (C.homology_π_ι k)).symm

/-- Two cycles have the same homology class exactly when they differ by a boundary. -/
theorem smoothCycleClass_eq_iff (k : ℕ) (z w : smoothCycles I M k) :
    smoothCycleClass k z = smoothCycleClass k w ↔
      (z : SmoothChain I M k) - w ∈ LinearMap.range (smoothBoundary (I := I) (M := M) k) := by
  let C := smoothChainComplex I M
  have hinj : Function.Injective (C.homologyι k) :=
    (ModuleCat.mono_iff_injective _).mp inferInstance
  refine hinj.eq_iff.symm.trans ?_
  rw [smoothCycleClass_homologyι, smoothCycleClass_homologyι]
  change (C.sc k).pOpcycles (z : SmoothChain I M k) =
    (C.sc k).pOpcycles (w : SmoothChain I M k) ↔ _
  refine (ShortComplex.moduleCat_pOpcycles_eq_iff (C.sc k) _ _).trans ?_
  change (z : SmoothChain I M k) - w ∈ (C.d ((ComplexShape.down ℕ).prev k) k).hom.range ↔ _
  rw [ChainComplex.prev, smoothChainComplex_d]
  rfl

theorem smoothCycleClass_eq_zero_iff (k : ℕ) (z : smoothCycles I M k) :
    smoothCycleClass k z = 0 ↔
      (z : SmoothChain I M k) ∈ LinearMap.range (smoothBoundary (I := I) (M := M) k) := by
  rw [← map_zero (smoothCycleClass (I := I) (M := M) k), smoothCycleClass_eq_iff]
  simp

/-! ### The Kronecker pairing -/

/-- Descent of a linear map along a surjective linear map whose kernel it kills. -/
def descSurjective {A B C : Type*} [AddCommGroup A] [Module ℝ A] [AddCommGroup B] [Module ℝ B]
    [AddCommGroup C] [Module ℝ C] (q : A →ₗ[ℝ] B) (hq : Function.Surjective q)
    (f : A →ₗ[ℝ] C) (h : ∀ a, q a = 0 → f a = 0) : B →ₗ[ℝ] C :=
  ((LinearMap.ker q).liftQ f fun a ha =>
    LinearMap.mem_ker.mpr (h a (LinearMap.mem_ker.mp ha))).comp
      (q.quotKerEquivOfSurjective hq).symm.toLinearMap

theorem descSurjective_apply {A B C : Type*} [AddCommGroup A] [Module ℝ A] [AddCommGroup B]
    [Module ℝ B] [AddCommGroup C] [Module ℝ C] (q : A →ₗ[ℝ] B) (hq : Function.Surjective q)
    (f : A →ₗ[ℝ] C) (h : ∀ a, q a = 0 → f a = 0) (a : A) :
    descSurjective q hq f h (q a) = f a := by
  have h1 : (q.quotKerEquivOfSurjective hq).symm (q a) = Submodule.Quotient.mk a := by
    rw [LinearEquiv.symm_apply_eq, LinearMap.quotKerEquivOfSurjective_apply_mk]
  rw [descSurjective, LinearMap.comp_apply, LinearEquiv.coe_coe, h1, Submodule.liftQ_apply]

theorem smoothCocycleClass_homologyι' (k : ℕ)
    (α : (smoothCoboundary (I := I) (M := M) k).ker) :
    (smoothCochainComplex I M).homologyι k (smoothCocycleClass k α) =
      (smoothCochainComplex I M).pOpcycles k (α : SmoothCochain I M k) := by
  let C := smoothCochainComplex I M
  let incl : ModuleCat.of ℝ (smoothCoboundary (I := I) (M := M) k).ker ⟶ C.X k :=
    ModuleCat.ofHom (smoothCoboundary k).ker.subtype
  have hi : incl ≫ C.d k (k + 1) = 0 := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro β
    change C.d k (k + 1) (β : SmoothCochain I M k) = 0
    rw [smoothCochainComplex_d]
    exact β.property
  have h : (C.liftCycles incl (k + 1) (by simp) hi) ≫
      C.homologyπ k ≫ C.homologyι k = incl ≫ C.pOpcycles k := by
    rw [HomologicalComplex.homology_π_ι, ← Category.assoc,
      HomologicalComplex.liftCycles_i]
  exact congrArg (fun f => f α) h

/-- In degree `0` a cocycle is determined by its cohomology class. -/
theorem homCocycleClass_zero_injective :
    Function.Injective (smoothCocycleClass (I := I) (M := M) 0) := by
  intro α β hαβ
  let C := smoothCochainComplex I M
  have h := congrArg (C.homologyι 0) hαβ
  rw [smoothCocycleClass_homologyι', smoothCocycleClass_homologyι'] at h
  change (C.sc 0).pOpcycles (α : SmoothCochain I M 0) =
    (C.sc 0).pOpcycles (β : SmoothCochain I M 0) at h
  have h' : (α : SmoothCochain I M 0) - β ∈
      (C.d ((ComplexShape.up ℕ).prev 0) 0).hom.range :=
    (ShortComplex.moduleCat_pOpcycles_eq_iff (C.sc 0) _ _).mp h
  rw [CochainComplex.prev_nat_zero, C.shape 0 0 (by simp), ModuleCat.hom_zero,
    LinearMap.range_zero] at h'
  exact Subtype.ext (sub_eq_zero.mp ((Submodule.mem_bot ℝ).mp h'))

theorem kroneckerChain_smoothCoboundary_of_mem_smoothCycles (k : ℕ) (g : SmoothCochain I M k)
    {z : SmoothChain I M (k + 1)} (hz : z ∈ smoothCycles I M (k + 1)) :
    kroneckerChain I M (k + 1) (smoothCoboundary k g) z = 0 := by
  rw [kroneckerChain_smoothCoboundary, mem_smoothCycles_succ.mp hz, map_zero]

theorem kroneckerChain_smoothBoundary_of_cocycle (k : ℕ) {f : SmoothCochain I M k}
    (hf : smoothCoboundary k f = 0) (b : SmoothChain I M (k + 1)) :
    kroneckerChain I M k f (smoothBoundary k b) = 0 := by
  rw [← kroneckerChain_smoothCoboundary, hf, map_zero, LinearMap.zero_apply]

/-- A cocycle whose class vanishes pairs to zero with every cycle. -/
theorem kroneckerChain_eq_zero_of_smoothCocycleClass_eq_zero (k : ℕ)
    (f : (smoothCoboundary (I := I) (M := M) k).ker) (hf : smoothCocycleClass k f = 0)
    {z : SmoothChain I M k} (hz : z ∈ smoothCycles I M k) :
    kroneckerChain I M k f z = 0 := by
  cases k with
  | zero =>
    have h0 : f = 0 := homCocycleClass_zero_injective (hf.trans (map_zero _).symm)
    rw [h0, ZeroMemClass.coe_zero, map_zero, LinearMap.zero_apply]
  | succ k =>
    obtain ⟨g, hg⟩ := (smoothCocycleClass_eq_iff k f 0).mp (hf.trans (map_zero _).symm)
    have h1 : (f : SmoothCochain I M (k + 1)) = smoothCoboundary k g := by
      rw [hg, ZeroMemClass.coe_zero, sub_zero]
    rw [h1]
    exact kroneckerChain_smoothCoboundary_of_mem_smoothCycles k g hz

/-- The Kronecker evaluation of cocycles on cycles. -/
def kroneckerCocycle (k : ℕ) :
    (smoothCoboundary (I := I) (M := M) k).ker →ₗ[ℝ] smoothCycles I M k →ₗ[ℝ] ℝ :=
  ((kroneckerChain I M k).comp (smoothCoboundary k).ker.subtype).compl₂
    (smoothCycles I M k).subtype

theorem kroneckerCocycle_apply (k : ℕ) (f : (smoothCoboundary (I := I) (M := M) k).ker)
    (z : smoothCycles I M k) : kroneckerCocycle k f z = kroneckerChain I M k f z :=
  rfl

theorem kroneckerCocycle_eq_zero_of_smoothCycleClass_eq_zero (k : ℕ)
    (f : (smoothCoboundary (I := I) (M := M) k).ker) (z : smoothCycles I M k)
    (hz : smoothCycleClass k z = 0) : kroneckerCocycle k f z = 0 := by
  obtain ⟨b, hb⟩ := (smoothCycleClass_eq_zero_iff k z).mp hz
  rw [kroneckerCocycle_apply, ← hb]
  exact kroneckerChain_smoothBoundary_of_cocycle k (LinearMap.mem_ker.mp f.2) b

/-- The functional on homology defined by a cocycle. -/
def kroneckerHomology (k : ℕ) (f : (smoothCoboundary (I := I) (M := M) k).ker) :
    Module.Dual ℝ (smoothSingularHomology I M k) :=
  descSurjective (A := smoothCycles I M k) (B := smoothSingularHomology I M k) (C := ℝ)
    (smoothCycleClass k) (smoothCycleClass_surjective k) (kroneckerCocycle k f)
    (kroneckerCocycle_eq_zero_of_smoothCycleClass_eq_zero k f)

theorem kroneckerHomology_apply (k : ℕ) (f : (smoothCoboundary (I := I) (M := M) k).ker)
    (z : smoothCycles I M k) :
    kroneckerHomology k f (smoothCycleClass k z) = kroneckerChain I M k f z := by
  rw [kroneckerHomology, descSurjective_apply, kroneckerCocycle_apply]

/-- `kroneckerHomology` as a linear map in the cocycle. -/
def kroneckerHomologyLinear (k : ℕ) :
    (smoothCoboundary (I := I) (M := M) k).ker →ₗ[ℝ]
      Module.Dual ℝ (smoothSingularHomology I M k) where
  toFun := kroneckerHomology k
  map_add' f g := by
    refine LinearMap.ext fun h => ?_
    obtain ⟨z, rfl⟩ := smoothCycleClass_surjective k h
    rw [LinearMap.add_apply, kroneckerHomology_apply, kroneckerHomology_apply,
      kroneckerHomology_apply, Submodule.coe_add, map_add, LinearMap.add_apply]
  map_smul' c f := by
    refine LinearMap.ext fun h => ?_
    obtain ⟨z, rfl⟩ := smoothCycleClass_surjective k h
    rw [LinearMap.smul_apply, kroneckerHomology_apply, kroneckerHomology_apply,
      Submodule.coe_smul, map_smul, LinearMap.smul_apply, RingHom.id_apply]

theorem kroneckerHomologyLinear_eq_zero_of_smoothCocycleClass_eq_zero (k : ℕ)
    (f : (smoothCoboundary (I := I) (M := M) k).ker) (hf : smoothCocycleClass k f = 0) :
    kroneckerHomologyLinear k f = 0 := by
  refine LinearMap.ext fun h => ?_
  obtain ⟨z, rfl⟩ := smoothCycleClass_surjective k h
  rw [LinearMap.zero_apply]
  exact (kroneckerHomology_apply k f z).trans
    (kroneckerChain_eq_zero_of_smoothCocycleClass_eq_zero k f hf z.2)

variable (I M) in
/-- **The Kronecker pairing** `H^k(M) → (H_k(M))^*` of smooth singular cohomology and homology,
`⟨[f], [z]⟩ = ∑ σ, z σ * f σ`. -/
def kroneckerPairing (k : ℕ) :
    smoothSingularCohomology I M k →ₗ[ℝ] Module.Dual ℝ (smoothSingularHomology I M k) :=
  descSurjective (A := (smoothCoboundary (I := I) (M := M) k).ker)
    (B := smoothSingularCohomology I M k) (C := Module.Dual ℝ (smoothSingularHomology I M k))
    (smoothCocycleClass k) (smoothCocycleClass_surjective k)
    (kroneckerHomologyLinear k) (kroneckerHomologyLinear_eq_zero_of_smoothCocycleClass_eq_zero k)

theorem kroneckerPairing_apply (k : ℕ) (f : (smoothCoboundary (I := I) (M := M) k).ker)
    (z : smoothCycles I M k) :
    kroneckerPairing I M k (smoothCocycleClass k f) (smoothCycleClass k z) =
      kroneckerChain I M k f z := by
  rw [kroneckerPairing, descSurjective_apply]
  exact kroneckerHomology_apply k f z

/-! ### Universal coefficients over `ℝ` -/

/-- A cochain of positive degree vanishing on every cycle is a coboundary. -/
theorem exists_smoothCoboundary_eq_of_forall_cycles (k : ℕ) (f : SmoothCochain I M (k + 1))
    (hf : ∀ z ∈ smoothCycles I M (k + 1), kroneckerChain I M (k + 1) f z = 0) :
    ∃ g : SmoothCochain I M k, smoothCoboundary k g = f := by
  have hker : LinearMap.ker (smoothBoundary (I := I) (M := M) k) ≤
      LinearMap.ker (kroneckerChain I M (k + 1) f) := fun c hc =>
    LinearMap.mem_ker.mpr (hf c (mem_smoothCycles_succ.mpr (LinearMap.mem_ker.mp hc)))
  let L' : LinearMap.range (smoothBoundary (I := I) (M := M) k) →ₗ[ℝ] ℝ :=
    ((LinearMap.ker (smoothBoundary k)).liftQ (kroneckerChain I M (k + 1) f) hker).comp
      (smoothBoundary k).quotKerEquivRange.symm.toLinearMap
  obtain ⟨G, hG⟩ := LinearMap.exists_extend L'
  obtain ⟨g, rfl⟩ := kroneckerChain_surjective (I := I) (M := M) k G
  refine ⟨g, kroneckerChain_injective (k + 1) (LinearMap.ext fun c => ?_)⟩
  rw [kroneckerChain_smoothCoboundary]
  have h1 := LinearMap.congr_fun hG ⟨smoothBoundary k c, LinearMap.mem_range_self _ c⟩
  rw [LinearMap.comp_apply] at h1
  refine h1.trans ?_
  simp only [L', LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearMap.quotKerEquivRange_symm_apply_image, Submodule.mkQ_apply, Submodule.liftQ_apply]

/-- A cochain of degree `0` vanishing on every cycle is zero. -/
theorem eq_zero_of_forall_cycles_zero (f : SmoothCochain I M 0)
    (hf : ∀ z ∈ smoothCycles I M 0, kroneckerChain I M 0 f z = 0) : f = 0 :=
  kroneckerChain_injective 0 (LinearMap.ext fun z => by
    rw [hf z (by rw [smoothCycles_zero]; exact Submodule.mem_top), map_zero,
      LinearMap.zero_apply])

/-- A cohomology class of a cocycle vanishes exactly when the cocycle pairs to zero with every
cycle. -/
theorem smoothCocycleClass_eq_zero_iff_forall_cycles (k : ℕ)
    (f : (smoothCoboundary (I := I) (M := M) k).ker) :
    smoothCocycleClass k f = 0 ↔ ∀ z ∈ smoothCycles I M k, kroneckerChain I M k f z = 0 := by
  refine ⟨fun hf z hz => kroneckerChain_eq_zero_of_smoothCocycleClass_eq_zero k f hf hz,
    fun hf => ?_⟩
  cases k with
  | zero =>
    have hf0 : f = 0 := Subtype.ext (eq_zero_of_forall_cycles_zero _ hf)
    rw [hf0, map_zero]
  | succ k =>
    obtain ⟨g, hg⟩ := exists_smoothCoboundary_eq_of_forall_cycles (I := I) (M := M) k
      (f : SmoothCochain I M (k + 1)) hf
    have h1 : f = ⟨smoothCoboundary k g,
        LinearMap.mem_ker.2 (smoothCoboundary_smoothCoboundary k g)⟩ := Subtype.ext hg.symm
    rw [h1]
    exact smoothCocycleClass_coboundary k g

theorem kroneckerPairing_injective (k : ℕ) :
    Function.Injective (kroneckerPairing I M k) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro x hx
  obtain ⟨f, rfl⟩ := smoothCocycleClass_surjective k x
  refine (smoothCocycleClass_eq_zero_iff_forall_cycles k f).mpr fun z hz => ?_
  have h1 := LinearMap.congr_fun hx (smoothCycleClass k ⟨z, hz⟩)
  rw [kroneckerPairing_apply, LinearMap.zero_apply] at h1
  exact h1

theorem kroneckerPairing_surjective (k : ℕ) :
    Function.Surjective (kroneckerPairing I M k) := by
  intro φ
  obtain ⟨G, hG⟩ := LinearMap.exists_extend (φ.comp (smoothCycleClass (I := I) (M := M) k))
  obtain ⟨f, rfl⟩ := kroneckerChain_surjective (I := I) (M := M) k G
  have hf : smoothCoboundary k f = 0 := by
    refine kroneckerChain_injective (k + 1) (LinearMap.ext fun c => ?_)
    rw [kroneckerChain_smoothCoboundary, map_zero, LinearMap.zero_apply]
    have h1 := LinearMap.congr_fun hG ⟨smoothBoundary k c, smoothBoundary_mem_smoothCycles k c⟩
    rw [LinearMap.comp_apply, LinearMap.comp_apply] at h1
    have h2 : smoothCycleClass k ⟨smoothBoundary k c, smoothBoundary_mem_smoothCycles k c⟩ = 0 :=
      (smoothCycleClass_eq_zero_iff k _).mpr (LinearMap.mem_range_self _ c)
    rw [h2, map_zero] at h1
    exact h1
  refine ⟨smoothCocycleClass k ⟨f, LinearMap.mem_ker.mpr hf⟩, LinearMap.ext fun h => ?_⟩
  obtain ⟨z, rfl⟩ := smoothCycleClass_surjective k h
  rw [kroneckerPairing_apply]
  exact LinearMap.congr_fun hG z

variable (I M) in
/-- **Universal coefficients over `ℝ`**: smooth singular cohomology is the dual of smooth
singular homology, via the Kronecker pairing. -/
def kroneckerPairingEquiv (k : ℕ) :
    smoothSingularCohomology I M k ≃ₗ[ℝ] Module.Dual ℝ (smoothSingularHomology I M k) :=
  LinearEquiv.ofBijective (kroneckerPairing I M k)
    ⟨kroneckerPairing_injective k, kroneckerPairing_surjective k⟩

/-- A cohomology class vanishes exactly when it pairs to zero with every homology class. -/
theorem eq_zero_iff_kroneckerPairing_eq_zero (k : ℕ) (x : smoothSingularCohomology I M k) :
    x = 0 ↔ ∀ h : smoothSingularHomology I M k, kroneckerPairing I M k x h = 0 := by
  refine ⟨fun hx h => by rw [hx, map_zero, LinearMap.zero_apply], fun hx => ?_⟩
  exact kroneckerPairing_injective k ((LinearMap.ext hx).trans (map_zero _).symm)

/-! ### Naturality under smooth maps -/

section Naturality

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]

/-- Pushforward of smooth singular chains along a smooth map. -/
def smoothChainMap (f : M → N) (hf : ContMDiff I J ∞ f) (k : ℕ) :
    SmoothChain I M k →ₗ[ℝ] SmoothChain J N k :=
  Finsupp.lmapDomain ℝ ℝ fun σ => σ.pushforward f hf

theorem smoothChainMap_single (f : M → N) (hf : ContMDiff I J ∞ f) (k : ℕ)
    (σ : SmoothSimplex I M k) (a : ℝ) :
    smoothChainMap f hf k (Finsupp.single σ a) = Finsupp.single (σ.pushforward f hf) a :=
  Finsupp.mapDomain_single

theorem smoothBoundary_smoothChainMap (f : M → N) (hf : ContMDiff I J ∞ f) (k : ℕ)
    (c : SmoothChain I M (k + 1)) :
    smoothBoundary k (smoothChainMap f hf (k + 1) c) =
      smoothChainMap f hf k (smoothBoundary k c) := by
  have h : (smoothBoundary k).comp (smoothChainMap f hf (k + 1)) =
      (smoothChainMap f hf k).comp (smoothBoundary k) := by
    apply Finsupp.lhom_ext
    intro σ a
    rw [LinearMap.comp_apply, LinearMap.comp_apply, smoothChainMap_single, smoothBoundary_single,
      smoothBoundary_single, LinearMap.map_smul, simplexBoundary, simplexBoundary,
      map_sum (smoothChainMap f hf k)]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [LinearMap.map_smul, smoothChainMap_single, SmoothSimplex.pushforward_face]
  exact LinearMap.congr_fun h c

theorem smoothChainMap_mem_smoothCycles (f : M → N) (hf : ContMDiff I J ∞ f) {k : ℕ}
    {z : SmoothChain I M k} (hz : z ∈ smoothCycles I M k) :
    smoothChainMap f hf k z ∈ smoothCycles J N k := by
  cases k with
  | zero =>
    rw [smoothCycles_zero]
    exact Submodule.mem_top
  | succ k =>
    rw [mem_smoothCycles_succ] at hz ⊢
    rw [smoothBoundary_smoothChainMap, hz, map_zero]

/-- Pushforward of smooth singular cycles. -/
def smoothCyclesMap (f : M → N) (hf : ContMDiff I J ∞ f) (k : ℕ) :
    smoothCycles I M k →ₗ[ℝ] smoothCycles J N k :=
  (smoothChainMap f hf k).restrict fun _ hz => smoothChainMap_mem_smoothCycles f hf hz

theorem smoothCyclesMap_coe (f : M → N) (hf : ContMDiff I J ∞ f) (k : ℕ)
    (z : smoothCycles I M k) :
    (smoothCyclesMap f hf k z : SmoothChain J N k) = smoothChainMap f hf k z :=
  rfl

theorem smoothCycleClass_smoothCyclesMap_eq_zero (f : M → N) (hf : ContMDiff I J ∞ f) (k : ℕ)
    (z : smoothCycles I M k) (hz : smoothCycleClass k z = 0) :
    smoothCycleClass k (smoothCyclesMap f hf k z) = 0 := by
  obtain ⟨b, hb⟩ := (smoothCycleClass_eq_zero_iff k z).mp hz
  rw [smoothCycleClass_eq_zero_iff, smoothCyclesMap_coe]
  exact ⟨smoothChainMap f hf (k + 1) b, by rw [smoothBoundary_smoothChainMap, hb]⟩

/-- The map induced on smooth singular homology by a smooth map. -/
def smoothHomologyMap (f : M → N) (hf : ContMDiff I J ∞ f) (k : ℕ) :
    smoothSingularHomology I M k →ₗ[ℝ] smoothSingularHomology J N k :=
  descSurjective (A := smoothCycles I M k) (B := smoothSingularHomology I M k)
    (C := smoothSingularHomology J N k) (smoothCycleClass k) (smoothCycleClass_surjective k)
    ((smoothCycleClass k).comp (smoothCyclesMap f hf k))
    (smoothCycleClass_smoothCyclesMap_eq_zero f hf k)

theorem smoothHomologyMap_smoothCycleClass (f : M → N) (hf : ContMDiff I J ∞ f) (k : ℕ)
    (z : smoothCycles I M k) :
    smoothHomologyMap f hf k (smoothCycleClass k z) =
      smoothCycleClass k (smoothCyclesMap f hf k z) := by
  rw [smoothHomologyMap, descSurjective_apply, LinearMap.comp_apply]

/-- Pullback of smooth singular cochains along a smooth map. -/
def homCochainPullback (f : M → N) (hf : ContMDiff I J ∞ f) (k : ℕ) :
    SmoothCochain J N k →ₗ[ℝ] SmoothCochain I M k :=
  LinearMap.funLeft ℝ ℝ fun σ => σ.pushforward f hf

theorem homCochainPullback_apply (f : M → N) (hf : ContMDiff I J ∞ f) (k : ℕ)
    (g : SmoothCochain J N k) (σ : SmoothSimplex I M k) :
    homCochainPullback f hf k g σ = g (σ.pushforward f hf) :=
  rfl

/-- Naturality of the Kronecker evaluation: `⟨f^* g, c⟩ = ⟨g, f_* c⟩`. -/
theorem kroneckerChain_smoothCochainPullback (f : M → N) (hf : ContMDiff I J ∞ f) (k : ℕ)
    (g : SmoothCochain J N k) (c : SmoothChain I M k) :
    kroneckerChain I M k (homCochainPullback f hf k g) c =
      kroneckerChain J N k g (smoothChainMap f hf k c) := by
  have h : kroneckerChain I M k (homCochainPullback f hf k g) =
      (kroneckerChain J N k g).comp (smoothChainMap f hf k) := by
    apply Finsupp.lhom_ext
    intro σ a
    rw [LinearMap.comp_apply, smoothChainMap_single, kroneckerChain_single, kroneckerChain_single,
      homCochainPullback_apply]
  exact LinearMap.congr_fun h c

theorem smoothCoboundary_homCochainPullback (f : M → N) (hf : ContMDiff I J ∞ f) (k : ℕ)
    (g : SmoothCochain J N k) :
    smoothCoboundary k (homCochainPullback f hf k g) =
      homCochainPullback f hf (k + 1) (smoothCoboundary k g) := by
  funext σ
  rw [smoothCoboundary_apply, homCochainPullback_apply, smoothCoboundary_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [homCochainPullback_apply, SmoothSimplex.pushforward_face]

/-- Pullback of smooth singular cocycles. -/
def smoothCocyclesPullback (f : M → N) (hf : ContMDiff I J ∞ f) (k : ℕ) :
    (smoothCoboundary (I := J) (M := N) k).ker →ₗ[ℝ]
      (smoothCoboundary (I := I) (M := M) k).ker :=
  (homCochainPullback f hf k).restrict fun g hg => by
    rw [LinearMap.mem_ker, smoothCoboundary_homCochainPullback, LinearMap.mem_ker.mp hg,
      map_zero]

theorem smoothCocycleClass_smoothCocyclesPullback_eq_zero (f : M → N)
    (hf : ContMDiff I J ∞ f) (k : ℕ) (g : (smoothCoboundary (I := J) (M := N) k).ker)
    (hg : smoothCocycleClass k g = 0) :
    smoothCocycleClass k (smoothCocyclesPullback f hf k g) = 0 := by
  rw [smoothCocycleClass_eq_zero_iff_forall_cycles] at hg ⊢
  intro z hz
  exact (kroneckerChain_smoothCochainPullback f hf k g z).trans
    (hg _ (smoothChainMap_mem_smoothCycles f hf hz))

/-- The map induced on smooth singular cohomology by a smooth map. -/
def homCohomologyMap (f : M → N) (hf : ContMDiff I J ∞ f) (k : ℕ) :
    smoothSingularCohomology J N k →ₗ[ℝ] smoothSingularCohomology I M k :=
  descSurjective (A := (smoothCoboundary (I := J) (M := N) k).ker)
    (B := smoothSingularCohomology J N k) (C := smoothSingularCohomology I M k)
    (smoothCocycleClass k) (smoothCocycleClass_surjective k)
    ((smoothCocycleClass k).comp (smoothCocyclesPullback f hf k))
    (smoothCocycleClass_smoothCocyclesPullback_eq_zero f hf k)

theorem homCohomologyMap_smoothCocycleClass (f : M → N) (hf : ContMDiff I J ∞ f) (k : ℕ)
    (g : (smoothCoboundary (I := J) (M := N) k).ker) :
    homCohomologyMap f hf k (smoothCocycleClass k g) =
      smoothCocycleClass k (smoothCocyclesPullback f hf k g) := by
  rw [homCohomologyMap, descSurjective_apply, LinearMap.comp_apply]

/-- **Naturality of the Kronecker pairing**: `⟨f^* x, h⟩ = ⟨x, f_* h⟩`. -/
theorem kroneckerPairing_smoothCohomologyMap (f : M → N) (hf : ContMDiff I J ∞ f) (k : ℕ)
    (x : smoothSingularCohomology J N k) (h : smoothSingularHomology I M k) :
    kroneckerPairing I M k (homCohomologyMap f hf k x) h =
      kroneckerPairing J N k x (smoothHomologyMap f hf k h) := by
  obtain ⟨g, rfl⟩ := smoothCocycleClass_surjective k x
  obtain ⟨z, rfl⟩ := smoothCycleClass_surjective k h
  rw [homCohomologyMap_smoothCocycleClass, smoothHomologyMap_smoothCycleClass,
    kroneckerPairing_apply, kroneckerPairing_apply]
  exact kroneckerChain_smoothCochainPullback f hf k g z

theorem smoothChainMap_id (k : ℕ) (c : SmoothChain I M k) :
    smoothChainMap (id : M → M) contMDiff_id k c = c := by
  have h : smoothChainMap (I := I) (J := I) (id : M → M) contMDiff_id k = LinearMap.id := by
    apply Finsupp.lhom_ext
    intro σ a
    rw [smoothChainMap_single, SmoothSimplex.pushforward_id, LinearMap.id_apply]
  exact LinearMap.congr_fun h c

theorem smoothHomologyMap_id (k : ℕ) (h : smoothSingularHomology I M k) :
    smoothHomologyMap (id : M → M) contMDiff_id k h = h := by
  obtain ⟨z, rfl⟩ := smoothCycleClass_surjective k h
  rw [smoothHomologyMap_smoothCycleClass]
  congr 1
  exact Subtype.ext (smoothChainMap_id (I := I) (M := M) k (z : SmoothChain I M k))

theorem homCohomologyMap_id (k : ℕ) (x : smoothSingularCohomology I M k) :
    homCohomologyMap (id : M → M) contMDiff_id k x = x := by
  obtain ⟨g, rfl⟩ := smoothCocycleClass_surjective k x
  rw [homCohomologyMap_smoothCocycleClass]
  congr 1

section Comp

variable {E'' : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E'']
  {H'' : Type*} [TopologicalSpace H''] {K : ModelWithCorners ℝ E'' H''}
  {P : Type*} [TopologicalSpace P] [ChartedSpace H'' P]

theorem pushforward_pushforward (f : M → N) (hf : ContMDiff I J ∞ f) (g : N → P)
    (hg : ContMDiff J K ∞ g) {k : ℕ} (σ : SmoothSimplex I M k) :
    (σ.pushforward f hf).pushforward g hg = σ.pushforward (g ∘ f) (hg.comp hf) :=
  SmoothSimplex.ext fun x => by
    rw [SmoothSimplex.pushforward_apply, SmoothSimplex.pushforward_apply,
      SmoothSimplex.pushforward_apply]
    rfl

theorem smoothChainMap_comp (f : M → N) (hf : ContMDiff I J ∞ f) (g : N → P)
    (hg : ContMDiff J K ∞ g) (k : ℕ) (c : SmoothChain I M k) :
    smoothChainMap g hg k (smoothChainMap f hf k c) =
      smoothChainMap (g ∘ f) (hg.comp hf) k c := by
  have h : (smoothChainMap g hg k).comp (smoothChainMap f hf k) =
      smoothChainMap (g ∘ f) (hg.comp hf) k := by
    apply Finsupp.lhom_ext
    intro σ a
    rw [LinearMap.comp_apply, smoothChainMap_single, smoothChainMap_single,
      smoothChainMap_single, pushforward_pushforward]
  exact LinearMap.congr_fun h c

/-- Functoriality of smooth singular homology. -/
theorem smoothHomologyMap_comp (f : M → N) (hf : ContMDiff I J ∞ f) (g : N → P)
    (hg : ContMDiff J K ∞ g) (k : ℕ) (h : smoothSingularHomology I M k) :
    smoothHomologyMap g hg k (smoothHomologyMap f hf k h) =
      smoothHomologyMap (g ∘ f) (hg.comp hf) k h := by
  obtain ⟨z, rfl⟩ := smoothCycleClass_surjective k h
  rw [smoothHomologyMap_smoothCycleClass, smoothHomologyMap_smoothCycleClass,
    smoothHomologyMap_smoothCycleClass]
  congr 1
  exact Subtype.ext (smoothChainMap_comp f hf g hg k z)

/-- Functoriality of smooth singular cohomology. -/
theorem homCohomologyMap_comp (f : M → N) (hf : ContMDiff I J ∞ f) (g : N → P)
    (hg : ContMDiff J K ∞ g) (k : ℕ) (x : smoothSingularCohomology K P k) :
    homCohomologyMap f hf k (homCohomologyMap g hg k x) =
      homCohomologyMap (g ∘ f) (hg.comp hf) k x := by
  obtain ⟨γ, rfl⟩ := smoothCocycleClass_surjective k x
  rw [homCohomologyMap_smoothCocycleClass, homCohomologyMap_smoothCocycleClass,
    homCohomologyMap_smoothCocycleClass]
  congr 1

end Comp

end Naturality

end Homology

end IndexTheory.DeRham
