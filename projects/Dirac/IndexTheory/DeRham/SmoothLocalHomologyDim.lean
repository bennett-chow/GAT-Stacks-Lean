import IndexTheory.DeRham.DeRhamMayerVietorisStep
import IndexTheory.DeRham.SmoothSingularDisjointUnion
import IndexTheory.DeRham.SmoothSingularHomotopy
import IndexTheory.DeRham.SmoothSingularHomology
import IndexTheory.DeRham.SmoothRelativeHomology

/-! # The local smooth singular homology of a finite-dimensional space

For a real normed space `E` of dimension `n = m + 1 ≥ 1` (model `𝓘(ℝ, E)`), the relative smooth
singular homology `H_k(E, E ∖ 0)` (real coefficients) is one-dimensional for `k = n` and zero
otherwise (`relHomology_puncturedSpace`, `relHomologyPuncturedEquiv`).

Route:
* the smooth singular cohomology of the punctured spaces `ℝ^{m+1} ∖ 0` (the spheres `S^m`),
  `cohomology_puncturedOpens`, by induction on `m` with the Mayer–Vietoris sequence for the cover
  of `ℝ^{m+2} ∖ 0` by the two star-shaped slit half-spaces `upperSlit`, `lowerSlit`, whose
  intersection deformation retracts onto `ℝ^{m+1} ∖ 0` (`slitInterCohomologyEquiv`); degrees `0`
  and `1` are handled with the constant class `oneClass` (`finrank_mv_zero_one`), and the base
  case `ℝ ∖ 0` is the disjoint union of two half-lines;
* transport to `E ∖ 0` along a linear isomorphism `E ≃ ℝ^{m+1}` (`cohomology_puncturedSpace`),
  and from cohomology to homology by the universal coefficient isomorphism
  `kroneckerPairingEquiv` (`homology_puncturedSpace`, `homology_space`);
* the long exact sequence of the open pair `(E, E ∖ 0)` from `SmoothRelativeHomology`, with
  `H₀(E, E ∖ 0) = 0` obtained from `H⁰(E, E ∖ 0) = 0` by the relative universal coefficient
  isomorphism.
-/

noncomputable section

open Set Function TopologicalSpace CategoryTheory
open scoped Manifold ContDiff

namespace IndexTheory.DeRham

/-! ### Punctured spaces and slit half-spaces -/

/-- The punctured space `ℝ^n ∖ {0}`. -/
def puncturedOpens (n : ℕ) : Opens (Fin n → ℝ) :=
  ⟨{0}ᶜ, isClosed_singleton.isOpen_compl⟩

theorem mem_puncturedOpens {n : ℕ} {x : Fin n → ℝ} : x ∈ puncturedOpens n ↔ x ≠ 0 :=
  Iff.rfl

private theorem continuous_tail (m : ℕ) : Continuous (Fin.tail : (Fin (m + 1) → ℝ) → (Fin m → ℝ)) :=
  continuous_pi fun _ => continuous_apply _

/-- The complement in `ℝ^{m+2}` of the closed ray `{(t, 0) : t ≤ 0}`. -/
def upperSlit (m : ℕ) : Opens (Fin (m + 2) → ℝ) :=
  ⟨{x | Fin.tail x ≠ 0 ∨ 0 < x 0},
    ((isClosed_singleton.isOpen_compl).preimage (continuous_tail (m + 1))).union
      (isOpen_lt continuous_const (continuous_apply 0))⟩

/-- The complement in `ℝ^{m+2}` of the closed ray `{(t, 0) : t ≥ 0}`. -/
def lowerSlit (m : ℕ) : Opens (Fin (m + 2) → ℝ) :=
  ⟨{x | Fin.tail x ≠ 0 ∨ x 0 < 0},
    ((isClosed_singleton.isOpen_compl).preimage (continuous_tail (m + 1))).union
      (isOpen_lt (continuous_apply 0) continuous_const)⟩

theorem mem_upperSlit {m : ℕ} {x : Fin (m + 2) → ℝ} :
    x ∈ upperSlit m ↔ Fin.tail x ≠ 0 ∨ 0 < x 0 :=
  Iff.rfl

theorem mem_lowerSlit {m : ℕ} {x : Fin (m + 2) → ℝ} :
    x ∈ lowerSlit m ↔ Fin.tail x ≠ 0 ∨ x 0 < 0 :=
  Iff.rfl

private theorem tail_smul_add (m : ℕ) (a b : ℝ) (c : ℝ) (y : Fin (m + 2) → ℝ) :
    Fin.tail (a • (Pi.single 0 c : Fin (m + 2) → ℝ) + b • y) = b • Fin.tail y := by
  funext i
  simp [Fin.tail, Fin.succ_ne_zero]

private theorem zero_smul_add (m : ℕ) (a b : ℝ) (c : ℝ) (y : Fin (m + 2) → ℝ) :
    (a • (Pi.single 0 c : Fin (m + 2) → ℝ) + b • y) 0 = a * c + b * y 0 := by
  simp

theorem starConvex_upperSlit (m : ℕ) :
    StarConvex ℝ (Pi.single 0 1 : Fin (m + 2) → ℝ) (upperSlit m : Set (Fin (m + 2) → ℝ)) := by
  intro y hy a b ha hb hab
  show Fin.tail (a • (Pi.single 0 1 : Fin (m + 2) → ℝ) + b • y) ≠ 0 ∨
    0 < (a • (Pi.single 0 1 : Fin (m + 2) → ℝ) + b • y) 0
  rw [tail_smul_add, zero_smul_add, mul_one]
  rcases hy with hy | hy
  · by_cases hb0 : b = 0
    · right
      rw [hb0, zero_mul, add_zero]
      linarith
    · left
      exact smul_ne_zero hb0 hy
  · right
    by_cases hb0 : b = 0
    · rw [hb0, zero_mul, add_zero]
      linarith
    · have : 0 < b * y 0 := mul_pos (lt_of_le_of_ne hb (Ne.symm hb0)) hy
      linarith

theorem starConvex_lowerSlit (m : ℕ) :
    StarConvex ℝ (Pi.single 0 (-1) : Fin (m + 2) → ℝ) (lowerSlit m : Set (Fin (m + 2) → ℝ)) := by
  intro y hy a b ha hb hab
  show Fin.tail (a • (Pi.single 0 (-1) : Fin (m + 2) → ℝ) + b • y) ≠ 0 ∨
    (a • (Pi.single 0 (-1) : Fin (m + 2) → ℝ) + b • y) 0 < 0
  rw [tail_smul_add, zero_smul_add]
  rcases hy with hy | hy
  · by_cases hb0 : b = 0
    · right
      rw [hb0, zero_mul, add_zero]
      linarith
    · left
      exact smul_ne_zero hb0 hy
  · right
    by_cases hb0 : b = 0
    · rw [hb0, zero_mul, add_zero]
      linarith
    · have : b * y 0 < 0 := mul_neg_of_pos_of_neg (lt_of_le_of_ne hb (Ne.symm hb0)) hy
      linarith

theorem upperSlit_le_punctured (m : ℕ) : upperSlit m ≤ puncturedOpens (m + 2) := by
  intro x hx h0
  rcases hx with hx | hx
  · exact hx (by rw [h0]; rfl)
  · rw [h0] at hx
    exact lt_irrefl _ hx

theorem lowerSlit_le_punctured (m : ℕ) : lowerSlit m ≤ puncturedOpens (m + 2) := by
  intro x hx h0
  rcases hx with hx | hx
  · exact hx (by rw [h0]; rfl)
  · rw [h0] at hx
    exact lt_irrefl _ hx

theorem upperSlit_sup_lowerSlit (m : ℕ) :
    opensIn (puncturedOpens (m + 2)) (upperSlit m) ⊔
      opensIn (puncturedOpens (m + 2)) (lowerSlit m) = ⊤ := by
  refine eq_top_iff.mpr fun p _ => Opens.mem_sup.mpr ?_
  have hp : (p : Fin (m + 2) → ℝ) ≠ 0 := p.2
  by_cases ht : Fin.tail (p : Fin (m + 2) → ℝ) = 0
  · have h0 : (p : Fin (m + 2) → ℝ) 0 ≠ 0 := by
      intro h0
      apply hp
      rw [← Fin.cons_self_tail (p : Fin (m + 2) → ℝ), ht, h0]
      funext i
      refine Fin.cases rfl (fun j => rfl) i
    rcases lt_or_gt_of_ne h0 with h | h
    · exact Or.inr (Or.inr h)
    · exact Or.inl (Or.inr h)
  · exact Or.inl (Or.inl ht)

/-- The intersection of the two slit half-spaces: `{x : tail x ≠ 0}`. -/
theorem mem_slitInter {m : ℕ} {x : Fin (m + 2) → ℝ} :
    x ∈ upperSlit m ⊓ lowerSlit m ↔ Fin.tail x ≠ 0 := by
  constructor
  · rintro ⟨h1 | h1, h2 | h2⟩
    · exact h1
    · exact h1
    · exact h2
    · exact absurd (h1.trans h2) (lt_irrefl _)
  · intro h
    exact ⟨Or.inl h, Or.inl h⟩

/-! ### The slit intersection is homotopy equivalent to the punctured space of one dimension less -/

theorem contDiff_tail (m : ℕ) :
    ContDiff ℝ ∞ (Fin.tail : (Fin (m + 1) → ℝ) → (Fin m → ℝ)) :=
  contDiff_pi.2 fun i => contDiff_apply ℝ ℝ i.succ

theorem contDiff_cons_zero (m : ℕ) :
    ContDiff ℝ ∞ (fun y : Fin m → ℝ => (Fin.cons (0 : ℝ) y : Fin (m + 1) → ℝ)) := by
  refine contDiff_pi.2 fun i => ?_
  refine Fin.cases ?_ (fun j => ?_) i
  · simp only [Fin.cons_zero]
    exact contDiff_const
  · simp only [Fin.cons_succ]
    exact contDiff_apply ℝ ℝ j

/-- Projection of the slit intersection onto the punctured space of one dimension less. -/
def slitProj (m : ℕ) : (upperSlit m ⊓ lowerSlit m : Opens (Fin (m + 2) → ℝ)) →
    puncturedOpens (m + 1) :=
  restrictMap Fin.tail fun _ hx => mem_slitInter.1 hx

/-- Inclusion of the punctured space as the hyperplane `x₀ = 0` of the slit intersection. -/
def slitIncl (m : ℕ) : puncturedOpens (m + 1) →
    (upperSlit m ⊓ lowerSlit m : Opens (Fin (m + 2) → ℝ)) :=
  restrictMap (fun y => (Fin.cons (0 : ℝ) y : Fin (m + 2) → ℝ)) fun y hy =>
    mem_slitInter.2 (by rw [Fin.tail_cons]; exact hy)

theorem contMDiff_slitProj (m : ℕ) :
    ContMDiff 𝓘(ℝ, Fin (m + 2) → ℝ) 𝓘(ℝ, Fin (m + 1) → ℝ) ∞ (slitProj m) :=
  contMDiff_restrictMap _ _ (contDiff_tail (m + 1)).contMDiff _

theorem contMDiff_slitIncl (m : ℕ) :
    ContMDiff 𝓘(ℝ, Fin (m + 1) → ℝ) 𝓘(ℝ, Fin (m + 2) → ℝ) ∞ (slitIncl m) :=
  contMDiff_restrictMap _ _ (contDiff_cons_zero (m + 1)).contMDiff _

/-- The homotopy `(s, x) ↦ (s x₀, tail x)` from `slitIncl ∘ slitProj` to the identity. -/
def slitHomotopy (m : ℕ) (q : ℝ × (upperSlit m ⊓ lowerSlit m : Opens (Fin (m + 2) → ℝ))) :
    (upperSlit m ⊓ lowerSlit m : Opens (Fin (m + 2) → ℝ)) :=
  ⟨Fin.cons (q.1 * (q.2 : Fin (m + 2) → ℝ) 0) (Fin.tail (q.2 : Fin (m + 2) → ℝ)),
    mem_slitInter.2 (by rw [Fin.tail_cons]; exact mem_slitInter.1 q.2.2)⟩

theorem contMDiff_slitHomotopy (m : ℕ) :
    ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Fin (m + 2) → ℝ)) 𝓘(ℝ, Fin (m + 2) → ℝ) ∞
      (slitHomotopy m) := by
  intro q
  rw [← ContMDiffAt.subtypeVal_comp_iff]
  have hx : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Fin (m + 2) → ℝ)) 𝓘(ℝ, Fin (m + 2) → ℝ) ∞
      (fun q : ℝ × (upperSlit m ⊓ lowerSlit m : Opens (Fin (m + 2) → ℝ)) =>
        (q.2 : Fin (m + 2) → ℝ)) :=
    contMDiff_subtype_val.comp contMDiff_snd
  have h : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Fin (m + 2) → ℝ)) 𝓘(ℝ, Fin (m + 2) → ℝ) ∞
      (fun q : ℝ × (upperSlit m ⊓ lowerSlit m : Opens (Fin (m + 2) → ℝ)) =>
        (Fin.cons (q.1 * (q.2 : Fin (m + 2) → ℝ) 0) (Fin.tail (q.2 : Fin (m + 2) → ℝ)) :
          Fin (m + 2) → ℝ)) := by
    rw [contMDiff_pi_space]
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp only [Fin.cons_zero]
      exact contMDiff_fst.smul ((contDiff_apply ℝ ℝ (0 : Fin (m + 2))).contMDiff.comp hx)
    · simp only [Fin.cons_succ]
      exact (contDiff_apply ℝ ℝ j.succ).contMDiff.comp hx
  exact h q

theorem slitHomotopy_zero (m : ℕ) (x : (upperSlit m ⊓ lowerSlit m : Opens (Fin (m + 2) → ℝ))) :
    slitHomotopy m (0, x) = slitIncl m (slitProj m x) := by
  apply Subtype.ext
  change (Fin.cons (0 * (x : Fin (m + 2) → ℝ) 0) (Fin.tail (x : Fin (m + 2) → ℝ)) :
    Fin (m + 2) → ℝ) = Fin.cons 0 (Fin.tail (x : Fin (m + 2) → ℝ))
  rw [zero_mul]

theorem slitHomotopy_one (m : ℕ) (x : (upperSlit m ⊓ lowerSlit m : Opens (Fin (m + 2) → ℝ))) :
    slitHomotopy m (1, x) = x := by
  apply Subtype.ext
  change (Fin.cons (1 * (x : Fin (m + 2) → ℝ) 0) (Fin.tail (x : Fin (m + 2) → ℝ)) :
    Fin (m + 2) → ℝ) = x
  rw [one_mul, Fin.cons_self_tail]

theorem slitProj_slitIncl (m : ℕ) (y : puncturedOpens (m + 1)) :
    slitProj m (slitIncl m y) = y := by
  apply Subtype.ext
  change Fin.tail (Fin.cons (0 : ℝ) (y : Fin (m + 1) → ℝ) : Fin (m + 2) → ℝ) = y
  exact Fin.tail_cons _ _

/-- The cohomology of the slit intersection is that of the punctured space of one dimension
less. -/
def slitInterCohomologyEquiv (m k : ℕ) :
    smoothSingularCohomology 𝓘(ℝ, Fin (m + 1) → ℝ) (puncturedOpens (m + 1)) k ≃ₗ[ℝ]
      smoothSingularCohomology 𝓘(ℝ, Fin (m + 2) → ℝ)
        (upperSlit m ⊓ lowerSlit m : Opens (Fin (m + 2) → ℝ)) k where
  toFun := smoothCohomologyMap (slitProj m) (contMDiff_slitProj m) k
  invFun := smoothCohomologyMap (slitIncl m) (contMDiff_slitIncl m) k
  map_add' := map_add _
  map_smul' := map_smul _
  left_inv a := by
    have h := (smoothCohomologyMap_comp (slitProj m) (contMDiff_slitProj m) (slitIncl m)
      (contMDiff_slitIncl m) k).symm.trans
      ((smoothCohomologyMap_congr _ contMDiff_id (slitProj_slitIncl m) k).trans
        (smoothCohomologyMap_id k))
    exact LinearMap.congr_fun h a
  right_inv b := by
    have h := (smoothCohomologyMap_comp (slitIncl m) (contMDiff_slitIncl m) (slitProj m)
      (contMDiff_slitProj m) k).symm.trans
      ((smoothCohomologyMap_eq_of_homotopy _ contMDiff_id (contMDiff_slitHomotopy m)
        (slitHomotopy_zero m) (slitHomotopy_one m) k).trans (smoothCohomologyMap_id k))
    exact LinearMap.congr_fun h b

/-! ### Mayer–Vietoris bookkeeping -/

universe t

private theorem homologyMap_apply_eq'' {K L : CochainComplex (ModuleCat.{t} ℝ) ℕ} (φ : K ⟶ L)
    (k : ℕ) {x : K.homology k} {y : L.homology k} {z : K.X k}
    (hx : K.homologyι k x = K.pOpcycles k z) (hy : L.homologyι k y = L.pOpcycles k (φ.f k z)) :
    HomologicalComplex.homologyMap φ k x = y := by
  apply (ModuleCat.mono_iff_injective (L.homologyι k)).mp inferInstance
  rw [hy]
  have h1 := congrArg (fun g => g x) (HomologicalComplex.homologyι_naturality (φ := φ) (i := k))
  have h2 := congrArg (fun g => g z) (HomologicalComplex.p_opcyclesMap (φ := φ) (i := k))
  exact h1.trans ((congrArg (HomologicalComplex.opcyclesMap φ k) hx).trans h2)

section MVBook

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type t} [TopologicalSpace M] [ChartedSpace H M]

private theorem smoothCocycleClass_homologyι₃ (k : ℕ)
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

/-- The pullback `smvCochainPullbackHom` of the Mayer–Vietoris module induces
`smoothCohomologyMap` in cohomology. -/
theorem homologyMap_smvCochainPullbackHom {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
    {M' : Type t} [TopologicalSpace M'] [ChartedSpace H' M'] {f : M' → M}
    (hf : ContMDiff I' I ∞ f) (k : ℕ) :
    (HomologicalComplex.homologyMap (smvCochainPullbackHom hf) k).hom =
      smoothCohomologyMap f hf k := by
  apply LinearMap.ext
  intro x
  obtain ⟨α, rfl⟩ := smoothCocycleClass_surjective k x
  refine (homologyMap_apply_eq'' (smvCochainPullbackHom hf) k (smoothCocycleClass_homologyι₃ k α)
    (smoothCocycleClass_homologyι₃ k (smoothPullbackCocycle f hf k α))).trans ?_
  exact (smoothCohomologyMap_smoothCocycleClass f hf k α).symm

variable (I M) in
/-- The class of the constant degree-zero cocycle `1`. -/
def oneClass : smoothSingularCohomology I M 0 :=
  smoothCocycleClass 0 ⟨fun _ => 1, LinearMap.mem_ker.2 (smoothCoboundary_zero_const 1)⟩

theorem smoothCohomologyMap_oneClass {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
    {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M'] {f : M' → M}
    (hf : ContMDiff I' I ∞ f) : smoothCohomologyMap f hf 0 (oneClass I M) = oneClass I' M' := by
  rw [oneClass, smoothCohomologyMap_smoothCocycleClass]
  rfl

theorem oneClass_ne_zero [Nonempty M] : oneClass I M ≠ 0 := by
  intro h
  rw [oneClass, ← map_zero (smoothCocycleClass (I := I) (M := M) 0)] at h
  have h' := congrArg Subtype.val (smoothCocycleClass_zero_injective h)
  have := congrFun h' (SmoothSimplex.const (Classical.arbitrary M) 0)
  exact one_ne_zero this

variable (U V : Opens M)

theorem smvDifferenceCoh_apply' (n : ℕ)
    (x : smoothSingularCohomology I U n × smoothSingularCohomology I V n) :
    smvDifferenceCoh I U V n x =
      smoothCohomologyMap (Opens.inclusion (inf_le_left : U ⊓ V ≤ U)) (contMDiff_inclusion _) n
          x.1 -
        smoothCohomologyMap (Opens.inclusion (inf_le_right : U ⊓ V ≤ V)) (contMDiff_inclusion _) n
          x.2 := by
  have e1 := LinearMap.congr_fun (homologyMap_smvCochainPullbackHom
    (contMDiff_inclusion (I := I) (n := ∞) (inf_le_left : U ⊓ V ≤ U)) n) x.1
  have e2 := LinearMap.congr_fun (homologyMap_smvCochainPullbackHom
    (contMDiff_inclusion (I := I) (n := ∞) (inf_le_right : U ⊓ V ≤ V)) n) x.2
  exact (congrArg₂ (fun a b => a + -b) e1 e2).trans (sub_eq_add_neg _ _).symm

theorem smvRestrictCoh_zero_injective (hUV : U ⊔ V = ⊤) :
    Function.Injective (smvRestrictCoh I U V 0) := by
  have hS := smvShortComplex_shortExact (I := I) U V
  have hm : Mono (smvRestrictHom (I := I) U V) := hS.mono_f
  have hmono : Mono (HomologicalComplex.homologyMap (smvRestrictHom (I := I) U V) 0) :=
    HomologicalComplex.mono_homologyMap_of_mono_of_not_rel _ 0 (fun i => by simp)
  have hinj : Function.Injective
      (HomologicalComplex.homologyMap (smvRestrictTotal I U V) 0).hom := by
    rw [homologyMap_smvRestrictTotal (I := I) U V hUV 0]
    have h1 := (ModuleCat.mono_iff_injective _).mp hmono
    have h2 := (ModuleCat.mono_iff_injective (smvCohomologyIso I U V hUV 0).hom).mp inferInstance
    intro a b hab
    exact h2 (h1 hab)
  intro a b hab
  rw [smvRestrictCoh_apply_eq, smvRestrictCoh_apply_eq] at hab
  exact hinj ((smvMiddleHomologyEquiv I U V 0).injective hab)

/-- In degrees where `U` and `V` have no cohomology, the connecting map is bijective. -/
theorem smvConnecting_bijective (hUV : U ⊔ V = ⊤) (j : ℕ)
    [Subsingleton (smoothSingularCohomology I U j)] [Subsingleton (smoothSingularCohomology I V j)]
    [Subsingleton (smoothSingularCohomology I U (j + 1))]
    [Subsingleton (smoothSingularCohomology I V (j + 1))] :
    Function.Bijective (smvConnecting I U V hUV j).hom := by
  constructor
  · rw [← LinearMap.ker_eq_bot, ← range_smvDifferenceCoh_eq_ker I U V hUV j]
    exact LinearMap.range_eq_bot.2 (Subsingleton.elim _ _)
  · rw [← LinearMap.range_eq_top, range_smvConnecting_eq_ker I U V hUV j]
    exact LinearMap.ker_eq_top.2 (Subsingleton.elim _ _)

/-- Degrees `0` and `1` of the Mayer–Vietoris sequence when `U` and `V` have the cohomology of
a point in degrees `0` and `1`. -/
theorem finrank_mv_zero_one (hUV : U ⊔ V = ⊤)
    [FiniteDimensional ℝ (smoothSingularCohomology I U 0)]
    [FiniteDimensional ℝ (smoothSingularCohomology I V 0)]
    [FiniteDimensional ℝ (smoothSingularCohomology I (U ⊓ V : Opens M) 0)]
    (hU0 : Module.finrank ℝ (smoothSingularCohomology I U 0) = 1)
    (hV0 : Module.finrank ℝ (smoothSingularCohomology I V 0) = 1)
    [Subsingleton (smoothSingularCohomology I U 1)] [Subsingleton (smoothSingularCohomology I V 1)]
    [Nonempty U] [Nonempty V] [Nonempty (U ⊓ V : Opens M)] :
    FiniteDimensional ℝ (smoothSingularCohomology I M 0) ∧
      Module.finrank ℝ (smoothSingularCohomology I M 0) = 1 ∧
      FiniteDimensional ℝ (smoothSingularCohomology I M 1) ∧
      Module.finrank ℝ (smoothSingularCohomology I M 1) + 1 =
        Module.finrank ℝ (smoothSingularCohomology I (U ⊓ V : Opens M) 0) := by
  set D := smvDifferenceCoh I U V 0 with hDdef
  have hspanU := (finrank_eq_one_iff_of_nonzero' _ (oneClass_ne_zero (I := I) (M := U))).1 hU0
  have hspanV := (finrank_eq_one_iff_of_nonzero' _ (oneClass_ne_zero (I := I) (M := V))).1 hV0
  have hD : ∀ a b : ℝ, D (a • oneClass I U, b • oneClass I V) =
      (a - b) • oneClass I (U ⊓ V : Opens M) := by
    intro a b
    rw [hDdef, smvDifferenceCoh_apply', map_smul, map_smul, smoothCohomologyMap_oneClass,
      smoothCohomologyMap_oneClass, sub_smul]
  have hrange : LinearMap.range D = ℝ ∙ oneClass I (U ⊓ V : Opens M) := by
    apply le_antisymm
    · rintro _ ⟨⟨x, y⟩, rfl⟩
      obtain ⟨a, rfl⟩ := hspanU x
      obtain ⟨b, rfl⟩ := hspanV y
      rw [hD]
      exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
    · rw [Submodule.span_le, Set.singleton_subset_iff]
      refine ⟨((1 : ℝ) • oneClass I U, (0 : ℝ) • oneClass I V), ?_⟩
      rw [hD, sub_zero, one_smul]
  have hrank : Module.finrank ℝ (LinearMap.range D) = 1 := by
    rw [hrange]
    exact finrank_span_singleton oneClass_ne_zero
  have hker : Module.finrank ℝ (LinearMap.ker D) = 1 := by
    have h := LinearMap.finrank_range_add_finrank_ker D
    rw [hrank, Module.finrank_prod, hU0, hV0] at h
    omega
  have hRinj := smvRestrictCoh_zero_injective (I := I) U V hUV
  have hRrange := range_smvRestrictCoh_eq_ker I U V hUV 0
  have hfin0 : FiniteDimensional ℝ (smoothSingularCohomology I M 0) :=
    Module.Finite.of_injective _ hRinj
  have h0 : Module.finrank ℝ (smoothSingularCohomology I M 0) = 1 := by
    rw [← LinearMap.finrank_range_of_inj hRinj, hRrange, hker]
  have hδsurj : Function.Surjective (smvConnecting I U V hUV 0).hom := by
    rw [← LinearMap.range_eq_top, range_smvConnecting_eq_ker I U V hUV 0]
    exact LinearMap.ker_eq_top.2 (Subsingleton.elim _ _)
  have hδker := range_smvDifferenceCoh_eq_ker I U V hUV 0
  have hfin1 : FiniteDimensional ℝ (smoothSingularCohomology I M 1) :=
    Module.Finite.of_surjective _ hδsurj
  refine ⟨hfin0, h0, hfin1, ?_⟩
  have h := LinearMap.finrank_range_add_finrank_ker (smvConnecting I U V hUV 0).hom
  rw [LinearMap.range_eq_top.2 hδsurj, finrank_top, ← hδker, hrank] at h
  exact h

end MVBook

/-! ### The slit cover of the punctured space -/

section SlitCover

variable (m : ℕ)

/-- The slit half-space `upperSlit` as an open subset of the punctured space. -/
abbrev slitU : Opens (puncturedOpens (m + 2)) := opensIn (puncturedOpens (m + 2)) (upperSlit m)

/-- The slit half-space `lowerSlit` as an open subset of the punctured space. -/
abbrev slitV : Opens (puncturedOpens (m + 2)) := opensIn (puncturedOpens (m + 2)) (lowerSlit m)

theorem slitU_sup_slitV : slitU m ⊔ slitV m = ⊤ :=
  upperSlit_sup_lowerSlit m

/-- `H(slitU) ≃ H(upperSlit)`. -/
def slitUCohomologyEquiv (k : ℕ) :
    smoothSingularCohomology 𝓘(ℝ, Fin (m + 2) → ℝ) (slitU m) k ≃ₗ[ℝ]
      smoothSingularCohomology 𝓘(ℝ, Fin (m + 2) → ℝ) (upperSlit m) k :=
  smoothCohomologyEquivOfDiffeomorph
    (opensInDiffeomorph 𝓘(ℝ, Fin (m + 2) → ℝ) (upperSlit_le_punctured m) fun _ => Iff.rfl) k

/-- `H(slitV) ≃ H(lowerSlit)`. -/
def slitVCohomologyEquiv (k : ℕ) :
    smoothSingularCohomology 𝓘(ℝ, Fin (m + 2) → ℝ) (slitV m) k ≃ₗ[ℝ]
      smoothSingularCohomology 𝓘(ℝ, Fin (m + 2) → ℝ) (lowerSlit m) k :=
  smoothCohomologyEquivOfDiffeomorph
    (opensInDiffeomorph 𝓘(ℝ, Fin (m + 2) → ℝ) (lowerSlit_le_punctured m) fun _ => Iff.rfl) k

/-- `H(slitU ⊓ slitV) ≃ H(ℝ^{m+1} ∖ 0)`. -/
def slitUVCohomologyEquiv (k : ℕ) :
    smoothSingularCohomology 𝓘(ℝ, Fin (m + 2) → ℝ) (slitU m ⊓ slitV m : Opens _) k ≃ₗ[ℝ]
      smoothSingularCohomology 𝓘(ℝ, Fin (m + 1) → ℝ) (puncturedOpens (m + 1)) k :=
  (smoothCohomologyEquivOfDiffeomorph (opensInDiffeomorph 𝓘(ℝ, Fin (m + 2) → ℝ)
    (inf_le_left.trans (upperSlit_le_punctured m) : upperSlit m ⊓ lowerSlit m ≤ _)
    fun _ => Opens.mem_inf.trans Opens.mem_inf.symm) k).trans
    (slitInterCohomologyEquiv m k).symm

theorem upperSlit_mem : (Pi.single 0 1 : Fin (m + 2) → ℝ) ∈ upperSlit m :=
  Or.inr (by simp)

theorem lowerSlit_mem : (Pi.single 0 (-1) : Fin (m + 2) → ℝ) ∈ lowerSlit m :=
  Or.inr (by simp)

instance (j : ℕ) :
    Subsingleton (smoothSingularCohomology 𝓘(ℝ, Fin (m + 2) → ℝ) (slitU m) (j + 1)) := by
  have := subsingleton_smoothSingularCohomology_of_starConvex (starConvex_upperSlit m)
    (upperSlit_mem m) j
  exact (slitUCohomologyEquiv m (j + 1)).toEquiv.subsingleton

instance (j : ℕ) :
    Subsingleton (smoothSingularCohomology 𝓘(ℝ, Fin (m + 2) → ℝ) (slitV m) (j + 1)) := by
  have := subsingleton_smoothSingularCohomology_of_starConvex (starConvex_lowerSlit m)
    (lowerSlit_mem m) j
  exact (slitVCohomologyEquiv m (j + 1)).toEquiv.subsingleton

/-- `H⁰(slitU) ≃ ℝ`. -/
def slitUZeroEquiv :
    smoothSingularCohomology 𝓘(ℝ, Fin (m + 2) → ℝ) (slitU m) 0 ≃ₗ[ℝ] ℝ :=
  (slitUCohomologyEquiv m 0).trans
    (smoothSingularCohomologyZeroEquivOfStarConvex (starConvex_upperSlit m) (upperSlit_mem m))

/-- `H⁰(slitV) ≃ ℝ`. -/
def slitVZeroEquiv :
    smoothSingularCohomology 𝓘(ℝ, Fin (m + 2) → ℝ) (slitV m) 0 ≃ₗ[ℝ] ℝ :=
  (slitVCohomologyEquiv m 0).trans
    (smoothSingularCohomologyZeroEquivOfStarConvex (starConvex_lowerSlit m) (lowerSlit_mem m))

theorem tail_single_one_ne_zero : Fin.tail (Pi.single 1 1 : Fin (m + 2) → ℝ) ≠ 0 := by
  intro h
  have h0 := congrFun h 0
  simp [Fin.tail] at h0

theorem single_one_ne_zero : (Pi.single 1 1 : Fin (m + 2) → ℝ) ≠ 0 := by
  intro h
  have h0 := congrFun h 1
  simp at h0

instance : Nonempty (slitU m ⊓ slitV m : Opens (puncturedOpens (m + 2))) :=
  ⟨⟨⟨Pi.single 1 1, single_one_ne_zero m⟩,
    ⟨Or.inl (tail_single_one_ne_zero m), Or.inl (tail_single_one_ne_zero m)⟩⟩⟩

instance : Nonempty (slitU m) :=
  ⟨⟨⟨Pi.single 1 1, single_one_ne_zero m⟩, Or.inl (tail_single_one_ne_zero m)⟩⟩

instance : Nonempty (slitV m) :=
  ⟨⟨⟨Pi.single 1 1, single_one_ne_zero m⟩, Or.inl (tail_single_one_ne_zero m)⟩⟩

end SlitCover

/-! ### The base case `ℝ ∖ 0` -/

section Base

/-- The positive half-line in `ℝ¹`. -/
def posHalf : Opens (Fin 1 → ℝ) :=
  ⟨{x | 0 < x 0}, isOpen_lt continuous_const (continuous_apply 0)⟩

/-- The negative half-line in `ℝ¹`. -/
def negHalf : Opens (Fin 1 → ℝ) :=
  ⟨{x | x 0 < 0}, isOpen_lt (continuous_apply 0) continuous_const⟩

theorem starConvex_posHalf : StarConvex ℝ (Pi.single 0 1 : Fin 1 → ℝ) (posHalf : Set _) := by
  intro y hy a b ha hb hab
  have hy' : 0 < y 0 := hy
  show 0 < (a • (Pi.single 0 1 : Fin 1 → ℝ) + b • y) 0
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same, mul_one]
  by_cases hb0 : b = 0
  · rw [hb0, zero_mul, add_zero]
    linarith
  · have := mul_pos (lt_of_le_of_ne hb (Ne.symm hb0)) hy'
    linarith

theorem starConvex_negHalf : StarConvex ℝ (Pi.single 0 (-1) : Fin 1 → ℝ) (negHalf : Set _) := by
  intro y hy a b ha hb hab
  have hy' : y 0 < 0 := hy
  show (a • (Pi.single 0 (-1) : Fin 1 → ℝ) + b • y) 0 < 0
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same]
  by_cases hb0 : b = 0
  · rw [hb0, zero_mul, add_zero]
    linarith
  · have := mul_neg_of_pos_of_neg (lt_of_le_of_ne hb (Ne.symm hb0)) hy'
    linarith

theorem posHalf_le_punctured : posHalf ≤ puncturedOpens 1 := by
  intro x hx h0
  have hx' : 0 < x 0 := hx
  rw [h0] at hx'
  exact lt_irrefl _ hx'

theorem negHalf_le_punctured : negHalf ≤ puncturedOpens 1 := by
  intro x hx h0
  have hx' : x 0 < 0 := hx
  rw [h0] at hx'
  exact lt_irrefl _ hx'

/-- The positive half-line as an open subset of `ℝ ∖ 0`. -/
abbrev baseU : Opens (puncturedOpens 1) := opensIn (puncturedOpens 1) posHalf

/-- The negative half-line as an open subset of `ℝ ∖ 0`. -/
abbrev baseV : Opens (puncturedOpens 1) := opensIn (puncturedOpens 1) negHalf

theorem baseU_sup_baseV : baseU ⊔ baseV = ⊤ := by
  refine eq_top_iff.mpr fun p _ => Opens.mem_sup.mpr ?_
  have hp : (p : Fin 1 → ℝ) ≠ 0 := p.2
  have h0 : (p : Fin 1 → ℝ) 0 ≠ 0 := by
    intro h0
    apply hp
    funext i
    rw [Subsingleton.elim i 0, h0]
    rfl
  rcases lt_or_gt_of_ne h0 with h | h
  · exact Or.inr h
  · exact Or.inl h

instance : IsEmpty (baseU ⊓ baseV : Opens (puncturedOpens 1)) := by
  refine ⟨fun p => ?_⟩
  have h1 : 0 < (p : Fin 1 → ℝ) 0 := p.2.1
  have h2 : (p : Fin 1 → ℝ) 0 < 0 := p.2.2
  exact lt_irrefl _ (h1.trans h2)

/-- `H(ℝ ∖ 0) ≃ H(0, ∞) × H(-∞, 0)`. -/
def baseCohomologyEquiv (k : ℕ) :
    smoothSingularCohomology 𝓘(ℝ, Fin 1 → ℝ) (puncturedOpens 1) k ≃ₗ[ℝ]
      smoothSingularCohomology 𝓘(ℝ, Fin 1 → ℝ) baseU k ×
        smoothSingularCohomology 𝓘(ℝ, Fin 1 → ℝ) baseV k := by
  refine LinearEquiv.ofBijective (smvRestrictCoh 𝓘(ℝ, Fin 1 → ℝ) baseU baseV k) ⟨?_, ?_⟩
  · cases k with
    | zero => exact smvRestrictCoh_zero_injective baseU baseV baseU_sup_baseV
    | succ j =>
      have := subsingleton_smoothSingularCohomology_of_isEmpty 𝓘(ℝ, Fin 1 → ℝ)
        (N := (baseU ⊓ baseV : Opens (puncturedOpens 1))) j
      rw [← LinearMap.ker_eq_bot, ← range_smvConnecting_eq_ker _ baseU baseV baseU_sup_baseV j]
      exact LinearMap.range_eq_bot.2 (Subsingleton.elim _ _)
  · have := subsingleton_smoothSingularCohomology_of_isEmpty 𝓘(ℝ, Fin 1 → ℝ)
      (N := (baseU ⊓ baseV : Opens (puncturedOpens 1))) k
    rw [← LinearMap.range_eq_top, range_smvRestrictCoh_eq_ker _ baseU baseV baseU_sup_baseV k]
    exact LinearMap.ker_eq_top.2 (Subsingleton.elim _ _)

/-- `H(baseU) ≃ H(0, ∞)`. -/
def baseUCohomologyEquiv (k : ℕ) :
    smoothSingularCohomology 𝓘(ℝ, Fin 1 → ℝ) baseU k ≃ₗ[ℝ]
      smoothSingularCohomology 𝓘(ℝ, Fin 1 → ℝ) posHalf k :=
  smoothCohomologyEquivOfDiffeomorph
    (opensInDiffeomorph 𝓘(ℝ, Fin 1 → ℝ) posHalf_le_punctured fun _ => Iff.rfl) k

/-- `H(baseV) ≃ H(-∞, 0)`. -/
def baseVCohomologyEquiv (k : ℕ) :
    smoothSingularCohomology 𝓘(ℝ, Fin 1 → ℝ) baseV k ≃ₗ[ℝ]
      smoothSingularCohomology 𝓘(ℝ, Fin 1 → ℝ) negHalf k :=
  smoothCohomologyEquivOfDiffeomorph
    (opensInDiffeomorph 𝓘(ℝ, Fin 1 → ℝ) negHalf_le_punctured fun _ => Iff.rfl) k

theorem posHalf_mem : (Pi.single 0 1 : Fin 1 → ℝ) ∈ posHalf := by
  show (0 : ℝ) < (Pi.single 0 1 : Fin 1 → ℝ) 0
  simp

theorem negHalf_mem : (Pi.single 0 (-1) : Fin 1 → ℝ) ∈ negHalf := by
  show (Pi.single 0 (-1) : Fin 1 → ℝ) 0 < 0
  simp

theorem cohomology_puncturedOpens_one_zero :
    FiniteDimensional ℝ (smoothSingularCohomology 𝓘(ℝ, Fin 1 → ℝ) (puncturedOpens 1) 0) ∧
      Module.finrank ℝ (smoothSingularCohomology 𝓘(ℝ, Fin 1 → ℝ) (puncturedOpens 1) 0) = 2 := by
  let e := (baseCohomologyEquiv 0).trans (LinearEquiv.prodCongr
    ((baseUCohomologyEquiv 0).trans
      (smoothSingularCohomologyZeroEquivOfStarConvex starConvex_posHalf posHalf_mem))
    ((baseVCohomologyEquiv 0).trans
      (smoothSingularCohomologyZeroEquivOfStarConvex starConvex_negHalf negHalf_mem)))
  refine ⟨e.symm.finiteDimensional, ?_⟩
  rw [e.finrank_eq, Module.finrank_prod, Module.finrank_self]

theorem subsingleton_cohomology_puncturedOpens_one (j : ℕ) :
    Subsingleton (smoothSingularCohomology 𝓘(ℝ, Fin 1 → ℝ) (puncturedOpens 1) (j + 1)) := by
  have := subsingleton_smoothSingularCohomology_of_starConvex starConvex_posHalf posHalf_mem j
  have := subsingleton_smoothSingularCohomology_of_starConvex starConvex_negHalf negHalf_mem j
  have : Subsingleton (smoothSingularCohomology 𝓘(ℝ, Fin 1 → ℝ) baseU (j + 1)) :=
    (baseUCohomologyEquiv (j + 1)).toEquiv.subsingleton
  have : Subsingleton (smoothSingularCohomology 𝓘(ℝ, Fin 1 → ℝ) baseV (j + 1)) :=
    (baseVCohomologyEquiv (j + 1)).toEquiv.subsingleton
  exact (baseCohomologyEquiv (j + 1)).toEquiv.subsingleton

end Base

/-! ### The cohomology of the punctured spaces (spheres) -/

/-- The Betti numbers of the sphere `S^m`: `b₀ = b_m = 1` for `m ≥ 1`, `b₀ = 2` for `m = 0`. -/
def sphereBetti : ℕ → ℕ → ℕ
  | 0, 0 => 2
  | 0, _ + 1 => 0
  | _ + 1, 0 => 1
  | m + 1, k + 1 => if k = m then 1 else 0

/-- **The smooth singular cohomology of `ℝ^{m+1} ∖ 0`** (the sphere `S^m`): finite-dimensional
of dimension `sphereBetti m k` in degree `k`. -/
theorem cohomology_puncturedOpens (m k : ℕ) :
    FiniteDimensional ℝ
        (smoothSingularCohomology 𝓘(ℝ, Fin (m + 1) → ℝ) (puncturedOpens (m + 1)) k) ∧
      Module.finrank ℝ
        (smoothSingularCohomology 𝓘(ℝ, Fin (m + 1) → ℝ) (puncturedOpens (m + 1)) k) =
        sphereBetti m k := by
  induction m generalizing k with
  | zero =>
    cases k with
    | zero => exact cohomology_puncturedOpens_one_zero
    | succ j =>
      have := subsingleton_cohomology_puncturedOpens_one j
      exact ⟨inferInstance, Module.finrank_zero_of_subsingleton⟩
  | succ m ih =>
    show FiniteDimensional ℝ
        (smoothSingularCohomology 𝓘(ℝ, Fin (m + 2) → ℝ) (puncturedOpens (m + 2)) k) ∧
      Module.finrank ℝ
        (smoothSingularCohomology 𝓘(ℝ, Fin (m + 2) → ℝ) (puncturedOpens (m + 2)) k) =
        sphereBetti (m + 1) k
    have hW : ∀ j, FiniteDimensional ℝ (smoothSingularCohomology 𝓘(ℝ, Fin (m + 2) → ℝ)
          (slitU m ⊓ slitV m : Opens (puncturedOpens (m + 2))) j) ∧
        Module.finrank ℝ (smoothSingularCohomology 𝓘(ℝ, Fin (m + 2) → ℝ)
          (slitU m ⊓ slitV m : Opens (puncturedOpens (m + 2))) j) = sphereBetti m j := by
      intro j
      obtain ⟨hf, hr⟩ := ih j
      exact ⟨(slitUVCohomologyEquiv m j).symm.finiteDimensional,
        (slitUVCohomologyEquiv m j).finrank_eq.trans hr⟩
    have : FiniteDimensional ℝ (smoothSingularCohomology 𝓘(ℝ, Fin (m + 2) → ℝ) (slitU m) 0) :=
      (slitUZeroEquiv m).symm.finiteDimensional
    have : FiniteDimensional ℝ (smoothSingularCohomology 𝓘(ℝ, Fin (m + 2) → ℝ) (slitV m) 0) :=
      (slitVZeroEquiv m).symm.finiteDimensional
    have := (hW 0).1
    have hU0 : Module.finrank ℝ
        (smoothSingularCohomology 𝓘(ℝ, Fin (m + 2) → ℝ) (slitU m) 0) = 1 := by
      rw [(slitUZeroEquiv m).finrank_eq, Module.finrank_self]
    have hV0 : Module.finrank ℝ
        (smoothSingularCohomology 𝓘(ℝ, Fin (m + 2) → ℝ) (slitV m) 0) = 1 := by
      rw [(slitVZeroEquiv m).finrank_eq, Module.finrank_self]
    obtain ⟨h1, h2, h3, h4⟩ := finrank_mv_zero_one (slitU m) (slitV m) (slitU_sup_slitV m) hU0 hV0
    match k with
    | 0 => exact ⟨h1, h2⟩
    | 1 =>
      refine ⟨h3, ?_⟩
      rw [(hW 0).2] at h4
      cases m with
      | zero => simp [sphereBetti] at h4 ⊢; omega
      | succ m => simp [sphereBetti] at h4 ⊢; omega
    | j + 2 =>
      let e := (LinearEquiv.ofBijective (smvConnecting 𝓘(ℝ, Fin (m + 2) → ℝ) (slitU m) (slitV m)
        (slitU_sup_slitV m) (j + 1)).hom
        (smvConnecting_bijective (slitU m) (slitV m) (slitU_sup_slitV m) (j + 1)))
      obtain ⟨hf, hr⟩ := hW (j + 1)
      refine ⟨e.finiteDimensional, ?_⟩
      rw [← e.finrank_eq, hr]
      cases m with
      | zero => simp [sphereBetti]
      | succ m => simp [sphereBetti]

/-! ### A general finite-dimensional space -/

section GeneralSpace

theorem contMDiff_opensRestrict {V V' : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup V'] [NormedSpace ℝ V'] {A : Opens V} {B : Opens V'} {g : V → V'}
    (hg : ContDiff ℝ ∞ g) (h : ∀ x ∈ A, g x ∈ B) :
    ContMDiff 𝓘(ℝ, V) 𝓘(ℝ, V') ∞ (fun x : A => (⟨g x, h x x.2⟩ : B)) := fun x => by
  rw [← ContMDiffAt.subtypeVal_comp_iff]
  exact (hg.contMDiff.comp contMDiff_subtype_val) x

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

variable (E) in
/-- The punctured space `E ∖ {0}`. -/
def puncturedSpace : Opens E :=
  ⟨{0}ᶜ, isClosed_singleton.isOpen_compl⟩

/-- A linear isomorphism `E ≃ ℝ^n` restricts to a diffeomorphism of the punctured spaces. -/
def puncturedDiffeomorph {n : ℕ} (L : E ≃L[ℝ] (Fin n → ℝ)) :
    puncturedSpace E ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, Fin n → ℝ)⟯ puncturedOpens n where
  toFun x := ⟨L x, fun h => x.2 (L.map_eq_zero_iff.1 h)⟩
  invFun y := ⟨L.symm y, fun h => y.2 (L.symm.map_eq_zero_iff.1 h)⟩
  left_inv x := Subtype.ext (L.symm_apply_apply x)
  right_inv y := Subtype.ext (L.apply_symm_apply y)
  contMDiff_toFun := contMDiff_opensRestrict (A := puncturedSpace E) (B := puncturedOpens n)
    L.contDiff fun _ hx h => hx (L.map_eq_zero_iff.1 h)
  contMDiff_invFun := contMDiff_opensRestrict (A := puncturedOpens n) (B := puncturedSpace E)
    L.symm.contDiff fun _ hy h => hy (L.symm.map_eq_zero_iff.1 h)

variable [FiniteDimensional ℝ E]

/-- **Smooth singular cohomology of `E ∖ 0`** for `dim E = m + 1`: the cohomology of `S^m`. -/
theorem cohomology_puncturedSpace {m : ℕ} (hE : Module.finrank ℝ E = m + 1) (k : ℕ) :
    FiniteDimensional ℝ (smoothSingularCohomology 𝓘(ℝ, E) (puncturedSpace E) k) ∧
      Module.finrank ℝ (smoothSingularCohomology 𝓘(ℝ, E) (puncturedSpace E) k) =
        sphereBetti m k := by
  let L : E ≃L[ℝ] (Fin (m + 1) → ℝ) :=
    ContinuousLinearEquiv.ofFinrankEq (by rw [hE, Module.finrank_fin_fun])
  let e := smoothCohomologyEquivOfDiffeomorph (puncturedDiffeomorph L) k
  obtain ⟨hf, hr⟩ := cohomology_puncturedOpens m k
  exact ⟨e.finiteDimensional, e.finrank_eq.symm.trans hr⟩

/-- **Smooth singular homology of `E ∖ 0`** for `dim E = m + 1`: the homology of `S^m`. -/
theorem homology_puncturedSpace {m : ℕ} (hE : Module.finrank ℝ E = m + 1) (k : ℕ) :
    FiniteDimensional ℝ (smoothSingularHomology 𝓘(ℝ, E) (puncturedSpace E) k) ∧
      Module.finrank ℝ (smoothSingularHomology 𝓘(ℝ, E) (puncturedSpace E) k) =
        sphereBetti m k := by
  obtain ⟨hf, hr⟩ := cohomology_puncturedSpace hE k
  let e := kroneckerPairingEquiv (I := 𝓘(ℝ, E)) (M := puncturedSpace E) k
  have : FiniteDimensional ℝ (Module.Dual ℝ (smoothSingularHomology 𝓘(ℝ, E)
      (puncturedSpace E) k)) := e.finiteDimensional
  refine ⟨(Module.finite_dual_iff ℝ).1 this, ?_⟩
  rw [← Subspace.dual_finrank_eq, ← e.finrank_eq, hr]

omit [FiniteDimensional ℝ E] in
/-- The scaling contraction of `E`. -/
theorem contMDiff_smul_contraction :
    ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) ∞ (fun p : ℝ × E => p.1 • p.2) :=
  contMDiff_fst.smul contMDiff_snd

omit [FiniteDimensional ℝ E] in
theorem cohomology_space_zero :
    FiniteDimensional ℝ (smoothSingularCohomology 𝓘(ℝ, E) E 0) ∧
      Module.finrank ℝ (smoothSingularCohomology 𝓘(ℝ, E) E 0) = 1 := by
  let e := smoothSingularCohomologyZeroEquivOfContraction contMDiff_smul_contraction
    (c := (0 : E)) (fun x => zero_smul ℝ x) (fun x => one_smul ℝ x)
  exact ⟨e.symm.finiteDimensional, e.finrank_eq.trans (Module.finrank_self ℝ)⟩

omit [FiniteDimensional ℝ E] in
theorem subsingleton_cohomology_space (j : ℕ) :
    Subsingleton (smoothSingularCohomology 𝓘(ℝ, E) E (j + 1)) :=
  subsingleton_smoothSingularCohomology_of_contraction contMDiff_smul_contraction
    (c := (0 : E)) (fun x => zero_smul ℝ x) (fun x => one_smul ℝ x) j

omit [FiniteDimensional ℝ E] in
/-- **Smooth singular homology of `E`**: `H₀(E) = ℝ`, `H_{j+1}(E) = 0`. -/
theorem homology_space (k : ℕ) :
    FiniteDimensional ℝ (smoothSingularHomology 𝓘(ℝ, E) E k) ∧
      Module.finrank ℝ (smoothSingularHomology 𝓘(ℝ, E) E k) = if k = 0 then 1 else 0 := by
  let e := kroneckerPairingEquiv (I := 𝓘(ℝ, E)) (M := E) k
  have hfin : FiniteDimensional ℝ (smoothSingularCohomology 𝓘(ℝ, E) E k) ∧
      Module.finrank ℝ (smoothSingularCohomology 𝓘(ℝ, E) E k) = if k = 0 then 1 else 0 := by
    cases k with
    | zero => exact cohomology_space_zero
    | succ j =>
      have := subsingleton_cohomology_space (E := E) j
      exact ⟨inferInstance, Module.finrank_zero_of_subsingleton⟩
  have : FiniteDimensional ℝ (Module.Dual ℝ (smoothSingularHomology 𝓘(ℝ, E) E k)) :=
    have := hfin.1
    e.finiteDimensional
  refine ⟨(Module.finite_dual_iff ℝ).1 this, ?_⟩
  rw [← Subspace.dual_finrank_eq, ← e.finrank_eq, hfin.2]

end GeneralSpace

/-! ### Relative homology of `(E, E ∖ 0)` -/

section Relative

theorem subsingleton_of_subsingleton_dual {V : Type*} [AddCommGroup V] [Module ℝ V]
    (h : Subsingleton (Module.Dual ℝ V)) : Subsingleton V := by
  rcases subsingleton_or_nontrivial V with hV | hV
  · exact hV
  · have := (Module.nontrivial_dual_iff ℝ).2 hV
    exact absurd h (not_subsingleton _)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem subsingleton_homology_space (j : ℕ) :
    Subsingleton ((smoothChainComplex 𝓘(ℝ, E) E).homology (j + 1)) := by
  have := subsingleton_cohomology_space (E := E) j
  exact subsingleton_of_subsingleton_dual
    (kroneckerPairingEquiv (I := 𝓘(ℝ, E)) (M := E) (j + 1)).symm.toEquiv.subsingleton

/-- The relative cohomology `H⁰(E, E ∖ 0)` vanishes. -/
theorem subsingleton_relCohomology_zero [Nontrivial E] :
    Subsingleton (relCohomology 𝓘(ℝ, E) E (puncturedSpace E : Set E) 0) := by
  suffices h : ∀ z : relCohomology 𝓘(ℝ, E) E (puncturedSpace E : Set E) 0, z = 0 from
    ⟨fun x y => (h x).trans (h y).symm⟩
  intro z
  obtain ⟨f, rfl⟩ := relCocycleClass_surjective _ 0 z
  have hf0 : smoothCoboundary 0 ((f : relCochains 𝓘(ℝ, E) (puncturedSpace E : Set E) 0) :
      SmoothCochain 𝓘(ℝ, E) E 0) = 0 :=
    congrArg Subtype.val (mem_relCocycles.1 f.2)
  have hconst := smoothCocycle_zero_eq_const_of_contraction contMDiff_smul_contraction
    (c := (0 : E)) (fun x => zero_smul ℝ x) (fun x => one_smul ℝ x) _ hf0
  obtain ⟨a, ha⟩ := exists_ne (0 : E)
  have hA := (f : relCochains 𝓘(ℝ, E) (puncturedSpace E : Set E) 0).2
    (SmoothSimplex.const a 0) (fun _ => ha)
  have hval : ((f : relCochains 𝓘(ℝ, E) (puncturedSpace E : Set E) 0) :
      SmoothCochain 𝓘(ℝ, E) E 0) = 0 := by
    rw [hconst]
    funext σ
    have h2 := congrFun hconst (SmoothSimplex.const a 0)
    rw [hA] at h2
    exact h2.symm
  have hf : f = 0 := Subtype.ext (Subtype.ext hval)
  rw [hf, map_zero]

/-- The relative homology `H₀(E, E ∖ 0)` vanishes. -/
theorem subsingleton_relHomology_zero [Nontrivial E] :
    Subsingleton (relHomology 𝓘(ℝ, E) E (puncturedSpace E : Set E) 0) := by
  have := subsingleton_relCohomology_zero (E := E)
  exact subsingleton_of_subsingleton_dual
    (relKroneckerPairingEquiv (I := 𝓘(ℝ, E)) (M := E) (puncturedSpace E : Set E)
      0).symm.toEquiv.subsingleton

variable [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
theorem surjective_homologyMap_openInclusionHom_zero [Nontrivial E] :
    Function.Surjective
      (HomologicalComplex.homologyMap (openInclusionHom 𝓘(ℝ, E) (puncturedSpace E)) 0).hom := by
  have hex := openPair_exact_middle (I := 𝓘(ℝ, E)) (M := E) (puncturedSpace E) 0
  rw [ShortComplex.moduleCat_exact_iff_range_eq_ker] at hex
  have := subsingleton_relHomology_zero (E := E)
  rw [← LinearMap.range_eq_top]
  exact hex.trans (LinearMap.ker_eq_top.2 (Subsingleton.elim _ _))

omit [FiniteDimensional ℝ E] in
theorem injective_relConnectingOpen (k : ℕ) :
    Function.Injective (relConnectingOpen 𝓘(ℝ, E) (puncturedSpace E) k).hom := by
  have hex := openPair_exact_relative (I := 𝓘(ℝ, E)) (M := E) (puncturedSpace E) k
  rw [ShortComplex.moduleCat_exact_iff_range_eq_ker] at hex
  have := subsingleton_homology_space (E := E) k
  rw [← LinearMap.ker_eq_bot]
  exact hex.symm.trans (LinearMap.range_eq_bot.2 (Subsingleton.elim _ _))

omit [FiniteDimensional ℝ E] in
theorem range_relConnectingOpen (k : ℕ) :
    LinearMap.range (relConnectingOpen 𝓘(ℝ, E) (puncturedSpace E) k).hom =
      LinearMap.ker
        (HomologicalComplex.homologyMap (openInclusionHom 𝓘(ℝ, E) (puncturedSpace E)) k).hom := by
  have hex := openPair_exact_connecting (I := 𝓘(ℝ, E)) (M := E) (puncturedSpace E) k
  rw [ShortComplex.moduleCat_exact_iff_range_eq_ker] at hex
  exact hex

/-- **The local smooth singular homology of `E` at `0`**: for `dim E = m + 1`, the relative
homology `H_k(E, E ∖ 0)` is finite-dimensional, of dimension `1` in degree `k = m + 1` and `0`
otherwise. -/
theorem relHomology_puncturedSpace {m : ℕ} (hE : Module.finrank ℝ E = m + 1) (k : ℕ) :
    FiniteDimensional ℝ (relHomology 𝓘(ℝ, E) E (puncturedSpace E : Set E) k) ∧
      Module.finrank ℝ (relHomology 𝓘(ℝ, E) E (puncturedSpace E : Set E) k) =
        if k = m + 1 then 1 else 0 := by
  have : Nontrivial E := (Module.finrank_pos_iff (R := ℝ)).1 (by rw [hE]; omega)
  have hA : ∀ j, FiniteDimensional ℝ ((smoothChainComplex 𝓘(ℝ, E) (puncturedSpace E)).homology j) ∧
      Module.finrank ℝ ((smoothChainComplex 𝓘(ℝ, E) (puncturedSpace E)).homology j) =
        sphereBetti m j := fun j => homology_puncturedSpace hE j
  match k with
  | 0 =>
    have := subsingleton_relHomology_zero (E := E)
    refine ⟨inferInstance, ?_⟩
    rw [Module.finrank_zero_of_subsingleton]
    simp
  | 1 =>
    have := (hA 0).1
    have hinj := injective_relConnectingOpen (E := E) 0
    refine ⟨Module.Finite.of_injective _ hinj, ?_⟩
    have hsurj := surjective_homologyMap_openInclusionHom_zero (E := E)
    have h1 := LinearMap.finrank_range_add_finrank_ker
      (HomologicalComplex.homologyMap (openInclusionHom 𝓘(ℝ, E) (puncturedSpace E)) 0).hom
    rw [LinearMap.range_eq_top.2 hsurj, finrank_top, ← range_relConnectingOpen,
      LinearMap.finrank_range_of_inj hinj, (hA 0).2] at h1
    have h0 : Module.finrank ℝ ((smoothChainComplex 𝓘(ℝ, E) E).homology 0) = 1 :=
      (homology_space (E := E) 0).2
    rw [h0] at h1
    cases m with
    | zero => simp [sphereBetti] at h1 ⊢; omega
    | succ m => simp [sphereBetti] at h1 ⊢; omega
  | j + 2 =>
    have := (hA (j + 1)).1
    have := subsingleton_homology_space (E := E) j
    have hbij : Function.Bijective (relConnectingOpen 𝓘(ℝ, E) (puncturedSpace E) (j + 1)).hom := by
      refine ⟨injective_relConnectingOpen (j + 1), ?_⟩
      rw [← LinearMap.range_eq_top, range_relConnectingOpen]
      exact LinearMap.ker_eq_top.2 (Subsingleton.elim _ _)
    let e := LinearEquiv.ofBijective _ hbij
    refine ⟨e.symm.finiteDimensional, ?_⟩
    rw [e.finrank_eq, (hA (j + 1)).2]
    cases m with
    | zero => simp [sphereBetti]
    | succ m => simp [sphereBetti]

/-- **The local smooth singular homology of `E` at `0` is one-dimensional**:
`H_n(E, E ∖ 0) ≃ ℝ` for `n = dim E ≥ 1`. -/
noncomputable def relHomologyPuncturedEquiv {m : ℕ} (hE : Module.finrank ℝ E = m + 1) :
    relHomology 𝓘(ℝ, E) E (puncturedSpace E : Set E) (m + 1) ≃ₗ[ℝ] ℝ :=
  have := (relHomology_puncturedSpace hE (m + 1)).1
  LinearEquiv.ofFinrankEq _ _ (by
    rw [(relHomology_puncturedSpace hE (m + 1)).2, Module.finrank_self]
    simp)

end Relative

end IndexTheory.DeRham
