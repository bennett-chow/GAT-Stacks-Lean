import Continuation.DeterminantComparison.Topology.SimplexFaceIdentity
import Mathlib.Algebra.Homology.HomologicalComplex
import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Algebra.Category.ModuleCat.Abelian

/-! Exact original coefficient-map producer slices; source-only stage, not compiled. -/

noncomputable section
open Manifold CategoryTheory
open scoped Manifold ContDiff
namespace IndexTheory.DeRham
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

variable (I M) in
/-- Smooth singular real `k`-cochains: real functions on smooth singular `k`-simplices. -/
abbrev SmoothCochain (k : ℕ) :=
  SmoothSimplex I M k → ℝ

/-- The coboundary of smooth singular cochains,
`(δ f) σ = ∑ i, (-1)^i f (σ.face i)`. -/
def smoothCoboundary (k : ℕ) : SmoothCochain I M k →ₗ[ℝ] SmoothCochain I M (k + 1) where
  toFun f σ := ∑ i : Fin (k + 2), (-1 : ℝ) ^ (i : ℕ) * f (σ.face i)
  map_add' f g := by
    funext σ
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' c f := by
    funext σ
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring

theorem smoothCoboundary_apply (k : ℕ) (f : SmoothCochain I M k)
    (σ : SmoothSimplex I M (k + 1)) :
    smoothCoboundary k f σ = ∑ i : Fin (k + 2), (-1 : ℝ) ^ (i : ℕ) * f (σ.face i) :=
  rfl

/-- The alternating double sum over faces of faces vanishes, given the face identity. -/
private theorem alternating_double_sum {k : ℕ} (F : Fin (k + 3) → Fin (k + 2) → ℝ)
    (hF : ∀ i j : Fin (k + 2), i ≤ j → F j.succ i = F i.castSucc j) :
    ∑ a : Fin (k + 3), (-1 : ℝ) ^ (a : ℕ) * ∑ b : Fin (k + 2), (-1 : ℝ) ^ (b : ℕ) * F a b
      = 0 := by
  let t : Fin (k + 3) × Fin (k + 2) → ℝ :=
    fun p => (-1 : ℝ) ^ (p.1 : ℕ) * ((-1 : ℝ) ^ (p.2 : ℕ) * F p.1 p.2)
  have hsum : ∑ a : Fin (k + 3), (-1 : ℝ) ^ (a : ℕ) *
      ∑ b : Fin (k + 2), (-1 : ℝ) ^ (b : ℕ) * F a b = ∑ p, t p := by
    rw [Fintype.sum_prod_type]
    simp only [t, Finset.mul_sum]
  rw [hsum]
  let S : Finset (Fin (k + 3) × Fin (k + 2)) := Finset.univ.filter fun p => (p.1 : ℕ) ≤ p.2
  have memS : ∀ p, p ∈ S ↔ (p.1 : ℕ) ≤ p.2 := fun p => by simp [S]
  have memSc : ∀ p, p ∈ Sᶜ ↔ (p.2 : ℕ) < p.1 := fun p => by simp [S]
  rw [← Finset.sum_add_sum_compl S, ← eq_neg_iff_add_eq_zero, ← Finset.sum_neg_distrib]
  refine Finset.sum_bij'
    (fun p hp => (p.2.succ, p.1.castLT (lt_of_le_of_lt ((memS p).1 hp) p.2.isLt)))
    (fun q hq => (q.2.castSucc, q.1.pred (Fin.ne_of_val_ne (by
      have := (memSc q).1 hq
      rw [Fin.val_zero]
      omega)))) ?_ ?_ ?_ ?_ ?_
  · intro p hp
    have := (memS p).1 hp
    rw [memSc, Fin.val_succ, Fin.val_castLT]
    omega
  · intro q hq
    have := (memSc q).1 hq
    rw [memS, Fin.val_castSucc, Fin.val_pred]
    omega
  · intro p hp
    exact Prod.ext (Fin.castSucc_castLT _ _) (Fin.pred_succ (h := Fin.succ_ne_zero _) _)
  · intro q hq
    exact Prod.ext (by simp) (Fin.castLT_castSucc _ _)
  · rintro ⟨a, b⟩ hp
    have hab : (a : ℕ) ≤ b := (memS _).1 hp
    have hle : a.castLT (lt_of_le_of_lt hab b.isLt) ≤ b := Fin.le_def.2 hab
    simp only [t]
    rw [hF _ _ hle, Fin.castSucc_castLT, Fin.val_succ, Fin.val_castLT, pow_succ]
    ring

/-- `δ ∘ δ = 0` for smooth singular cochains, pointwise. -/
theorem smoothCoboundary_smoothCoboundary (k : ℕ) (f : SmoothCochain I M k) :
    smoothCoboundary (k + 1) (smoothCoboundary k f) = 0 := by
  funext σ
  change ∑ a : Fin (k + 3), (-1 : ℝ) ^ (a : ℕ) *
      ∑ b : Fin (k + 2), (-1 : ℝ) ^ (b : ℕ) * f ((σ.face a).face b) = 0
  exact alternating_double_sum (fun a b => f ((σ.face a).face b))
    (fun i j h => by rw [SmoothSimplex.face_face σ h])

/-- `δ ∘ δ = 0` for smooth singular cochains. -/
theorem smoothCoboundary_comp_smoothCoboundary (k : ℕ) :
    smoothCoboundary (I := I) (M := M) (k + 1) ∘ₗ smoothCoboundary k = 0 :=
  LinearMap.ext fun f => smoothCoboundary_smoothCoboundary k f

/-! ### The smooth singular cochain complex and its cohomology -/

variable (I M) in
/-- The smooth singular real cochain complex of `M`. -/
def smoothCochainComplex : CochainComplex (ModuleCat ℝ) ℕ :=
  CochainComplex.of (fun k => ModuleCat.of ℝ (SmoothCochain I M k))
    (fun k => ModuleCat.ofHom (smoothCoboundary k))
    (fun k => by
      change ModuleCat.ofHom (smoothCoboundary k) ≫ ModuleCat.ofHom (smoothCoboundary (k + 1)) = 0
      rw [← ModuleCat.ofHom_comp, smoothCoboundary_comp_smoothCoboundary, ModuleCat.ofHom_zero])

theorem smoothCochainComplex_X (k : ℕ) :
    (smoothCochainComplex I M).X k = ModuleCat.of ℝ (SmoothCochain I M k) :=
  rfl

theorem smoothCochainComplex_d (k : ℕ) :
    (smoothCochainComplex I M).d k (k + 1) = ModuleCat.ofHom (smoothCoboundary k) :=
  CochainComplex.of_d (X := fun k => ModuleCat.of ℝ (SmoothCochain I M k))
    (d := fun k => ModuleCat.ofHom (smoothCoboundary k)) k

variable (I M) in
/-- Smooth singular real cohomology of `M` in degree `k`. -/
def smoothSingularCohomology (k : ℕ) : ModuleCat ℝ :=
  (smoothCochainComplex I M).homology k

/-- The cohomology class of a smooth singular cocycle. -/
def smoothCocycleClass (k : ℕ) :
    (smoothCoboundary (I := I) (M := M) k).ker →ₗ[ℝ] smoothSingularCohomology I M k := by
  let C := smoothCochainComplex I M
  let incl : ModuleCat.of ℝ (smoothCoboundary (I := I) (M := M) k).ker ⟶ C.X k :=
    ModuleCat.ofHom (smoothCoboundary k).ker.subtype
  have hi : incl ≫ C.d k (k + 1) = 0 := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro α
    change C.d k (k + 1) (α : SmoothCochain I M k) = 0
    rw [smoothCochainComplex_d]
    exact α.property
  exact ((C.liftCycles incl (k + 1) (by simp) hi) ≫ C.homologyπ k).hom

private theorem smoothCocycleClass_homologyι (k : ℕ)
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

/-- Every smooth singular cohomology class is the class of a cocycle. -/
theorem smoothCocycleClass_surjective (k : ℕ) :
    Function.Surjective (smoothCocycleClass (I := I) (M := M) k) := by
  let C := smoothCochainComplex I M
  intro η
  obtain ⟨z, hz⟩ := (ModuleCat.epi_iff_surjective (C.homologyπ k)).mp inferInstance η
  have hd : C.iCycles k z ∈ (smoothCoboundary (I := I) (M := M) k).ker := by
    have h := congrArg (fun f => f z) (C.iCycles_d k (k + 1))
    rw [smoothCochainComplex_d] at h
    exact h
  refine ⟨⟨C.iCycles k z, hd⟩, ?_⟩
  apply (ModuleCat.mono_iff_injective (C.homologyι k)).mp inferInstance
  rw [smoothCocycleClass_homologyι, ← hz]
  exact (congrArg (fun f => f z) (C.homology_π_ι k)).symm

/-- In positive degree, two cocycles have the same class exactly when their difference is a
coboundary. -/
theorem smoothCocycleClass_eq_iff (k : ℕ)
    (α β : (smoothCoboundary (I := I) (M := M) (k + 1)).ker) :
    smoothCocycleClass (k + 1) α = smoothCocycleClass (k + 1) β ↔
      ∃ γ : SmoothCochain I M k,
        smoothCoboundary k γ = (α : SmoothCochain I M (k + 1)) - β := by
  let C := smoothCochainComplex I M
  have hinj : Function.Injective (C.homologyι (k + 1)) :=
    (ModuleCat.mono_iff_injective _).mp inferInstance
  refine hinj.eq_iff.symm.trans ?_
  rw [smoothCocycleClass_homologyι, smoothCocycleClass_homologyι]
  change (C.sc (k + 1)).pOpcycles (α : SmoothCochain I M (k + 1)) =
    (C.sc (k + 1)).pOpcycles (β : SmoothCochain I M (k + 1)) ↔ _
  refine (ShortComplex.moduleCat_pOpcycles_eq_iff (C.sc (k + 1))
    (α : SmoothCochain I M (k + 1)) (β : SmoothCochain I M (k + 1))).trans ?_
  change (α : SmoothCochain I M (k + 1)) - β ∈
    (C.d ((ComplexShape.up ℕ).prev (k + 1)) (k + 1)).hom.range ↔ _
  rw [CochainComplex.prev_nat_succ, smoothCochainComplex_d]
  rfl

/-- The class of a coboundary vanishes. -/
theorem smoothCocycleClass_coboundary (k : ℕ) (γ : SmoothCochain I M k) :
    smoothCocycleClass (k + 1)
      ⟨smoothCoboundary k γ, LinearMap.mem_ker.2 (smoothCoboundary_smoothCoboundary k γ)⟩ = 0 := by
  rw [← map_zero (smoothCocycleClass (I := I) (M := M) (k + 1))]
  exact (smoothCocycleClass_eq_iff k _ 0).2 ⟨γ, by simp⟩

end IndexTheory.DeRham
