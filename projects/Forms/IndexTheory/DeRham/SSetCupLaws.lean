import IndexTheory.DeRham.SSetCupProduct

/-! # Associativity and unit of the real simplicial cup product

The subinterval maps compose by adding their offsets. These identities prove associativity
and the constant-one unit for the existing Alexander–Whitney product, both on real simplicial
cochains and on their cohomology. All statements apply to arbitrary simplicial sets.
-/

noncomputable section

open CategoryTheory
open scoped Simplicial

namespace IndexTheory.DeRham

universe u

private theorem subinterval_comp_subinterval {N s t a b : ℕ}
    (h₁ : t + a ≤ b) (h₂ : s + b ≤ N) :
    SimplexCategory.subinterval t a h₁ ≫ SimplexCategory.subinterval s b h₂ =
      SimplexCategory.subinterval (s + t) a (by omega) := by
  ext m
  change (m.val + t) + s = m.val + (s + t)
  omega

private theorem subinterval_zero_self (N : ℕ) :
    SimplexCategory.subinterval 0 N (by omega) = 𝟙 ⦋N⦌ := by
  ext m
  rfl

variable {X : SSet.{u}}

/-- Taking consecutive sub-simplices adds the offsets. -/
theorem ssetSub_sub {N : ℕ} (σ : X _⦋N⦌) (s t a b v : ℕ)
    (hv : s + t = v) (h₁ : t + a ≤ b) (h₂ : s + b ≤ N) :
    ssetSub (ssetSub σ s b h₂) t a h₁ = ssetSub σ v a (by omega) := by
  subst v
  have hc := congrArg (fun θ : ⦋a⦌ ⟶ ⦋N⦌ => X.map θ.op σ)
    (subinterval_comp_subinterval h₁ h₂)
  simpa only [ssetSub, op_comp, Functor.map_comp, types_comp_apply] using hc

/-- The sub-simplex containing all vertices is the original simplex. -/
@[simp] theorem ssetSub_zero_self {N : ℕ} (σ : X _⦋N⦌) :
    ssetSub σ 0 N (by omega) = σ := by
  rw [ssetSub, subinterval_zero_self, op_id]
  exact congrArg (fun f : X _⦋N⦌ ⟶ X _⦋N⦌ => f σ) (X.map_id _)

/-- Associativity of the Alexander–Whitney cup product, with a common target degree. -/
theorem ssetCupTo_assoc (p q r M₁ M₂ N : ℕ) (h₁ : p + q = M₁) (h₂ : q + r = M₂)
    (h₃ : M₁ + r = N) (h₄ : p + M₂ = N) (f : SSetCochain X p)
    (g : SSetCochain X q) (h : SSetCochain X r) :
    ssetCupTo N h₃ (ssetCupTo M₁ h₁ f g) h =
      ssetCupTo N h₄ f (ssetCupTo M₂ h₂ g h) := by
  subst h₁ h₂ h₃
  funext σ
  simp only [ssetCupTo_apply]
  rw [ssetSub_sub σ 0 0 p (p + q) 0 (by omega) (by omega) (by omega),
    ssetSub_sub σ 0 p q (p + q) p (by omega) (by omega) (by omega),
    ssetSub_sub σ p 0 q (q + r) p (by omega) (by omega) (by omega),
    ssetSub_sub σ p q r (q + r) (p + q) (by omega) (by omega) (by omega)]
  exact mul_assoc _ _ _

variable (X) in
/-- The constant-one simplicial cochain in degree zero. -/
def ssetCochainOne : SSetCochain X 0 := fun _ => 1

/-- The constant-one zero-cochain is closed. -/
theorem ssetCoboundary_one : ssetCoboundary X 0 (ssetCochainOne X) = 0 := by
  funext σ
  rw [ssetCoboundary_apply, Fin.sum_univ_two]
  simp [ssetCochainOne]

/-- The constant-one zero-cochain is a left unit for the cup product. -/
theorem ssetCupTo_one_left (q : ℕ) (g : SSetCochain X q) :
    ssetCupTo q (zero_add q) (ssetCochainOne X) g = g := by
  funext σ
  rw [ssetCupTo_apply, ssetSub_zero_self]
  exact one_mul _

/-- The constant-one zero-cochain is a right unit for the cup product. -/
theorem ssetCupTo_one_right (p : ℕ) (f : SSetCochain X p) :
    ssetCupTo p (add_zero p) f (ssetCochainOne X) = f := by
  funext σ
  rw [ssetCupTo_apply, ssetSub_zero_self]
  exact mul_one _

/-- Associativity of the cup product on real simplicial cohomology. -/
theorem ssetCohomologyCup_assoc (p q r M₁ M₂ N : ℕ) (h₁ : p + q = M₁)
    (h₂ : q + r = M₂) (h₃ : M₁ + r = N) (h₄ : p + M₂ = N)
    (x : ssetCohomology X p) (y : ssetCohomology X q) (z : ssetCohomology X r) :
    ssetCohomologyCup X M₁ r N h₃ (ssetCohomologyCup X p q M₁ h₁ x y) z =
      ssetCohomologyCup X p M₂ N h₄ x (ssetCohomologyCup X q r M₂ h₂ y z) := by
  obtain ⟨α, rfl⟩ := ssetCocycleClass_surjective p x
  obtain ⟨β, rfl⟩ := ssetCocycleClass_surjective q y
  obtain ⟨γ, rfl⟩ := ssetCocycleClass_surjective r z
  simp only [ssetCohomologyCup_ssetCocycleClass]
  congr 1
  exact Subtype.ext (ssetCupTo_assoc p q r M₁ M₂ N h₁ h₂ h₃ h₄ _ _ _)

variable (X) in
/-- The unit of real simplicial cohomology, represented by the constant-one zero-cochain. -/
def ssetCohomologyOne : ssetCohomology X 0 :=
  ssetCocycleClass 0 ⟨ssetCochainOne X, LinearMap.mem_ker.2 ssetCoboundary_one⟩

/-- The constant-one class is a left unit for the cohomology cup product. -/
theorem ssetCohomologyCup_one_left (q : ℕ) (x : ssetCohomology X q) :
    ssetCohomologyCup X 0 q q (zero_add q) (ssetCohomologyOne X) x = x := by
  obtain ⟨β, rfl⟩ := ssetCocycleClass_surjective q x
  rw [ssetCohomologyOne, ssetCohomologyCup_ssetCocycleClass]
  congr 1
  exact Subtype.ext (ssetCupTo_one_left q _)

/-- The constant-one class is a right unit for the cohomology cup product. -/
theorem ssetCohomologyCup_one_right (p : ℕ) (x : ssetCohomology X p) :
    ssetCohomologyCup X p 0 p (add_zero p) x (ssetCohomologyOne X) = x := by
  obtain ⟨α, rfl⟩ := ssetCocycleClass_surjective p x
  rw [ssetCohomologyOne, ssetCohomologyCup_ssetCocycleClass]
  congr 1
  exact Subtype.ext (ssetCupTo_one_right p _)

end IndexTheory.DeRham
