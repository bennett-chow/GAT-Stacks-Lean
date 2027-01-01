import Continuation.SignatureRealCupDescent.CupBoundary

/-! The original Alexander–Whitney product on real simplicial cohomology in every degree. -/
noncomputable section
open CategoryTheory
open scoped Simplicial
namespace IndexTheory.DeRham
universe u
variable {X : SSet.{u}}

/-- The cup product of cocycles, as a bilinear map of the cocycle submodules. -/
def ssetCocycleCup (p q N : ℕ) (hN : p + q = N) :
    (ssetCoboundary X p).ker →ₗ[ℝ] (ssetCoboundary X q).ker →ₗ[ℝ] (ssetCoboundary X N).ker :=
  LinearMap.mk₂ ℝ
    (fun α β => ⟨ssetCupTo N hN (α : SSetCochain X p) (β : SSetCochain X q),
      LinearMap.mem_ker.2 (ssetCupTo_cocycle p q N hN _ _ (LinearMap.mem_ker.1 α.2)
        (LinearMap.mem_ker.1 β.2))⟩)
    (fun α₁ α₂ β => Subtype.ext (by simp))
    (fun c α β => Subtype.ext (by simp))
    (fun α β₁ β₂ => Subtype.ext (by simp))
    (fun c α β => Subtype.ext (by simp))

theorem ssetCocycleCup_coe (p q N : ℕ) (hN : p + q = N) (α : (ssetCoboundary X p).ker)
    (β : (ssetCoboundary X q).ker) :
    (ssetCocycleCup p q N hN α β : SSetCochain X N) =
      ssetCupTo N hN (α : SSetCochain X p) (β : SSetCochain X q) :=
  rfl

private theorem ssetCocycleCup_class_left (p q N : ℕ) (hN : p + q = N)
    (α : (ssetCoboundary X p).ker) (hα : ssetCocycleClass p α = 0)
    (β : (ssetCoboundary X q).ker) :
    ssetCocycleClass N (ssetCocycleCup p q N hN α β) = 0 := by
  cases p with
  | zero =>
    have hα0 : α = 0 := ssetCocycleClass_zero_injective (hα.trans (map_zero _).symm)
    rw [hα0, map_zero, LinearMap.zero_apply, map_zero]
  | succ p =>
    obtain ⟨γ, hγ⟩ := (ssetCocycleClass_eq_iff p α 0).1 (by rw [hα, map_zero])
    obtain ⟨N', rfl⟩ : ∃ N', N = N' + 1 := ⟨p + q, by omega⟩
    have hβ : ssetCoboundary X q (β : SSetCochain X q) = 0 := LinearMap.mem_ker.1 β.2
    have hα' : (α : SSetCochain X (p + 1)) = ssetCoboundary X p γ := by
      rw [← hγ, ZeroMemClass.coe_zero, sub_zero]
    have key : ssetCocycleCup (p + 1) q (N' + 1) hN α β =
        ⟨ssetCoboundary X N' (ssetCupTo N' (by omega) γ (β : SSetCochain X q)),
          LinearMap.mem_ker.2 (ssetCoboundary_ssetCoboundary _ _)⟩ := by
      apply Subtype.ext
      rw [ssetCocycleCup_coe, hα']
      exact ssetCupTo_coboundary_left p q N' (by omega) γ _ hβ
    rw [key]
    exact ssetCocycleClass_coboundary N' _

private theorem ssetCocycleCup_class_right (p q N : ℕ) (hN : p + q = N)
    (α : (ssetCoboundary X p).ker) (β : (ssetCoboundary X q).ker)
    (hβ : ssetCocycleClass q β = 0) :
    ssetCocycleClass N (ssetCocycleCup p q N hN α β) = 0 := by
  cases q with
  | zero =>
    have hβ0 : β = 0 := ssetCocycleClass_zero_injective (hβ.trans (map_zero _).symm)
    rw [hβ0, map_zero, map_zero]
  | succ q =>
    obtain ⟨γ, hγ⟩ := (ssetCocycleClass_eq_iff q β 0).1 (by rw [hβ, map_zero])
    obtain ⟨N', rfl⟩ : ∃ N', N = N' + 1 := ⟨p + q, by omega⟩
    have hα : ssetCoboundary X p (α : SSetCochain X p) = 0 := LinearMap.mem_ker.1 α.2
    have hβ' : (β : SSetCochain X (q + 1)) = ssetCoboundary X q γ := by
      rw [← hγ, ZeroMemClass.coe_zero, sub_zero]
    have key : ssetCocycleCup p (q + 1) (N' + 1) hN α β =
        (-1 : ℝ) ^ p •
          ⟨ssetCoboundary X N' (ssetCupTo N' (by omega) (α : SSetCochain X p) γ),
            LinearMap.mem_ker.2 (ssetCoboundary_ssetCoboundary _ _)⟩ := by
      apply Subtype.ext
      rw [ssetCocycleCup_coe, Submodule.coe_smul, hβ']
      exact ssetCupTo_coboundary_right p q N' (by omega) _ hα γ
    rw [key, map_smul, ssetCocycleClass_coboundary, smul_zero]

/-- Descend a bilinear map along two surjective linear maps. -/
private def ssetBilinDescend {A B A' B' C : Type*} [AddCommGroup A] [Module ℝ A]
    [AddCommGroup B] [Module ℝ B] [AddCommGroup A'] [Module ℝ A'] [AddCommGroup B']
    [Module ℝ B'] [AddCommGroup C] [Module ℝ C]
    (πA : A →ₗ[ℝ] A') (hA : Function.Surjective πA) (πB : B →ₗ[ℝ] B')
    (hB : Function.Surjective πB) (L : A →ₗ[ℝ] B →ₗ[ℝ] C)
    (h1 : ∀ a, πA a = 0 → ∀ b, L a b = 0) (h2 : ∀ b, πB b = 0 → ∀ a, L a b = 0) :
    A' →ₗ[ℝ] B' →ₗ[ℝ] C :=
  let L1 : (A ⧸ LinearMap.ker πA) →ₗ[ℝ] B →ₗ[ℝ] C :=
    (LinearMap.ker πA).liftQ L fun a ha =>
      LinearMap.mem_ker.2 (LinearMap.ext fun b => h1 a (LinearMap.mem_ker.1 ha) b)
  let L2 : (B ⧸ LinearMap.ker πB) →ₗ[ℝ] (A ⧸ LinearMap.ker πA) →ₗ[ℝ] C :=
    (LinearMap.ker πB).liftQ L1.flip fun b hb =>
      LinearMap.mem_ker.2 (LinearMap.ext fun x => by
        obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ x
        exact h2 b (LinearMap.mem_ker.1 hb) a)
  (L2.flip.compl₂ (πB.quotKerEquivOfSurjective hB).symm.toLinearMap) ∘ₗ
    (πA.quotKerEquivOfSurjective hA).symm.toLinearMap

private theorem ssetBilinDescend_apply {A B A' B' C : Type*} [AddCommGroup A] [Module ℝ A]
    [AddCommGroup B] [Module ℝ B] [AddCommGroup A'] [Module ℝ A'] [AddCommGroup B']
    [Module ℝ B'] [AddCommGroup C] [Module ℝ C]
    (πA : A →ₗ[ℝ] A') (hA : Function.Surjective πA) (πB : B →ₗ[ℝ] B')
    (hB : Function.Surjective πB) (L : A →ₗ[ℝ] B →ₗ[ℝ] C)
    (h1 : ∀ a, πA a = 0 → ∀ b, L a b = 0) (h2 : ∀ b, πB b = 0 → ∀ a, L a b = 0) (a : A)
    (b : B) : ssetBilinDescend πA hA πB hB L h1 h2 (πA a) (πB b) = L a b := by
  simp only [ssetBilinDescend, LinearMap.comp_apply, LinearMap.compl₂_apply,
    LinearEquiv.coe_coe, LinearMap.quotKerEquivOfSurjective_symm_apply, LinearMap.flip_apply,
    Submodule.liftQ_apply]

variable (X) in
/-- The cup product on real simplicial cohomology, `H^p × H^q → H^N` for `p + q = N`. -/
def ssetCohomologyCup (p q N : ℕ) (hN : p + q = N) :
    ssetCohomology X p →ₗ[ℝ] ssetCohomology X q →ₗ[ℝ] ssetCohomology X N :=
  ssetBilinDescend (ssetCocycleClass p) (ssetCocycleClass_surjective p)
    (ssetCocycleClass q) (ssetCocycleClass_surjective q)
    ((ssetCocycleCup p q N hN).compr₂ (ssetCocycleClass N))
    (fun α hα β => ssetCocycleCup_class_left p q N hN α hα β)
    (fun β hβ α => ssetCocycleCup_class_right p q N hN α β hβ)

/-- The cup product of the classes of two cocycles is the class of their cup product. -/
theorem ssetCohomologyCup_ssetCocycleClass (p q N : ℕ) (hN : p + q = N)
    (α : (ssetCoboundary X p).ker) (β : (ssetCoboundary X q).ker) :
    ssetCohomologyCup X p q N hN (ssetCocycleClass p α) (ssetCocycleClass q β) =
      ssetCocycleClass N (ssetCocycleCup p q N hN α β) :=
  ssetBilinDescend_apply _ _ _ _ _ _ _ α β

end IndexTheory.DeRham
