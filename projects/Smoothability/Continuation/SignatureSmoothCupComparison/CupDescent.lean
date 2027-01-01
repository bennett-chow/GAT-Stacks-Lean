import Continuation.SignatureSmoothCupComparison.CupBoundary
import Continuation.SignatureSmoothHomology.Duality

/-! The bilinear Alexander–Whitney cup product on actual smooth cohomology classes. -/

noncomputable section
open Manifold CategoryTheory
open scoped Manifold ContDiff Simplicial
namespace IndexTheory.DeRham

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- The cup product of cocycles, as a bilinear map of the cocycle submodules. -/
def cocycleCup (p q N : ℕ) (hN : p + q = N) :
    (smoothCoboundary (I := I) (M := M) p).ker →ₗ[ℝ]
      (smoothCoboundary (I := I) (M := M) q).ker →ₗ[ℝ]
        (smoothCoboundary (I := I) (M := M) N).ker :=
  LinearMap.mk₂ ℝ
    (fun α β => ⟨cupTo N hN (α : SmoothCochain I M p) (β : SmoothCochain I M q),
      LinearMap.mem_ker.2 (cupTo_cocycle p q N hN _ _ (LinearMap.mem_ker.1 α.2)
        (LinearMap.mem_ker.1 β.2))⟩)
    (fun α₁ α₂ β => Subtype.ext (by simp))
    (fun c α β => Subtype.ext (by simp))
    (fun α β₁ β₂ => Subtype.ext (by simp))
    (fun c α β => Subtype.ext (by simp))

theorem cocycleCup_coe (p q N : ℕ) (hN : p + q = N)
    (α : (smoothCoboundary (I := I) (M := M) p).ker)
    (β : (smoothCoboundary (I := I) (M := M) q).ker) :
    (cocycleCup p q N hN α β : SmoothCochain I M N) =
      cupTo N hN (α : SmoothCochain I M p) (β : SmoothCochain I M q) :=
  rfl

private theorem coe_zero_of_smoothCocycleClass_zero
    (α : (smoothCoboundary (I := I) (M := M) 0).ker) (h : smoothCocycleClass 0 α = 0) :
    (α : SmoothCochain I M 0) = 0 :=
  eq_zero_of_forall_cycles_zero _ ((smoothCocycleClass_eq_zero_iff_forall_cycles 0 α).mp h)

private theorem cocycleCup_class_left (p q N : ℕ) (hN : p + q = N)
    (α : (smoothCoboundary (I := I) (M := M) p).ker) (hα : smoothCocycleClass p α = 0)
    (β : (smoothCoboundary (I := I) (M := M) q).ker) :
    smoothCocycleClass N (cocycleCup p q N hN α β) = 0 := by
  cases p with
  | zero =>
    have hα0 : (α : SmoothCochain I M 0) = 0 := coe_zero_of_smoothCocycleClass_zero α hα
    have h0 : cocycleCup 0 q N hN α β = 0 := Subtype.ext (by simp [cocycleCup_coe, hα0])
    rw [h0, map_zero]
  | succ p =>
    obtain ⟨γ, hγ⟩ := (smoothCocycleClass_eq_iff p α 0).1 (by rw [hα, map_zero])
    obtain ⟨N', rfl⟩ : ∃ N', N = N' + 1 := ⟨p + q, by omega⟩
    have hβ : smoothCoboundary q (β : SmoothCochain I M q) = 0 := LinearMap.mem_ker.1 β.2
    have hα' : (α : SmoothCochain I M (p + 1)) = smoothCoboundary p γ := by
      rw [hγ, ZeroMemClass.coe_zero, sub_zero]
    have key : cocycleCup (p + 1) q (N' + 1) hN α β =
        ⟨smoothCoboundary N' (cupTo N' (by omega) γ (β : SmoothCochain I M q)),
          LinearMap.mem_ker.2 (smoothCoboundary_smoothCoboundary _ _)⟩ := by
      apply Subtype.ext
      rw [cocycleCup_coe, hα']
      exact cupTo_coboundary_left p q N' (by omega) γ _ hβ
    rw [key]
    exact smoothCocycleClass_coboundary N' _

private theorem cocycleCup_class_right (p q N : ℕ) (hN : p + q = N)
    (α : (smoothCoboundary (I := I) (M := M) p).ker)
    (β : (smoothCoboundary (I := I) (M := M) q).ker) (hβ : smoothCocycleClass q β = 0) :
    smoothCocycleClass N (cocycleCup p q N hN α β) = 0 := by
  cases q with
  | zero =>
    have hβ0 : (β : SmoothCochain I M 0) = 0 := coe_zero_of_smoothCocycleClass_zero β hβ
    have h0 : cocycleCup p 0 N hN α β = 0 := Subtype.ext (by simp [cocycleCup_coe, hβ0])
    rw [h0, map_zero]
  | succ q =>
    obtain ⟨γ, hγ⟩ := (smoothCocycleClass_eq_iff q β 0).1 (by rw [hβ, map_zero])
    obtain ⟨N', rfl⟩ : ∃ N', N = N' + 1 := ⟨p + q, by omega⟩
    have hα : smoothCoboundary p (α : SmoothCochain I M p) = 0 := LinearMap.mem_ker.1 α.2
    have hβ' : (β : SmoothCochain I M (q + 1)) = smoothCoboundary q γ := by
      rw [hγ, ZeroMemClass.coe_zero, sub_zero]
    have key : cocycleCup p (q + 1) (N' + 1) hN α β =
        (-1 : ℝ) ^ p •
          ⟨smoothCoboundary N' (cupTo N' (by omega) (α : SmoothCochain I M p) γ),
            LinearMap.mem_ker.2 (smoothCoboundary_smoothCoboundary _ _)⟩ := by
      apply Subtype.ext
      rw [cocycleCup_coe, Submodule.coe_smul, hβ']
      exact cupTo_coboundary_right p q N' (by omega) _ hα γ
    rw [key, map_smul, smoothCocycleClass_coboundary, smul_zero]

/-- Descend a bilinear map along two surjective linear maps. -/
private def bilinDescend {A B A' B' C : Type*} [AddCommGroup A] [Module ℝ A] [AddCommGroup B]
    [Module ℝ B] [AddCommGroup A'] [Module ℝ A'] [AddCommGroup B'] [Module ℝ B']
    [AddCommGroup C] [Module ℝ C]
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

private theorem bilinDescend_apply {A B A' B' C : Type*} [AddCommGroup A] [Module ℝ A]
    [AddCommGroup B] [Module ℝ B] [AddCommGroup A'] [Module ℝ A'] [AddCommGroup B']
    [Module ℝ B'] [AddCommGroup C] [Module ℝ C]
    (πA : A →ₗ[ℝ] A') (hA : Function.Surjective πA) (πB : B →ₗ[ℝ] B')
    (hB : Function.Surjective πB) (L : A →ₗ[ℝ] B →ₗ[ℝ] C)
    (h1 : ∀ a, πA a = 0 → ∀ b, L a b = 0) (h2 : ∀ b, πB b = 0 → ∀ a, L a b = 0) (a : A) (b : B) :
    bilinDescend πA hA πB hB L h1 h2 (πA a) (πB b) = L a b := by
  simp only [bilinDescend, LinearMap.comp_apply, LinearMap.compl₂_apply, LinearEquiv.coe_coe,
    LinearMap.quotKerEquivOfSurjective_symm_apply, LinearMap.flip_apply, Submodule.liftQ_apply]

/-- The cup product on smooth singular cohomology, `H^p × H^q → H^N` for `p + q = N`,
induced by the cup product of cocycles. -/
def smoothCohomologyCup (p q N : ℕ) (hN : p + q = N) :
    smoothSingularCohomology I M p →ₗ[ℝ] smoothSingularCohomology I M q →ₗ[ℝ]
      smoothSingularCohomology I M N :=
  bilinDescend (smoothCocycleClass p) (smoothCocycleClass_surjective p)
    (smoothCocycleClass q) (smoothCocycleClass_surjective q)
    ((cocycleCup p q N hN).compr₂ (smoothCocycleClass N))
    (fun α hα β => cocycleCup_class_left p q N hN α hα β)
    (fun β hβ α => cocycleCup_class_right p q N hN α β hβ)

/-- The defining property: the cup product of the classes of two cocycles is the class of
their cup product. -/
theorem smoothCohomologyCup_smoothCocycleClass (p q N : ℕ) (hN : p + q = N)
    (α : (smoothCoboundary (I := I) (M := M) p).ker)
    (β : (smoothCoboundary (I := I) (M := M) q).ker) :
    smoothCohomologyCup p q N hN (smoothCocycleClass p α) (smoothCocycleClass q β) =
      smoothCocycleClass N (cocycleCup p q N hN α β) :=
  bilinDescend_apply _ _ _ _ _ _ _ α β

/-- The cup product `H² × H² → H⁴` of smooth singular cohomology. -/
def smoothCohomologyCupTwoTwo :
    smoothSingularCohomology I M 2 →ₗ[ℝ] smoothSingularCohomology I M 2 →ₗ[ℝ]
      smoothSingularCohomology I M 4 :=
  smoothCohomologyCup 2 2 4 rfl

end IndexTheory.DeRham
