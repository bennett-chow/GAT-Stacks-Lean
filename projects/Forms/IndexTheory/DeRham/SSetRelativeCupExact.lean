import IndexTheory.DeRham.SSetRelativeCohomology

/-! # Exactness of the relative cup product

If a relative cohomology class vanishes in absolute cohomology, cupping it with the absolute
image of another relative class is zero in relative cohomology. The primitive is the cup
product of an absolute primitive and the second relative cocycle.
-/

noncomputable section

open CategoryTheory
open scoped Simplicial

namespace IndexTheory.DeRham

universe u

/-- An absolute cochain cupped with a relative cochain is relative. -/
def ssetAbsoluteRelativeCupTo (P : SSetPair.{u}) (p q N : ℕ) (hN : p + q = N) :
    SSetCochain P.right p →ₗ[ℝ] ssetRelativeCochains P q →ₗ[ℝ] ssetRelativeCochains P N :=
  LinearMap.mk₂ ℝ (fun f g => ⟨ssetCupTo N hN f g.val, by
    rw [mem_ssetRelativeCochains, ← ssetCupTo_ssetCochainPullback,
      (mem_ssetRelativeCochains P q g).mp g.2, map_zero]⟩)
    (fun _ _ _ => Subtype.ext (by simp)) (fun _ _ _ => Subtype.ext (by simp))
    (fun _ _ _ => Subtype.ext (by simp)) (fun _ _ _ => Subtype.ext (by simp))

theorem ssetAbsoluteRelativeCupTo_coe (P : SSetPair.{u}) (p q N : ℕ) (hN : p + q = N)
    (f : SSetCochain P.right p) (g : ssetRelativeCochains P q) :
    (ssetAbsoluteRelativeCupTo P p q N hN f g : SSetCochain P.right N) =
      ssetCupTo N hN f g.val := rfl

/-- The Leibniz rule also preserves the relative condition in the second factor. -/
theorem ssetRelativeCoboundary_absoluteRelativeCup (P : SSetPair.{u}) (p q N : ℕ)
    (hN : p + q = N) (f : SSetCochain P.right p) (g : ssetRelativeCochains P q) :
    ssetRelativeCoboundary P N (ssetAbsoluteRelativeCupTo P p q N hN f g) =
      ssetAbsoluteRelativeCupTo P (p + 1) q (N + 1) (by omega)
        (ssetCoboundary P.right p f) g +
      (-1 : ℝ) ^ p • ssetAbsoluteRelativeCupTo P p (q + 1) (N + 1) (by omega)
        f (ssetRelativeCoboundary P q g) :=
  Subtype.ext (ssetCoboundary_ssetCupTo p q N hN f g.val)

/-- An absolute primitive and a relative cocycle give a relative primitive for their cup product. -/
theorem ssetAbsoluteRelativeCupTo_coboundary_left (P : SSetPair.{u}) (p q N : ℕ)
    (hN : p + q = N) (f : SSetCochain P.right p) (g : ssetRelativeCochains P q)
    (hg : ssetRelativeCoboundary P q g = 0) :
    ssetAbsoluteRelativeCupTo P (p + 1) q (N + 1) (by omega)
        (ssetCoboundary P.right p f) g =
      ssetRelativeCoboundary P N (ssetAbsoluteRelativeCupTo P p q N hN f g) := by
  rw [ssetRelativeCoboundary_absoluteRelativeCup, hg, map_zero, smul_zero, add_zero]

/-- A relative class with zero absolute image has zero relative cup product with the absolute
image of any other relative class. -/
theorem ssetRelativeCohomologyCup_eq_zero_of_toAbsolute_eq_zero_left (P : SSetPair.{u})
    (p q N : ℕ) (hN : p + q = N) (x : ssetRelativeCohomology P p)
    (hx : ssetRelativeToAbsoluteCohomology P p x = 0) (y : ssetRelativeCohomology P q) :
    ssetRelativeCohomologyCup P p q N hN x (ssetRelativeToAbsoluteCohomology P q y) = 0 := by
  obtain ⟨α, rfl⟩ := ssetRelativeCocycleClass_surjective P p x
  obtain ⟨β, rfl⟩ := ssetRelativeCocycleClass_surjective P q y
  rw [ssetRelativeToAbsoluteCohomology_class] at hx ⊢
  rw [ssetRelativeCohomologyCup_class]
  cases p with
  | zero =>
    have hα : ssetRelativeCocycleInclusion P 0 α = 0 :=
      ssetCocycleClass_zero_injective (hx.trans (map_zero _).symm)
    have hαv : α.val.val = 0 := congrArg (fun z => z.val) hα
    have hα' : α = 0 := Subtype.ext (Subtype.ext hαv)
    rw [hα', map_zero, LinearMap.zero_apply, map_zero]
  | succ p =>
    obtain ⟨γ, hγ⟩ := (ssetCocycleClass_eq_iff p (ssetRelativeCocycleInclusion P (p + 1) α) 0).mp
      (by rw [hx, map_zero])
    change α.val.val - (0 : SSetCochain P.right (p + 1)) = ssetCoboundary P.right p γ at hγ
    have hγ' : ssetCoboundary P.right p γ = α.val.val := by
      simpa only [sub_zero] using hγ.symm
    obtain ⟨N', rfl⟩ : ∃ N', N = N' + 1 := ⟨p + q, by omega⟩
    apply (ssetRelativeCocycleClass_eq_zero_iff_succ P N' _).mpr
    refine ⟨ssetAbsoluteRelativeCupTo P p q N' (by omega) γ β.val, ?_⟩
    apply Subtype.ext
    exact (ssetCupTo_coboundary_left p q N' (by omega) γ β.val.val
      (congrArg Subtype.val β.2)).symm.trans
        (congrArg (fun f => ssetCupTo (N' + 1) hN f β.val.val) hγ')

/-- Vanishing of the absolute image in the second factor also kills the relative cup product. -/
theorem ssetRelativeCohomologyCup_eq_zero_of_toAbsolute_eq_zero_right (P : SSetPair.{u})
    (p q N : ℕ) (hN : p + q = N) (x : ssetRelativeCohomology P p)
    (y : ssetRelativeCohomology P q) (hy : ssetRelativeToAbsoluteCohomology P q y = 0) :
    ssetRelativeCohomologyCup P p q N hN x (ssetRelativeToAbsoluteCohomology P q y) = 0 := by
  rw [hy, map_zero]

end IndexTheory.DeRham
