import IndexTheory.Index.CochainPairUniqueness
import Mathlib.Tactic.Linter

noncomputable section
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option backward.isDefEq.respectTransparency false
namespace IndexTheory.Index.CochainPairZeroUniqueness
open CategoryTheory CategoryTheory.Limits HomologicalComplex CochainPairGluing CochainPairUniqueness
universe u

/-- Degree-zero uniqueness follows from the actual monomorphism of the
short exact cochain sequence; there is no negative-degree vanishing premise. -/
theorem unique_zero (S : ShortComplex Complex.{u}) (hS : S.ShortExact)
    {G P Q : Complex.{u}} (c : G ⟶ S.X₁) [QuasiIso c]
    (m : S.X₂ ≅ P ⊞ Q) (p : G ⟶ P) (q : G ⟶ Q)
    (hp : c ≫ S.f ≫ m.hom ≫ biprod.fst = p)
    (hq : c ≫ S.f ≫ m.hom ≫ biprod.snd = q)
    (x y : G.homology 0)
    (hpx : homologyMap p 0 x = homologyMap p 0 y)
    (hqx : homologyMap q 0 x = homologyMap q 0 y) : x = y := by
  let : Mono S.f := hS.mono_f
  let : Mono (S.f.f 0) := inferInstanceAs
    (Mono ((HomologicalComplex.eval (ModuleCat.{u} ℤ) (.up ℕ) 0).map S.f))
  let : Mono (homologyMap S.f 0) :=
    mono_homologyMap_of_mono_of_not_rel S.f 0 (by intro i; simp)
  apply (ModuleCat.mono_iff_injective (homologyMap c 0)).1 inferInstance
  apply (ModuleCat.mono_iff_injective (homologyMap S.f 0)).1 inferInstance
  apply (ModuleCat.mono_iff_injective (homologyMap m.hom 0)).1 inferInstance
  apply ext P Q 0
  · have h := congrArg (fun f => homologyMap f 0) hp
    simp only [homologyMap_comp] at h
    change (homologyMap c 0 ≫ homologyMap S.f 0 ≫ homologyMap m.hom 0 ≫
      homologyMap (biprod.fst : P ⊞ Q ⟶ P) 0) x = _
    rw [h]
    change homologyMap p 0 x =
      (homologyMap c 0 ≫ homologyMap S.f 0 ≫ homologyMap m.hom 0 ≫
        homologyMap (biprod.fst : P ⊞ Q ⟶ P) 0) y
    rw [h]
    exact hpx
  · have h := congrArg (fun f => homologyMap f 0) hq
    simp only [homologyMap_comp] at h
    change (homologyMap c 0 ≫ homologyMap S.f 0 ≫ homologyMap m.hom 0 ≫
      homologyMap (biprod.snd : P ⊞ Q ⟶ Q) 0) x = _
    rw [h]
    change homologyMap q 0 x =
      (homologyMap c 0 ≫ homologyMap S.f 0 ≫ homologyMap m.hom 0 ≫
        homologyMap (biprod.snd : P ⊞ Q ⟶ Q) 0) y
    rw [h]
    exact hqx

end IndexTheory.Index.CochainPairZeroUniqueness
#lint- only unusedArguments simpNF checkType synTaut
