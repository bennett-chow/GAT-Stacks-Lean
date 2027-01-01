import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Homology.QuasiIso
import Mathlib.Algebra.Homology.HomologySequence
import Mathlib.Algebra.Homology.HomologicalComplexBiprod
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

/-!
# Real cochain pair detection under explicit exactness data

The algebraic gluing implication is proved for the actual cochain complexes
supplied as arguments. Producing the relative Mayer–Vietoris sequence and its
restriction identities is a separate obligation. Lower-degree overlap
vanishing is explicit; fiber normalization alone is not substituted for it.
This disjoint real-coefficient adapter follows the original Pro algebraic
argument while imposing no changes on the owner integral modules.
-/
noncomputable section
open CategoryTheory CategoryTheory.Limits HomologicalComplex
namespace IndexTheory.SpinCIndex.RealCochainPairDetection
universe u

/-- The actual two binary projections jointly detect cohomology classes. -/
theorem biprod_ext (P Q : CochainComplex (ModuleCat.{u} ℝ) ℕ) (n : ℕ)
    (x y : (P ⊞ Q).homology n)
    (hp : homologyMap (biprod.fst : P ⊞ Q ⟶ P) n x = homologyMap (biprod.fst : P ⊞ Q ⟶ P) n y)
    (hq : homologyMap (biprod.snd : P ⊞ Q ⟶ Q) n x = homologyMap (biprod.snd : P ⊞ Q ⟶ Q) n y) : x = y := by
  have heta (z : (P ⊞ Q).homology n) :
      homologyMap (biprod.inl : P ⟶ P ⊞ Q) n (homologyMap (biprod.fst : P ⊞ Q ⟶ P) n z) +
      homologyMap (biprod.inr : Q ⟶ P ⊞ Q) n (homologyMap (biprod.snd : P ⊞ Q ⟶ Q) n z) = z := by
    change (homologyMap (biprod.fst : P ⊞ Q ⟶ P) n ≫ homologyMap biprod.inl n) z +
      (homologyMap (biprod.snd : P ⊞ Q ⟶ Q) n ≫ homologyMap biprod.inr n) z = z
    rw [← homologyMap_comp, ← homologyMap_comp]
    change (homologyMap ((biprod.fst : P ⊞ Q ⟶ P) ≫ (biprod.inl : P ⟶ P ⊞ Q)) n +
      homologyMap ((biprod.snd : P ⊞ Q ⟶ Q) ≫ (biprod.inr : Q ⟶ P ⊞ Q)) n) z = z
    rw [← homologyMap_add, biprod.total, homologyMap_id]
    rfl
  rw [← heta x, hp, hq, heta]

/-- The precise algebraic implication needed for relative real Mayer–Vietoris.
All chain comparisons and restriction identities are retained as inputs. -/
theorem unique_of_exact_sequence
    (S : ShortComplex (CochainComplex (ModuleCat.{u} ℝ) ℕ)) (hS : S.ShortExact)
    {G P Q T : CochainComplex (ModuleCat.{u} ℝ) ℕ}
    (c : G ⟶ S.X₁) [QuasiIso c] (m : S.X₂ ≅ P ⊞ Q) (t : S.X₃ ≅ T)
    (p : G ⟶ P) (q : G ⟶ Q)
    (hp : c ≫ S.f ≫ m.hom ≫ biprod.fst = p)
    (hq : c ≫ S.f ≫ m.hom ≫ biprod.snd = q)
    (n : ℕ) (hT : IsZero (T.homology n))
    (x y : G.homology (n + 1))
    (hpx : homologyMap p (n + 1) x = homologyMap p (n + 1) y)
    (hqx : homologyMap q (n + 1) x = homologyMap q (n + 1) y) : x = y := by
  have hzero : IsZero (S.X₃.homology n) :=
    hT.of_iso ((homologyFunctor (ModuleCat.{u} ℝ) (.up ℕ) n).mapIso t)
  have hδ : hS.δ n (n + 1) rfl = 0 := hzero.eq_zero_of_src _
  let : Mono (homologyMap S.f (n + 1)) := (hS.homology_exact₁ n (n + 1) rfl).mono_g hδ
  apply (ModuleCat.mono_iff_injective (homologyMap c (n + 1))).1 inferInstance
  apply (ModuleCat.mono_iff_injective (homologyMap S.f (n + 1))).1 inferInstance
  apply (ModuleCat.mono_iff_injective (homologyMap m.hom (n + 1))).1 inferInstance
  apply biprod_ext P Q (n + 1)
  · have h := congrArg (fun f => homologyMap f (n + 1)) hp
    simp only [homologyMap_comp] at h
    change (homologyMap c (n + 1) ≫ homologyMap S.f (n + 1) ≫ homologyMap m.hom (n + 1) ≫
      homologyMap (biprod.fst : P ⊞ Q ⟶ P) (n + 1)) x = _
    rw [h]
    change homologyMap p (n + 1) x =
      (homologyMap c (n + 1) ≫ homologyMap S.f (n + 1) ≫ homologyMap m.hom (n + 1) ≫
        homologyMap (biprod.fst : P ⊞ Q ⟶ P) (n + 1)) y
    rw [h]
    exact hpx
  · have h := congrArg (fun f => homologyMap f (n + 1)) hq
    simp only [homologyMap_comp] at h
    change (homologyMap c (n + 1) ≫ homologyMap S.f (n + 1) ≫ homologyMap m.hom (n + 1) ≫
      homologyMap (biprod.snd : P ⊞ Q ⟶ Q) (n + 1)) x = _
    rw [h]
    change homologyMap q (n + 1) x =
      (homologyMap c (n + 1) ≫ homologyMap S.f (n + 1) ≫ homologyMap m.hom (n + 1) ≫
        homologyMap (biprod.snd : P ⊞ Q ⟶ Q) (n + 1)) y
    rw [h]
    exact hqx

end IndexTheory.SpinCIndex.RealCochainPairDetection
