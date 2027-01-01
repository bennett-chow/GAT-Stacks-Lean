/- Selected original producer at IndexTheory 1e3d52bee7b706c1837b2b17510d2269b178a252.
Import and receiving API adaptations are recorded separately. -/

import Continuation.DeterminantThom.Topology.Homology.CochainPairGluing

/-! # CochainPairUniqueness
Original integral Thom producer dependency on the actual carriers. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace IndexTheory.Index.CochainPairUniqueness
open CategoryTheory CategoryTheory.Limits HomologicalComplex CochainPairGluing
universe u

/-- Cohomology retains the actual binary decomposition, with no Künneth
hypothesis or substituted product model. -/
theorem pairClass_eta (P Q : Complex.{u}) (n : ℕ) (z : (P ⊞ Q).homology n) :
    pairClass P Q n (homologyMap (biprod.fst : P ⊞ Q ⟶ P) n z) (homologyMap (biprod.snd : P ⊞ Q
      ⟶ Q) n z) = z := by
  dsimp only [pairClass]
  change (homologyMap (biprod.fst : P ⊞ Q ⟶ P) n ≫ homologyMap biprod.inl n) z +
    (homologyMap (biprod.snd : P ⊞ Q ⟶ Q) n ≫ homologyMap biprod.inr n) z = z
  rw [← homologyMap_comp, ← homologyMap_comp]
  change (homologyMap ((biprod.fst : P ⊞ Q ⟶ P) ≫ (biprod.inl : P ⟶ P ⊞ Q)) n +
    homologyMap ((biprod.snd : P ⊞ Q ⟶ Q) ≫ (biprod.inr : Q ⟶ P ⊞ Q)) n) z = z
  rw [← homologyMap_add, biprod.total, homologyMap_id]
  rfl

/-- The two actual projection maps jointly detect cohomology classes. -/
theorem ext (P Q : Complex.{u}) (n : ℕ) (x y : (P ⊞ Q).homology n)
    (hp : homologyMap (biprod.fst : P ⊞ Q ⟶ P) n x = homologyMap (biprod.fst : P ⊞ Q ⟶ P) n y)
    (hq : homologyMap (biprod.snd : P ⊞ Q ⟶ Q) n x = homologyMap (biprod.snd : P ⊞ Q ⟶ Q) n y)
      : x = y := by
  rw [← pairClass_eta P Q n x, hp, hq, pairClass_eta]

/-- The precise lower-degree overlap vanishing implies uniqueness of the
original global class. It is retained explicitly and is not inferred from
fiberwise normalization or contractible local charts. -/
theorem unique (S : ShortComplex Complex.{u}) (hS : S.ShortExact)
    {G P Q T : Complex.{u}} (c : G ⟶ S.X₁) [QuasiIso c]
    (m : S.X₂ ≅ P ⊞ Q) (t : S.X₃ ≅ T) (p : G ⟶ P) (q : G ⟶ Q)
    (hp : c ≫ S.f ≫ m.hom ≫ biprod.fst = p)
    (hq : c ≫ S.f ≫ m.hom ≫ biprod.snd = q)
    (n : ℕ) (hT : IsZero (T.homology n))
    (x y : G.homology (n + 1))
    (hpx : homologyMap p (n + 1) x = homologyMap p (n + 1) y)
    (hqx : homologyMap q (n + 1) x = homologyMap q (n + 1) y) : x = y := by
  have hzero : IsZero (S.X₃.homology n) :=
    hT.of_iso ((homologyFunctor (ModuleCat.{u} ℤ) (.up ℕ) n).mapIso t)
  have hδ : hS.δ n (n + 1) rfl = 0 := hzero.eq_zero_of_src _
  let : Mono (homologyMap S.f (n + 1)) := (hS.homology_exact₁ n (n + 1) rfl).mono_g hδ
  apply (ModuleCat.mono_iff_injective (homologyMap c (n + 1))).1 inferInstance
  apply (ModuleCat.mono_iff_injective (homologyMap S.f (n + 1))).1 inferInstance
  apply (ModuleCat.mono_iff_injective (homologyMap m.hom (n + 1))).1 inferInstance
  apply ext P Q (n + 1)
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

end IndexTheory.Index.CochainPairUniqueness
