/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.RelativeCohomologyRestriction
public import Mathlib.CategoryTheory.Abelian.DiagramLemmas.Four
/-! # Low-degree relative homology comparison across actual Mayer–Vietoris squares. -/
public section
open CategoryTheory Limits ComposableArrows Abelian
noncomputable section
universe w
namespace Smoothability
variable {k : Type w} [CommRing k] (R : ModuleCat.{w} k)
  {P₁ P₂ P₃ P₄ Q₁ Q₂ Q₃ Q₄ : SSetPair.{w}}
  {t : P₁ ⟶ P₂} {l : P₁ ⟶ P₃} {r : P₂ ⟶ P₄} {b : P₃ ⟶ P₄}
  {t' : Q₁ ⟶ Q₂} {l' : Q₁ ⟶ Q₃} {r' : Q₂ ⟶ Q₄} {b' : Q₃ ⟶ Q₄}
  (sqL : IsPushout t.left l.left r.left b.left) [Mono t.left]
  (sqR : IsPushout t.right l.right r.right b.right) [Mono t.right]
  (sqL' : IsPushout t'.left l'.left r'.left b'.left) [Mono t'.left]
  (sqR' : IsPushout t'.right l'.right r'.right b'.right) [Mono t'.right]
  (φ₁ : P₁ ⟶ Q₁) (φ₂ : P₂ ⟶ Q₂) (φ₃ : P₃ ⟶ Q₃) (φ₄ : P₄ ⟶ Q₄)
  (ht : t ≫ φ₂ = φ₁ ≫ t') (hl : l ≫ φ₃ = φ₁ ≫ l')
  (hr : r ≫ φ₄ = φ₂ ≫ r') (hb : b ≫ φ₄ = φ₃ ≫ b')

include sqL sqR sqL' sqR' ht hl hr hb

theorem isIso_relativeHomologyMap_of_mayerVietoris (n : ℕ)
    (h₁ : ∀ q ≤ n, IsIso (SSetPair.homologyMap φ₁ R q))
    (h₂ : ∀ q ≤ n, IsIso (SSetPair.homologyMap φ₂ R q))
    (h₃ : ∀ q ≤ n, IsIso (SSetPair.homologyMap φ₃ R q)) :
    IsIso (SSetPair.homologyMap φ₄ R n) := by
  cases n with
  | zero =>
    have := h₁ 0 (by omega)
    have := h₂ 0 (by omega)
    have := h₃ 0 (by omega)
    let ψ : mk₂ (SSetPair.mayerVietorisToBiprod R t l 0)
        (SSetPair.mayerVietorisFromBiprod R r b 0) ⟶
      mk₂ (SSetPair.mayerVietorisToBiprod R t' l' 0)
        (SSetPair.mayerVietorisFromBiprod R r' b' 0) := homMk₂ (SSetPair.homologyMap φ₁ R 0)
      (biprod.map (SSetPair.homologyMap φ₂ R 0) (SSetPair.homologyMap φ₃ R 0))
      (SSetPair.homologyMap φ₄ R 0)
      (SSetPair.mayerVietorisToBiprod_naturality R φ₁ φ₂ φ₃ ht hl 0)
      (SSetPair.mayerVietorisFromBiprod_naturality R φ₂ φ₃ φ₄ hr hb 0)
    apply isIso_of_epi_of_isIso ψ
      (SSetPair.mayerVietoris_exact₂ R sqL sqR 0).exact_toComposableArrows
      (SSetPair.mayerVietoris_exact₂ R sqL' sqR' 0).exact_toComposableArrows
      (SSetPair.epi_mayerVietorisFromBiprod_zero R sqL sqR)
      (SSetPair.epi_mayerVietorisFromBiprod_zero R sqL' sqR')
    · change Epi (SSetPair.homologyMap φ₁ R 0)
      infer_instance
    · change IsIso (biprod.map (SSetPair.homologyMap φ₂ R 0)
        (SSetPair.homologyMap φ₃ R 0))
      exact (biprod.mapIso (asIso (SSetPair.homologyMap φ₂ R 0))
        (asIso (SSetPair.homologyMap φ₃ R 0))).isIso_hom
  | succ q =>
    have := h₁ (q + 1) (by omega)
    have := h₂ (q + 1) (by omega)
    have := h₃ (q + 1) (by omega)
    have := h₁ q (by omega)
    have := h₂ q (by omega)
    have := h₃ q (by omega)
    let ψ : mk₄ (SSetPair.mayerVietorisToBiprod R t l (q + 1))
        (SSetPair.mayerVietorisFromBiprod R r b (q + 1))
        (SSetPair.mayerVietorisδ R sqL sqR (q + 1) q rfl)
        (SSetPair.mayerVietorisToBiprod R t l q) ⟶
      mk₄ (SSetPair.mayerVietorisToBiprod R t' l' (q + 1))
        (SSetPair.mayerVietorisFromBiprod R r' b' (q + 1))
        (SSetPair.mayerVietorisδ R sqL' sqR' (q + 1) q rfl)
        (SSetPair.mayerVietorisToBiprod R t' l' q) := homMk₄ (SSetPair.homologyMap φ₁ R (q + 1))
      (biprod.map (SSetPair.homologyMap φ₂ R (q + 1)) (SSetPair.homologyMap φ₃ R (q + 1)))
      (SSetPair.homologyMap φ₄ R (q + 1)) (SSetPair.homologyMap φ₁ R q)
      (biprod.map (SSetPair.homologyMap φ₂ R q) (SSetPair.homologyMap φ₃ R q))
      (SSetPair.mayerVietorisToBiprod_naturality R φ₁ φ₂ φ₃ ht hl (q + 1))
      (SSetPair.mayerVietorisFromBiprod_naturality R φ₂ φ₃ φ₄ hr hb (q + 1))
      (SSetPair.mayerVietorisδ_naturality R φ₁ φ₂ φ₃ φ₄ sqL sqR sqL' sqR'
        ht hl hr hb (q + 1) q rfl)
      (SSetPair.mayerVietorisToBiprod_naturality R φ₁ φ₂ φ₃ ht hl q)
    have hP : (mk₄ (SSetPair.mayerVietorisToBiprod R t l (q + 1))
        (SSetPair.mayerVietorisFromBiprod R r b (q + 1))
        (SSetPair.mayerVietorisδ R sqL sqR (q + 1) q rfl)
        (SSetPair.mayerVietorisToBiprod R t l q)).Exact :=
      exact_of_δ₀ (SSetPair.mayerVietoris_exact₂ R sqL sqR (q + 1)).exact_toComposableArrows
        (exact_of_δ₀
          (SSetPair.mayerVietoris_exact₃ R sqL sqR (q + 1) q rfl).exact_toComposableArrows
          (SSetPair.mayerVietoris_exact₁ R sqL sqR (q + 1) q rfl).exact_toComposableArrows)
    have hQ : (mk₄ (SSetPair.mayerVietorisToBiprod R t' l' (q + 1))
        (SSetPair.mayerVietorisFromBiprod R r' b' (q + 1))
        (SSetPair.mayerVietorisδ R sqL' sqR' (q + 1) q rfl)
        (SSetPair.mayerVietorisToBiprod R t' l' q)).Exact :=
      exact_of_δ₀ (SSetPair.mayerVietoris_exact₂ R sqL' sqR' (q + 1)).exact_toComposableArrows
        (exact_of_δ₀
          (SSetPair.mayerVietoris_exact₃ R sqL' sqR' (q + 1) q rfl).exact_toComposableArrows
          (SSetPair.mayerVietoris_exact₁ R sqL' sqR' (q + 1) q rfl).exact_toComposableArrows)
    apply isIso_of_epi_of_isIso_of_isIso_of_mono hP hQ ψ
    · change Epi (SSetPair.homologyMap φ₁ R (q + 1))
      infer_instance
    · change IsIso (biprod.map (SSetPair.homologyMap φ₂ R (q + 1))
        (SSetPair.homologyMap φ₃ R (q + 1)))
      exact (biprod.mapIso (asIso (SSetPair.homologyMap φ₂ R (q + 1)))
        (asIso (SSetPair.homologyMap φ₃ R (q + 1)))).isIso_hom
    · change IsIso (SSetPair.homologyMap φ₁ R q)
      infer_instance
    · change Mono (biprod.map (SSetPair.homologyMap φ₂ R q)
        (SSetPair.homologyMap φ₃ R q))
      infer_instance
end Smoothability
