/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted isolated check for the Chow–Lu exceptional-fiber proof.
-/
import FactorGrowth
import LineFactors
import SimpleRootLocus

/-! # Holomorphic selections of monic factors on the principal open

Only differentiability of the coefficients along coordinate lines is
needed. There is no bound or extension hypothesis on these functions.
-/

open Set Function Polynomial Metric

namespace MMPCheck

variable {d : ℕ}

/-- Pointwise differentiability along every coordinate line at each
good parameter. Values off the principal open are arbitrary. -/
def LineHolomorphic (D : MvPolynomial (Fin d) ℂ) (f : (Fin d → ℂ) → ℂ[X]) : Prop :=
  ∀ x ∈ normalizationOpen D, ∀ (i : Fin d) (n : ℕ),
    DifferentiableAt ℂ (fun z => (f (update x i z)).coeff n) (x i)

private theorem line_growth_of_monic (q : Polynomial (MvPolynomial (Fin d) ℂ))
    (D : MvPolynomial (Fin d) ℂ) (U : Fin d → Set ℂ)
    (sub : ∀ x, (∀ i, x i ∈ U i) → x ∈ normalizationOpen D)
    (f g : (Fin d → ℂ) → ℂ[X]) (hd : LineHolomorphic D f)
    (hs : ∀ x ∈ normalizationOpen D, (g x).Monic ∧ (f x).natDegree ≤ q.natDegree ∧
      atBase q x = f x * g x) (n : ℕ) : LineGrowth U (fun x => (f x).coeff n) := by
  obtain ⟨N, hN⟩ := monic_factor_growth q
  refine ⟨N, ?_⟩
  intro x hx i
  let S := {z : ℂ | update x i z ∉ normalizationOpen D}
  have fin : S.Finite := by
    obtain ⟨_, poly⟩ := coordinate_line_polynomial D
    obtain ⟨p, _, ep⟩ := poly x i
    have hn : p ≠ 0 := by
      intro e
      apply sub x hx
      have h := ep (x i)
      rw [update_eq_self, e, eval_zero] at h
      exact h.symm
    refine (finite_setOfPred_isRoot hn).subset ?_
    intro z hz
    change p.IsRoot z
    rw [IsRoot.def, ep]
    exact not_not.mp hz
  have good (z : ℂ) (hz : z ∉ S) : update x i z ∈ normalizationOpen D :=
    not_not.mp hz
  refine ⟨S, fin, ?_, ?_, ?_⟩
  · intro z hz
    apply not_not.mpr
    apply sub
    intro j
    by_cases e : j = i
    · subst j
      rwa [update_self]
    rw [update_of_ne e]
    exact hx j
  · intro z hz
    have h := hd _ (good z hz) i n
    simp only [update_idem, update_self] at h
    exact h.differentiableWithinAt
  obtain ⟨c, hc, b⟩ := hN x i n
  refine ⟨c, hc, ?_⟩
  intro z hz
  obtain ⟨hg, hf, he⟩ := hs _ (good z hz)
  exact b z _ _ hg hf he

/-- A pair of monic factors whose product is q on the open cannot both
have positive degree at even one point of the open. -/
theorem no_holomorphic_split (q : Polynomial (MvPolynomial (Fin d) ℂ)) (hm : q.Monic)
    (hq : Irreducible q) (D : MvPolynomial (Fin d) ℂ)
    (f g : (Fin d → ℂ) → ℂ[X]) (hf : LineHolomorphic D f) (hg : LineHolomorphic D g)
    (hs : ∀ x ∈ normalizationOpen D, (f x).Monic ∧ (g x).Monic ∧ atBase q x = f x * g x)
    (a : Fin d → ℂ) (ha : a ∈ normalizationOpen D)
    (hp : 0 < (f a).natDegree ∧ 0 < (g a).natDegree) : False := by
  have ho : IsOpen (normalizationOpen D) :=
    isOpen_ne_fun (MvPolynomial.continuous_eval D) continuous_const
  obtain ⟨r, hr, sub⟩ := isOpen_iff.mp ho a ha
  let U := fun i => ball (a i) r
  have hinf (i : Fin d) : (U i).Infinite :=
    infinite_of_mem_nhds (a i) (ball_mem_nhds _ hr)
  have inc (x : Fin d → ℂ) (hx : ∀ i, x i ∈ U i) : x ∈ normalizationOpen D :=
    sub (mem_ball.mpr ((dist_pi_lt_iff hr).mpr hx))
  have degree (x : Fin d → ℂ) (hx : x ∈ normalizationOpen D) :
      (f x).natDegree ≤ q.natDegree ∧ (g x).natDegree ≤ q.natDegree := by
    obtain ⟨u, v, eq⟩ := hs x hx
    have h : (atBase q x).natDegree = q.natDegree := hm.natDegree_map _
    rw [eq, u.natDegree_mul v] at h
    omega
  refine no_line_factorization q hq U hinf f g q.natDegree
    (fun x hx => degree x (inc x hx)) ?_ (fun x hx => (hs x (inc x hx)).2.2)
    a (fun _ => mem_ball_self hr) hp
  intro n
  constructor
  · apply line_growth_of_monic q D U inc f g hf
    exact fun x hx => ⟨(hs x hx).2.1, (degree x hx).1, (hs x hx).2.2⟩
  · apply line_growth_of_monic q D U inc g f hg
    exact fun x hx => ⟨(hs x hx).1, (degree x hx).2, (hs x hx).2.2.trans (mul_comm _ _)⟩

end MMPCheck
