import Continuation.SignatureDeRhamProduct.Vertex

/-! Acyclic models construct the correction for integrating the wedge over a simplex. -/
noncomputable section
open Manifold DifferentialGeometry MeasureTheory
open scoped Manifold ContDiff

namespace IndexTheory.DeRham

/-! ### Families of model functionals and the acyclic-models induction -/

private theorem alternating_double_sum' {k : ℕ} (F : Fin (k + 3) → Fin (k + 2) → ℝ)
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

/-- A family of functionals on pairs of model forms on `ℝ^m` of total degree `t`. -/
abbrev Fam (m t : ℕ) := (p q : ℕ) → p + q = t → MF m p → MF m q → ℝ

/-- A family is good if it is additive in each slot (on smooth forms) and local (it only
depends on the values of the forms on the standard simplex). -/
structure FamGood {m t : ℕ} (Φ : Fam m t) : Prop where
  add_left : ∀ p q h (A A' : MF m p) (B : MF m q), ContDiff ℝ ∞ A → ContDiff ℝ ∞ A' →
    ContDiff ℝ ∞ B → Φ p q h (A + A') B = Φ p q h A B + Φ p q h A' B
  add_right : ∀ p q h (A : MF m p) (B B' : MF m q), ContDiff ℝ ∞ A → ContDiff ℝ ∞ B →
    ContDiff ℝ ∞ B' → Φ p q h A (B + B') = Φ p q h A B + Φ p q h A B'
  congr : ∀ p q h (A A' : MF m p) (B B' : MF m q), Set.EqOn A A' (stdSimplexAff m) →
    Set.EqOn B B' (stdSimplexAff m) → Φ p q h A B = Φ p q h A' B'

namespace FamGood

variable {m t : ℕ} {Φ : Fam m t}

theorem sub_left (hΦ : FamGood Φ) {p q : ℕ} (h : p + q = t) {A A' : MF m p} {B : MF m q}
    (hA : ContDiff ℝ ∞ A) (hA' : ContDiff ℝ ∞ A') (hB : ContDiff ℝ ∞ B) :
    Φ p q h (A - A') B = Φ p q h A B - Φ p q h A' B := by
  have e := hΦ.add_left p q h (A - A') A' B (hA.sub hA') hA' hB
  rw [sub_add_cancel] at e
  linarith

theorem sub_right (hΦ : FamGood Φ) {p q : ℕ} (h : p + q = t) {A : MF m p} {B B' : MF m q}
    (hA : ContDiff ℝ ∞ A) (hB : ContDiff ℝ ∞ B) (hB' : ContDiff ℝ ∞ B') :
    Φ p q h A (B - B') = Φ p q h A B - Φ p q h A B' := by
  have e := hΦ.add_right p q h A (B - B') B' hA (hB.sub hB') hB'
  rw [sub_add_cancel] at e
  linarith

theorem zero_left (hΦ : FamGood Φ) {p q : ℕ} (h : p + q = t) {B : MF m q}
    (hB : ContDiff ℝ ∞ B) : Φ p q h 0 B = 0 := by
  have e := hΦ.add_left p q h 0 0 B contDiff_const contDiff_const hB
  rw [add_zero] at e
  linarith

theorem sub {Φ' : Fam m t} (hΦ : FamGood Φ) (hΦ' : FamGood Φ') :
    FamGood (fun p q h A B => Φ p q h A B - Φ' p q h A B) where
  add_left p q h A A' B hA hA' hB := by
    simp only [hΦ.add_left p q h A A' B hA hA' hB, hΦ'.add_left p q h A A' B hA hA' hB]
    ring
  add_right p q h A B B' hA hB hB' := by
    simp only [hΦ.add_right p q h A B B' hA hB hB', hΦ'.add_right p q h A B B' hA hB hB']
    ring
  congr p q h A A' B B' hA hB := by
    simp only [hΦ.congr p q h A A' B B' hA hB, hΦ'.congr p q h A A' B B' hA hB]

end FamGood

/-- The coboundary of a family: `(δΦ)(A, B) = ∑ᵢ (-1)^i Φ(∂ᵢ^* A, ∂ᵢ^* B)`. -/
def cob {m t : ℕ} (Φ : Fam m t) : Fam (m + 1) t := fun p q h A B =>
  ∑ i : Fin (m + 2), (-1 : ℝ) ^ (i : ℕ) * Φ p q h (pb (faceMap i) A) (pb (faceMap i) B)

/-- Composition of a family with the differential `D (A, B) = (dA, B) + (-1)^p (A, dB)`. -/
def Dc {m s : ℕ} (Φ : Fam m (s + 1)) : Fam m s := fun p q h A B =>
  Φ (p + 1) q (by omega) (extDeriv A) B + (-1 : ℝ) ^ p * Φ p (q + 1) (by omega) A (extDeriv B)

/-- Composition of a family with the contracting homotopy `S (A, B) = (K A, B) + (π A, K B)`
built from the cone operator `K` at the vertex `0` (and `π A = A(0)` on `0`-forms). -/
def coneExt {m t : ℕ} (Ψ : Fam m t) : Fam m (t + 1)
  | p + 1, q, _, A, B => Ψ p q (by omega) (coneOp 0 A) B
  | 0, q + 1, _, A, B => Ψ 0 q (by omega) (fun _ => A 0) (coneOp 0 B)
  | 0, 0, _, _, _ => 0

theorem FamGood.cob {m t : ℕ} {Φ : Fam m t} (hΦ : FamGood Φ) : FamGood (cob Φ) where
  add_left p q h A A' B hA hA' hB := by
    simp only [IndexTheory.DeRham.cob, ← Finset.sum_add_distrib, ← mul_add, pb_add]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hΦ.add_left p q h _ _ _ (contDiff_pb (contDiff_faceMap i) hA)
      (contDiff_pb (contDiff_faceMap i) hA') (contDiff_pb (contDiff_faceMap i) hB)]
  add_right p q h A B B' hA hB hB' := by
    simp only [IndexTheory.DeRham.cob, ← Finset.sum_add_distrib, ← mul_add, pb_add]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hΦ.add_right p q h _ _ _ (contDiff_pb (contDiff_faceMap i) hA)
      (contDiff_pb (contDiff_faceMap i) hB) (contDiff_pb (contDiff_faceMap i) hB')]
  congr p q h A A' B B' hA hB := by
    simp only [IndexTheory.DeRham.cob]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hΦ.congr p q h _ _ _ _ (pb_eqOn (mapsTo_faceMap i) hA) (pb_eqOn (mapsTo_faceMap i) hB)]

theorem FamGood.coneExt {m t : ℕ} {Ψ : Fam m t} (hΨ : FamGood Ψ) :
    FamGood (IndexTheory.DeRham.coneExt Ψ) where
  add_left p q h A A' B hA hA' hB := by
    rcases p with _ | p
    · rcases q with _ | q
      · omega
      · exact hΨ.add_left 0 q (by omega) _ _ _ contDiff_const contDiff_const
          (contDiff_coneOp_zero hB)
    · change Ψ p q _ (coneOp 0 (A + A')) B = Ψ p q _ (coneOp 0 A) B + Ψ p q _ (coneOp 0 A') B
      rw [coneOp_zero_add hA hA']
      exact hΨ.add_left p q _ _ _ _ (contDiff_coneOp_zero hA) (contDiff_coneOp_zero hA') hB
  add_right p q h A B B' hA hB hB' := by
    rcases p with _ | p
    · rcases q with _ | q
      · omega
      · change Ψ 0 q _ (fun _ => A 0) (coneOp 0 (B + B')) =
          Ψ 0 q _ (fun _ => A 0) (coneOp 0 B) + Ψ 0 q _ (fun _ => A 0) (coneOp 0 B')
        rw [coneOp_zero_add hB hB']
        exact hΨ.add_right 0 q _ _ _ _ contDiff_const (contDiff_coneOp_zero hB)
          (contDiff_coneOp_zero hB')
    · exact hΨ.add_right p q _ _ _ _ (contDiff_coneOp_zero hA) hB hB'
  congr p q h A A' B B' hA hB := by
    rcases p with _ | p
    · rcases q with _ | q
      · rfl
      · change Ψ 0 q _ (fun _ => A 0) (coneOp 0 B) = Ψ 0 q _ (fun _ => A' 0) (coneOp 0 B')
        rw [hA (zero_mem_stdSimplexAff _)]
        exact hΨ.congr 0 q _ _ _ _ _ (fun _ _ => rfl) (coneOp_zero_eqOn hB)
    · exact hΨ.congr p q _ _ _ _ _ (coneOp_zero_eqOn hA) hB

/-- `δ δ = 0` for families. -/
theorem cob_cob {m t : ℕ} (Φ : Fam m t) (p q : ℕ) (h : p + q = t) (A : MF (m + 2) p)
    (B : MF (m + 2) q) : cob (cob Φ) p q h A B = 0 := by
  have hF : ∀ i j : Fin (m + 2), i ≤ j →
      Φ p q h (pb (faceMap i) (pb (faceMap j.succ) A)) (pb (faceMap i) (pb (faceMap j.succ) B)) =
        Φ p q h (pb (faceMap j) (pb (faceMap i.castSucc) A))
          (pb (faceMap j) (pb (faceMap i.castSucc) B)) := by
    intro i j hij
    have hd : ∀ (k : ℕ) (l : Fin (k + 2)),
        Differentiable ℝ (faceMap l : (Fin k → ℝ) → (Fin (k + 1) → ℝ)) :=
      fun k l => (contDiff_faceMap (n := 1) l).differentiable one_ne_zero
    rw [← pb_comp (hd _ _) (hd _ _), ← pb_comp (hd _ _) (hd _ _), ← pb_comp (hd _ _) (hd _ _),
      ← pb_comp (hd _ _) (hd _ _), faceMap_succ_comp_faceMap hij]
  exact alternating_double_sum' (fun a b => Φ p q h (pb (faceMap b) (pb (faceMap a) A))
    (pb (faceMap b) (pb (faceMap a) B))) hF

/-- `D` commutes with the coboundary of families. -/
theorem Dc_cob {m s : ℕ} (Φ : Fam m (s + 1)) (p q : ℕ) (h : p + q = s) {A : MF (m + 1) p}
    {B : MF (m + 1) q} (hA : ContDiff ℝ ∞ A) (hB : ContDiff ℝ ∞ B) :
    Dc (cob Φ) p q h A B = cob (Dc Φ) p q h A B := by
  simp only [Dc, IndexTheory.DeRham.cob, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [extDeriv_pb (contDiff_faceMap i) hA, extDeriv_pb (contDiff_faceMap i) hB]
  ring

/-- The model functional `φ = F - G`. -/
def phi (n : ℕ) : Fam n n := fun p q h A B => Fop n p q h A B - Gop n p q A B

theorem famGood_phi (n : ℕ) : FamGood (phi n) where
  add_left p q h A A' B hA hA' hB := by
    simp only [phi, Fop_add_left h hA hA' hB, Gop_add_left B hA hA']
    ring
  add_right p q h A B B' hA hB hB' := by
    simp only [phi, Fop_add_right h hA hB hB', Gop_add_right A hB hB']
    ring
  congr p q h A A' B B' hA hB := by
    simp only [phi, Fop_congr h hA hB, Gop_congr h hA hB]

theorem Dc_phi {n p q : ℕ} (h : p + q = n) {A : MF (n + 1) p} {B : MF (n + 1) q}
    (hA : ContDiff ℝ ∞ A) (hB : ContDiff ℝ ∞ B) :
    Dc (phi (n + 1)) p q h A B = cob (phi n) p q h A B := by
  have e1 := Fop_D h hA hB
  have e2 := Gop_D h hA hB
  simp only [Dc, phi, IndexTheory.DeRham.cob, mul_sub, Finset.sum_sub_distrib]
  rw [← e1, ← e2]
  ring

/-- The cone construction inverts `D` on a family `Ψ` with `Ψ ∘ D = 0`. -/
theorem Dc_coneExt {m t : ℕ} {Ψ : Fam m t} (hΨ : FamGood Ψ)
    (hD : ∀ p q (h : p + q + 1 = t) (A : MF m p) (B : MF m q), ContDiff ℝ ∞ A →
      ContDiff ℝ ∞ B → Ψ (p + 1) q (by omega) (extDeriv A) B +
        (-1 : ℝ) ^ p * Ψ p (q + 1) (by omega) A (extDeriv B) = 0)
    (h0 : ∀ (h : 0 + 0 = t) (A B : MF m 0), Ψ 0 0 h (fun _ => A 0) (fun _ => B 0) = 0)
    (p q : ℕ) (h : p + q = t) {A : MF m p} {B : MF m q} (hA : ContDiff ℝ ∞ A)
    (hB : ContDiff ℝ ∞ B) : Dc (coneExt Ψ) p q h A B = Ψ p q h A B := by
  rcases p with _ | p
  · have e3 : coneOp 0 (extDeriv A) = A - fun _ => A 0 :=
      funext fun x => coneOp_extDeriv_zero_form hA x
    rcases q with _ | q
    · have e4 : coneOp 0 (extDeriv B) = B - fun _ => B 0 :=
        funext fun x => coneOp_extDeriv_zero_form hB x
      change Ψ 0 0 _ (coneOp 0 (extDeriv A)) B +
          (-1 : ℝ) ^ 0 * Ψ 0 0 _ (fun _ => A 0) (coneOp 0 (extDeriv B)) = Ψ 0 0 h A B
      rw [e3, e4, hΨ.sub_left _ hA contDiff_const hB,
        hΨ.sub_right _ contDiff_const hB contDiff_const, h0]
      ring
    · have hKB := contDiff_coneOp_zero hB
      have e4 : coneOp 0 (extDeriv B) = B - extDeriv (coneOp 0 B) :=
        funext fun x => eq_sub_of_add_eq' (extDeriv_coneOp_zero hB x)
      have e5 := hD 0 q (by omega) (fun _ => A 0) (coneOp 0 B) contDiff_const hKB
      rw [extDeriv_const_zero_form, hΨ.zero_left _ hKB] at e5
      change Ψ 0 (q + 1) _ (coneOp 0 (extDeriv A)) B +
          (-1 : ℝ) ^ 0 * Ψ 0 (q + 1) _ (fun _ => A 0) (coneOp 0 (extDeriv B)) = Ψ 0 (q + 1) h A B
      rw [e3, e4, hΨ.sub_left _ hA contDiff_const hB,
        hΨ.sub_right _ contDiff_const hB (contDiff_extDeriv_model hKB)]
      linear_combination (-1 : ℝ) * e5
  · have hKA := contDiff_coneOp_zero hA
    have e2 : coneOp 0 (extDeriv A) = A - extDeriv (coneOp 0 A) :=
      funext fun x => eq_sub_of_add_eq' (extDeriv_coneOp_zero hA x)
    have e1 := hD p q (by omega) (coneOp 0 A) B hKA hB
    change Ψ (p + 1) q _ (coneOp 0 (extDeriv A)) B +
        (-1 : ℝ) ^ (p + 1) * Ψ p (q + 1) _ (coneOp 0 A) (extDeriv B) = Ψ (p + 1) q h A B
    rw [e2, hΨ.sub_left _ hA (contDiff_extDeriv_model hKA) hB, pow_succ]
    linear_combination (-1 : ℝ) * e1

private theorem integralStd_zero_mul {A B : MF 0 0} :
    Fop 0 0 0 rfl (fun _ => A 0) (fun _ => B 0) = Gop 0 0 0 (fun _ => A 0) (fun _ => B 0) := by
  have hΔ : stdSimplexAff 0 = Set.univ := Set.eq_univ_of_forall fun x =>
    show (∀ i, 0 ≤ x i) ∧ ∑ i, x i ≤ 1 from ⟨fun i => i.elim0, by simp⟩
  have hvol : (volume : Measure (Fin 0 → ℝ)).real Set.univ = 1 := by
    rw [measureReal_def, volume_pi, Measure.pi_univ, Finset.univ_eq_empty, Finset.prod_empty,
      ENNReal.toReal_one]
  have hI : ∀ η : MF 0 0, integralStd η = η 0 (stdBasis 0) := fun η => by
    unfold integralStd
    rw [hΔ, Measure.restrict_univ, integral_unique, hvol, one_smul]
    exact congrArg (fun x => η x (stdBasis 0)) (Subsingleton.elim _ _)
  unfold Fop Gop
  rw [hI, hI, hI]
  simp only [wedgeTo, pb]
  rw [domDomCongr_finCongr_rfl, wedge_zero_zero_apply]
  congr 1
  · exact congrArg (A 0) (Subsingleton.elim _ _)
  · exact congrArg (B 0) (Subsingleton.elim _ _)

/-- The homotopy families, defined by induction on the level. -/
def hfam : (n : ℕ) → Fam n (n + 1)
  | 0 => coneExt (phi 0)
  | n + 1 => coneExt (fun p q h A B => phi (n + 1) p q h A B - cob (hfam n) p q h A B)

/-- The coboundary term of the homotopy identity at level `n`. -/
def prevFam : (n : ℕ) → Fam n n
  | 0 => fun _ _ _ _ _ => 0
  | n + 1 => cob (hfam n)

/-- **The homotopy identity** `φ = δ h + h ∘ D` at every level, and goodness of `h`. -/
theorem hfam_spec (n : ℕ) : FamGood (hfam n) ∧ ∀ p q (h : p + q = n) (A : MF n p) (B : MF n q),
    ContDiff ℝ ∞ A → ContDiff ℝ ∞ B →
      phi n p q h A B = prevFam n p q h A B + Dc (hfam n) p q h A B := by
  induction n with
  | zero =>
    refine ⟨(famGood_phi 0).coneExt, fun p q h A B hA hB => ?_⟩
    have := Dc_coneExt (famGood_phi 0) (fun p q h => by omega) (fun h A B => by
      have h' : h = rfl := rfl
      subst h'
      simp only [phi, integralStd_zero_mul, sub_self]) p q h hA hB
    simp only [prevFam, zero_add]
    exact this.symm
  | succ n ih =>
    have hgood : FamGood (fun p q h A B => phi (n + 1) p q h A B - cob (hfam n) p q h A B) :=
      (famGood_phi (n + 1)).sub ih.1.cob
    refine ⟨hgood.coneExt, fun p q h A B hA hB => ?_⟩
    have hD : ∀ p q (h : p + q + 1 = n + 1) (A : MF (n + 1) p) (B : MF (n + 1) q),
        ContDiff ℝ ∞ A → ContDiff ℝ ∞ B →
          (phi (n + 1) (p + 1) q (by omega) (extDeriv A) B -
              cob (hfam n) (p + 1) q (by omega) (extDeriv A) B) +
            (-1 : ℝ) ^ p * (phi (n + 1) p (q + 1) (by omega) A (extDeriv B) -
              cob (hfam n) p (q + 1) (by omega) A (extDeriv B)) = 0 := by
      intro p q h A B hA hB
      have e1 := Dc_phi (n := n) (by omega) hA hB
      have e2 := Dc_cob (hfam n) p q (by omega) hA hB
      simp only [Dc] at e1 e2
      have e3 : cob (phi n) p q (by omega) A B - cob (Dc (hfam n)) p q (by omega) A B = 0 := by
        simp only [IndexTheory.DeRham.cob, ← Finset.sum_sub_distrib, ← mul_sub]
        rcases n with _ | n
        · refine Finset.sum_eq_zero fun i _ => ?_
          rw [ih.2 p q (by omega) _ _ (contDiff_pb (contDiff_faceMap i) hA)
            (contDiff_pb (contDiff_faceMap i) hB)]
          simp [prevFam]
        · have e4 := cob_cob (hfam n) p q (by omega) A B
          simp only [IndexTheory.DeRham.cob] at e4
          rw [← e4]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [ih.2 p q (by omega) _ _ (contDiff_pb (contDiff_faceMap i) hA)
            (contDiff_pb (contDiff_faceMap i) hB)]
          simp only [prevFam, IndexTheory.DeRham.cob, add_sub_cancel_right]
      linear_combination e1 - e2 + e3
    have := Dc_coneExt hgood hD (fun h => by omega) p q h hA hB
    change phi (n + 1) p q h A B = cob (hfam n) p q h A B + Dc (hfam (n + 1)) p q h A B
    rw [show hfam (n + 1) = coneExt _ from rfl, this]
    ring

end IndexTheory.DeRham
