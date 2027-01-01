/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeRapidIdeal
import OriginalRootDisplacementSources

/-! # A uniform exponent for complex polynomial systems -/
noncomputable section
open scoped Topology
namespace DifferentialGeometry.PDE.RicciFlow
open Polynomial

open Filter Set

/-- One exponent and one small-radius threshold work throughout the
box. The nearby common zero can lie outside that box. -/
def nativePolynomialRepairContract : Prop :=
  ∀ {m : ℕ} (S : Set (MvPolynomial (Fin m) ℂ)) (R : ℝ),
    ∃ N : ℕ, 0 < N ∧ ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ x : Fin m → ℂ, ‖x‖ ≤ R →
      (∀ P ∈ S, ‖MvPolynomial.eval x P‖ ≤ r ^ N) →
      ∃ y, dist y x ≤ r ∧ ∀ P ∈ S, MvPolynomial.eval y P = 0

private def rapidAt {m : ℕ} {ι : Type*} (l : Filter ι) (r : ι → ℝ)
    (x : ι → Fin m → ℂ) (P : MvPolynomial (Fin m) ℂ) : Prop :=
  ∀ n : ℕ, ∀ᶠ i in l, ‖MvPolynomial.eval (x i) P‖ ≤ r i ^ n

private def repaired {m : ℕ} {ι : Type*} (l : Filter ι) (r : ι → ℝ)
    (x : ι → Fin m → ℂ) (k : ℕ) (i : ι) : Prop :=
  ∃ y, dist y (x i) ≤ r i ^ k ∧ ∀ P, rapidAt l r x P → MvPolynomial.eval y P = 0

private def simultaneous (m : ℕ) : Prop :=
  ∀ {ι : Type*} (l : Filter ι) [l.NeBot] (r : ι → ℝ) (x : ι → Fin m → ℂ) (R : ℝ),
    Tendsto r l (𝓝[>] 0) → (∀ᶠ i in l, ‖x i‖ ≤ R) →
    ∀ k, ∀ᶠ i in l, repaired l r x k i

private theorem repair_zero : simultaneous 0 := by
  intro ι l _ r x R hr _ k
  obtain ⟨hr₀, hpos⟩ := tendsto_nhdsWithin_iff.mp hr
  filter_upwards [hpos] with i hi
  refine ⟨x i, by rw [dist_self]; exact pow_nonneg (le_of_lt hi) k, ?_⟩
  intro P hP
  have hz : ‖MvPolynomial.eval (x i) P‖ ≤ 0 := by
    apply ge_of_tendsto hr₀
    filter_upwards [hP 1] with j hj
    rwa [Subsingleton.elim (x j) (x i), pow_one] at hj
  exact norm_le_zero_iff.mp hz

private theorem repair_frequent.{u} {m : ℕ} (ih : simultaneous.{u} m) {ι : Type u}
    (l : Filter ι) [l.NeBot] (r : ι → ℝ) (x : ι → Fin (m + 1) → ℂ) (R : ℝ)
    (hr : Tendsto r l (𝓝[>] 0)) (hb : ∀ᶠ i in l, ‖x i‖ ≤ R) (k : ℕ) :
    ∃ᶠ i in l, repaired l r x k i := by
  let u := fun i => Fin.tail (x i)
  let z := fun i => x i 0
  have he (i) : (Fin.cons (z i) (u i) : Fin (m + 1) → ℂ) = x i := Fin.cons_self_tail _
  have hu : ∀ᶠ i in l, ‖u i‖ ≤ R ∧ ‖z i‖ ≤ R := by
    filter_upwards [hb] with i hi
    refine ⟨(pi_norm_le_iff_of_nonneg ((norm_nonneg _).trans hi)).2 ?_,
      (norm_le_pi_norm (x i) 0).trans hi⟩
    exact fun j => (norm_le_pi_norm (x i) j.succ).trans hi
  obtain ⟨A, hA⟩ := native_rapid_ideal l r x R hr hb
  let e := MvPolynomial.finSuccEquiv ℂ m
  let I := Ideal.comap e.symm.toRingHom A
  let J := Ideal.comap C I
  have hI (P) : P ∈ I ↔
      ∀ n : ℕ, ∀ᶠ i in l, ‖(P.map (MvPolynomial.eval (u i))).eval (z i)‖ ≤ r i ^ n := by
    change e.symm P ∈ A ↔ _
    rw [hA]
    have hv (i) : MvPolynomial.eval (x i) (e.symm P) =
        (P.map (MvPolynomial.eval (u i))).eval (z i) := by
      rw [← he i, MvPolynomial.eval_eq_eval_mv_eval']
      exact congrArg (fun Q => (Polynomial.map (MvPolynomial.eval (u i)) Q).eval (z i))
        (e.apply_symm_apply P)
    simp only [hv]
  have hJ (b) : b ∈ J ↔ rapidAt l r u b := by
    change C b ∈ I ↔ _
    simp only [hI, map_C, eval_C, rapidAt]
  have hbase (K : ℕ) : ∀ᶠ i in l, ∃ y, dist y (u i) ≤ r i ^ K ∧
      ∀ b ∈ J, MvPolynomial.eval y b = 0 := by
    filter_upwards [ih l r u R hr (hu.mono fun _ h => h.1) K] with i hi
    obtain ⟨y, hy, hzero⟩ := hi
    exact ⟨y, hy, fun b h => hzero b ((hJ b).mp h)⟩
  have hfreq := native_frequent_lift l r u z R I hr hu (fun P => (hI P).mp)
    (fun b => (hJ b).mpr) hbase k
  refine hfreq.mono ?_
  rintro i ⟨y, w, hy, hw, hall⟩
  refine ⟨Fin.cons w y, ?_, ?_⟩
  · have ht := dist_nonneg.trans hy
    apply (dist_pi_le_iff ht).2
    intro j
    cases j using Fin.cases with
    | zero => simpa only [Fin.cons_zero] using hw
    | succ j => rw [Fin.cons_succ]; exact (dist_pi_le_iff ht).1 hy j
  · intro Q hQ
    rw [MvPolynomial.eval_eq_eval_mv_eval']
    apply hall
    change e.symm (e Q) ∈ A
    rw [e.symm_apply_apply, hA]
    exact hQ

private theorem repair_all (m : ℕ) : simultaneous m := by
  induction m with
  | zero => exact repair_zero
  | succ m ih =>
    intro ι l _ r x R hr hb k
    by_contra h
    let s := {i | ¬repaired l r x k i}
    let g := l ⊓ Filter.principal s
    have hle : g ≤ l := inf_le_left
    have : g.NeBot := frequently_iff_neBot.mp (not_eventually.mp h)
    have hbad : ∀ᶠ i in g, ¬repaired l r x k i :=
      (eventually_principal.mpr (fun _ h => h) :
        ∀ᶠ i in Filter.principal s, ¬repaired l r x k i).filter_mono inf_le_right
    obtain ⟨i, ⟨y, hy, hzero⟩, hfail⟩ := ((repair_frequent ih g r x R
      (hr.mono_left hle) (hb.filter_mono hle) k).and_eventually hbad).exists
    exact hfail ⟨y, hy, fun P hp => hzero P fun n => (hp n).filter_mono hle⟩

/-- Failure of every exponent yields bounded points whose residuals
vanish to every order, yet admit no repair even at the first power. -/
theorem native_polynomial_repair : nativePolynomialRepairContract := by
  intro m S R
  by_contra h
  have bad (n : ℕ) : ∃ (t : ℝ) (v : Fin m → ℂ),
      t ∈ Ioo 0 (1 / ((n : ℝ) + 1)) ∧ ‖v‖ ≤ R ∧
      (∀ P ∈ S, ‖MvPolynomial.eval v P‖ ≤ t ^ (n + 1)) ∧
      ¬∃ y, dist y v ≤ t ∧ ∀ P ∈ S, MvPolynomial.eval y P = 0 := by
    have hf := not_eventually.mp (fun H => h ⟨n + 1, Nat.succ_pos n, H⟩)
    obtain ⟨t, ht, ht'⟩ := (hf.and_eventually
      (Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity))).exists
    obtain ⟨v, hv⟩ := not_forall.mp ht
    obtain ⟨hR, hv'⟩ := not_imp.mp hv
    exact ⟨t, v, ht', hR, not_imp.mp hv'⟩
  choose r x ht hb hres hbad using bad
  have hr : Tendsto r atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun n => (ht n).1⟩
    exact squeeze_zero (fun n => (ht n).1.le) (fun n => (ht n).2.le)
      tendsto_one_div_add_atTop_nhds_zero_nat
  have hP (P) (hp : P ∈ S) : rapidAt atTop r x P := by
    intro k
    filter_upwards [eventually_ge_atTop k, hr.eventually
      (Ioo_mem_nhdsGT zero_lt_one)] with i hi hi'
    exact (hres i P hp).trans (pow_le_pow_of_le_one hi'.1.le hi'.2.le (Nat.le_succ_of_le hi))
  obtain ⟨i, y, hy, hzero⟩ := (repair_all m atTop r x R hr (Eventually.of_forall hb) 1).exists
  rw [pow_one] at hy
  exact hbad i ⟨y, hy, fun P hp => hzero P (hP P hp)⟩

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_polynomial_repair))

end DifferentialGeometry.PDE.RicciFlow
end
