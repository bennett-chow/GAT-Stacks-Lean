/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors (Codex-assisted)
-/
import Mathlib.Topology.Covering.AddCircle
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.Instances.AddCircle.Real

/-!
# Bounded lifts for a product with a torus

We lift the displacement, coordinate by coordinate, on the compact base.
No PL recognition theorem is assumed in the construction. Its topological
input is a homeomorphism with a homotopy relative to the prescribed set.

Lean 4.35.0-rc3, Mathlib c55e6e786f49471c72fbddbec5415808896aec1e.
-/

open Set unitInterval
namespace RicciFlow.Topology.TorusLift

-- BEGIN READER lift_difference
/-- Unwrap a family of displacements on a circle, starting at zero.
A stationary displacement stays zero on the whole interval. -/
theorem lift_difference {P : Type*} [TopologicalSpace P] {p : ℝ} [Fact (0 < p)]
    (d : C(I × P, AddCircle p)) (h₀ : ∀ x, d (0, x) = 0) :
    ∃ u : C(I × P, ℝ), (∀ t x, (u (t, x) : AddCircle p) = d (t, x)) ∧
      (∀ x, u (0, x) = 0) ∧ (∀ x, (∀ t, d (t, x) = 0) → ∀ t, u (t, x) = 0) := by
  have cov := AddCircle.isCoveringMap_coe p
  let f := ContinuousMap.const P (0 : ℝ)
  have start (x : P) : d (0, x) = (f x : AddCircle p) :=
    (h₀ x).trans (AddCircle.coe_zero p).symm
  let u := cov.liftHomotopy d f start
  have proj (t : I) (x : P) : (u (t, x) : AddCircle p) = d (t, x) :=
    congrFun (cov.liftHomotopy_lifts d f start) (t, x)
  have zero (x : P) : u (0, x) = 0 := cov.liftHomotopy_zero d f start x
  refine ⟨u, proj, zero, fun x hx t => ?_⟩
  have c : Continuous (fun s : I => u (s, x)) :=
    u.continuous.comp (continuous_id.prodMk continuous_const)
  exact (cov.const_of_comp c (fun a b =>
    ((proj a x).trans (hx a)).trans ((proj b x).trans (hx b)).symm) t 0).trans (zero x)
-- END READER lift_difference

abbrev Base (Z : Type*) (n : ℕ) (p : ℝ) := Z × (Fin n → AddCircle p)
abbrev Cover (Z : Type*) (n : ℕ) := Z × (Fin n → ℝ)

def project {Z : Type*} {n : ℕ} (p : ℝ) (x : Cover Z n) : Base Z n p :=
  (x.1, fun i => (x.2 i : AddCircle p))

-- BEGIN READER continuous_project
/-- Reducing the real coordinates modulo the common period is continuous. -/
theorem continuous_project {Z : Type*} [TopologicalSpace Z] {n : ℕ} (p : ℝ) :
    Continuous (project (Z := Z) (n := n) p) :=
  continuous_fst.prodMk (continuous_pi fun i =>
    (AddCircle.continuous_mk' p).comp ((continuous_apply i).comp continuous_snd))

-- END READER continuous_project

-- BEGIN READER displacement
/-- The endpoint of a homotopy relative to S has a continuous real vector
of transverse displacements on the base itself. It vanishes on S. -/
theorem displacement {Z : Type*} [TopologicalSpace Z] {n : ℕ} {p : ℝ} [Fact (0 < p)]
    (g : Base Z n p ≃ₜ Base Z n p) {S : Set (Base Z n p)}
    (H : (ContinuousMap.id _).HomotopyRel ⟨g, g.continuous⟩ S) :
    ∃ D : C(Base Z n p, Fin n → ℝ),
      (∀ b i, (D b i : AddCircle p) = (g b).2 i - b.2 i) ∧
      ∀ b ∈ S, D b = 0 ∧ g b = b := by
  let d (i : Fin n) : C(I × Base Z n p, AddCircle p) :=
    ⟨fun a => (H a).2 i - a.2.2 i,
      ((continuous_apply i).comp (continuous_snd.comp H.continuous)).sub
        ((continuous_apply i).comp (continuous_snd.comp continuous_snd))⟩
  have hd (i : Fin n) (b : Base Z n p) : d i (0, b) = 0 := by
    change (H (0, b)).2 i - b.2 i = 0
    rw [H.apply_zero]
    exact sub_self _
  choose u hu _ hz using fun i => lift_difference (d i) (hd i)
  let D : C(Base Z n p, Fin n → ℝ) :=
    ⟨fun b i => u i (1, b), continuous_pi fun i =>
      (u i).continuous.comp (continuous_const.prodMk continuous_id)⟩
  refine ⟨D, fun b i => ?_, fun b hb => ⟨?_, ?_⟩⟩
  · refine (hu i 1 b).trans ?_
    change (H (1, b)).2 i - b.2 i = _
    rw [H.apply_one]
    rfl
  · funext i
    refine hz i b (fun t => ?_) 1
    change (H (t, b)).2 i - b.2 i = 0
    rw [H.eq_fst t hb]
    exact sub_self _
  · exact (H.apply_one b).symm.trans (H.eq_fst 1 hb)
-- END READER displacement

-- BEGIN READER lift_homeomorph
/-- Translation by the displacement in each fiber is inverted by
subtracting the displacement at the inverse base point. -/
theorem lift_homeomorph {Z : Type*} [TopologicalSpace Z] {n : ℕ} {p : ℝ}
    (g : Base Z n p ≃ₜ Base Z n p) (D : C(Base Z n p, Fin n → ℝ))
    (hd : ∀ b i, (D b i : AddCircle p) = (g b).2 i - b.2 i) :
    ∃ G : Cover Z n ≃ₜ Cover Z n,
      (∀ x, G x = ((g (project p x)).1, x.2 + D (project p x))) ∧
      (∀ x, G.symm x =
        ((g.symm (project p x)).1, x.2 - D (g.symm (project p x)))) ∧
      ∀ x, project p (G x) = g (project p x) := by
  let π := project (Z := Z) (n := n) p
  let f (x : Cover Z n) : Cover Z n := ((g (π x)).1, x.2 + D (π x))
  let k (x : Cover Z n) : Cover Z n := ((g.symm (π x)).1, x.2 - D (g.symm (π x)))
  have pf (x) : π (f x) = g (π x) := by
    refine Prod.ext rfl ?_
    funext i
    change ((x.2 i + D (π x) i : ℝ) : AddCircle p) = _
    rw [AddCircle.coe_add, hd]
    exact add_sub_cancel _ _
  have pk (x) : π (k x) = g.symm (π x) := by
    refine Prod.ext rfl ?_
    funext i
    change ((x.2 i - D (g.symm (π x)) i : ℝ) : AddCircle p) = _
    rw [AddCircle.coe_sub, hd, g.apply_symm_apply]
    exact sub_sub_cancel _ _
  have left : Function.LeftInverse k f := by
    intro x
    change ((g.symm (π (f x))).1, (f x).2 - D (g.symm (π (f x)))) = x
    rw [pf, g.symm_apply_apply]
    exact Prod.ext rfl (add_sub_cancel_right _ _)
  have right : Function.RightInverse k f := by
    intro x
    change ((g (π (k x))).1, (k x).2 + D (π (k x))) = x
    rw [pk, g.apply_symm_apply]
    exact Prod.ext rfl (sub_add_cancel _ _)
  have cp : Continuous π := continuous_project p
  have cf : Continuous f := (g.continuous.comp cp).fst.prodMk
    (continuous_snd.add (D.continuous.comp cp))
  have ck : Continuous k := (g.symm.continuous.comp cp).fst.prodMk
    (continuous_snd.sub (D.continuous.comp (g.symm.continuous.comp cp)))
  exact ⟨⟨⟨f, k, left, right⟩, cf, ck⟩, fun _ => rfl, fun _ => rfl, pf⟩
-- END READER lift_homeomorph

-- BEGIN READER bounded_lift
/-- Over a compact factor a homeomorphism homotopic to the identity relative
to S lifts to a homeomorphism. It fixes all sheets over S, commutes with
period translations, and has one bound for both directions. -/
theorem bounded_lift {Z : Type*} [TopologicalSpace Z] [CompactSpace Z] {n : ℕ}
    {p : ℝ} [Fact (0 < p)] (g : Base Z n p ≃ₜ Base Z n p) {S : Set (Base Z n p)}
    (H : (ContinuousMap.id _).HomotopyRel ⟨g, g.continuous⟩ S) :
    ∃ (G : Cover Z n ≃ₜ Cover Z n) (C : ℝ), 0 < C ∧
      (∀ x, project p (G x) = g (project p x)) ∧
      (∀ x, project p x ∈ S → G x = x) ∧
      (∀ x (a : Fin n → ℝ), (∀ i, (a i : AddCircle p) = 0) →
        G (x.1, x.2 + a) = ((G x).1, (G x).2 + a)) ∧
      ∀ x i, |(G x).2 i - x.2 i| ≤ C ∧ |(G.symm x).2 i - x.2 i| ≤ C := by
  obtain ⟨D, hd, fixed⟩ := displacement g H
  obtain ⟨G, hf, hk, hp⟩ := lift_homeomorph g D hd
  have each (i : Fin n) : ∃ c : ℝ, ∀ b, |D b i| ≤ c := by
    obtain ⟨c, hc⟩ := isCompact_univ.bddAbove_image
      (((continuous_apply i).comp D.continuous).abs.continuousOn)
    exact ⟨c, fun b => hc ⟨b, mem_univ b, rfl⟩⟩
  choose c hc using each
  obtain ⟨m, hm⟩ := (Set.finite_range c).bddAbove
  have bound (b i) : |D b i| ≤ max 1 m :=
    (hc i b).trans ((hm (mem_range_self i)).trans (le_max_right _ _))
  refine ⟨G, max 1 m, lt_of_lt_of_le zero_lt_one (le_max_left _ _), hp, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨dz, gx⟩ := fixed _ hx
    rw [hf, dz, gx, add_zero]
    rfl
  · intro x a ha
    have same : project p (x.1, x.2 + a) = project p x := by
      refine Prod.ext rfl ?_
      funext i
      exact (AddCircle.coe_add p (x.2 i) (a i)).trans (by rw [ha, add_zero]; rfl)
    rw [hf, hf, same]
    exact Prod.ext rfl (add_right_comm _ _ _)
  · intro x i
    rw [hf, hk]
    simp only [Pi.add_apply, Pi.sub_apply, add_sub_cancel_left, sub_right_comm,
      sub_self, zero_sub, abs_neg]
    exact ⟨bound _ _, bound _ _⟩
-- END READER bounded_lift

end RicciFlow.Topology.TorusLift
