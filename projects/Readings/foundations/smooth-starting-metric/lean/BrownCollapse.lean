/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.MetricSpace.Pseudo.Pi

/-!
# Ball neighborhoods and cellular collapse

Morton Brown, A proof of the generalized Schoenflies theorem (1960).
In two coordinate charts, surround one exceptional fiber by embedded
copies of the compact source. Given ball neighborhoods of the fiber in
a compact metric space, replace a quotient map by a homeomorphism with
prescribed agreement. The two applications are surround and cellular.
Construction of the initial map from a bicollar and identification of
the embedded balls in the closed side are geometric steps in the book.
-/

open Set Topology

noncomputable section

noncomputable section
namespace RicciFlow.Topology.BrownCollapse

variable {X : Type*} [MetricSpace X] {S : ℕ → Set X}

def CanShrink (S : ℕ → Set X) : Prop :=
  ∀ n, ∃ z : X, ∀ V ∈ 𝓝 z,
    ∃ h : X ≃ₜ X, EqOn h id (S n)ᶜ ∧ MapsTo h (S (n + 1)) V

structure Stages (S : ℕ → Set X) where
  e : ℕ → (X ≃ₜ X)
  start : e 0 = Homeomorph.refl X
  fixed : ∀ n, EqOn (e (n + 1)) (e n) (S n)ᶜ
  small : ∀ ε : ℝ, 0 < ε → ∃ n, ∀ x ∈ (e n '' S n), ∀ y ∈ (e n '' S n), dist x y < ε

def CellMap (A : Set X) {Y : Type*} (f : X → Y) : Prop :=
  ∀ x y : X, f x = f y ↔ x = y ∨ x ∈ A ∧ y ∈ A

-- BEGIN READER step
theorem step (hc : CanShrink S) (n : ℕ) (e : X ≃ₜ X) {ε : ℝ} (hε : 0 < ε) :
    ∃ d : X ≃ₜ X, EqOn d e (S n)ᶜ ∧
      ∀ x ∈ (d '' S (n + 1)), ∀ y ∈ (d '' S (n + 1)), dist x y < ε := by
  obtain ⟨z,hz⟩ := hc n
  have nb := e.continuous.continuousAt (x := z) (Metric.ball_mem_nhds (e z) (half_pos hε))
  obtain ⟨h, hf, hm⟩ := hz _ nb
  refine ⟨h.trans e, fun x hx => congrArg e (hf hx), ?_⟩
  rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
  have ax : dist (e (h x)) (e z) < ε / 2 := hm hx
  have ay : dist (e (h y)) (e z) < ε / 2 := hm hy
  rw [Homeomorph.trans_apply, Homeomorph.trans_apply]
  linarith [dist_triangle (e (h x)) (e z) (e (h y)), dist_comm (e z) (e (h y))]
-- END READER step

-- BEGIN READER stages
theorem stages (hc : CanShrink S) : Nonempty (Stages S) := by
  choose move spec using fun n e =>
    step hc n e (show (0 : ℝ) < 1 / (n + 1 : ℝ) by positivity)
  let e : ℕ → (X ≃ₜ X) := Nat.rec (Homeomorph.refl X) move
  refine ⟨⟨e, rfl, fun n => (spec n (e n)).1, ?_⟩⟩
  intro ε hε
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
  exact ⟨n + 1, fun x hx y hy => ((spec n (e n)).2 x hx y hy).trans hn⟩
-- END READER stages

variable (s : Stages S)

-- BEGIN READER stable
theorem stable (hn : Antitone S) {n m : ℕ} (h : n ≤ m) :
    EqOn (s.e m) (s.e n) (S n)ᶜ := by
  intro x hx
  induction m, h using Nat.le_induction with
  | base => rfl
  | succ m hm ih => exact (s.fixed m (show x ∉ S m from fun a => hx (hn hm a))).trans ih
-- END READER stable

-- BEGIN READER trap
theorem trap (hn : Antitone S) {n m : ℕ} (h : n ≤ m) :
    s.e m '' S n = s.e n '' S n := by
  have t := (stable s hn h).image_eq
  rw [Homeomorph.image_compl, Homeomorph.image_compl] at t
  exact compl_injective t
-- END READER trap

-- BEGIN READER landing
theorem landing [CompactSpace X] (hn : Antitone S)
    (hS : ∀ n, IsClosed (S n)) (ha : (⋂ n, S n).Nonempty) :
    ∃ p : X, ∀ n, p ∈ s.e n '' S n := by
  obtain ⟨a,ha⟩ := ha
  let T := fun n => s.e n '' S n
  have mono : ∀ n, T (n + 1) ⊆ T n := by
    intro n
    change s.e (n + 1) '' S (n + 1) ⊆ s.e n '' S n
    rw [← trap s hn (Nat.le_succ n)]
    exact image_mono (hn (Nat.le_succ n))
  have ne : ∀ n, (T n).Nonempty := fun n =>
    ⟨s.e n a, mem_image_of_mem _ (mem_iInter.mp ha n)⟩
  have cl : ∀ n, IsClosed (T n) := fun n => (s.e n).isClosedMap _ (hS n)
  obtain ⟨p,hp⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed T
    mono ne (cl 0).isCompact cl
  exact ⟨p, mem_iInter.mp hp⟩
-- END READER landing

-- BEGIN READER endpoint
theorem endpoint (hn : Antitone S) {p : X} (hp : ∀ n, p ∈ s.e n '' S n) (x : X) :
    ∃ y, (x ∈ ⋂ n, S n → y = p) ∧
      (∀ n, x ∉ S n → y = s.e n x) ∧ (∀ n, x ∈ S n → y ∈ s.e n '' S n) := by
  by_cases hx : x ∈ ⋂ n, S n
  · exact ⟨p, fun _ => rfl, fun n h => (h (mem_iInter.mp hx n)).elim, fun n _ => hp n⟩
  obtain ⟨m,hm⟩ := not_forall.mp (mt mem_iInter.mpr hx)
  refine ⟨s.e m x, fun h => (hx h).elim, ?_, ?_⟩
  · intro n h
    rcases le_total n m with a | a
    · exact stable s hn a h
    · exact (stable s hn a hm).symm
  · intro n h
    have a : n ≤ m := le_of_not_ge (fun b => hm (hn b h))
    rw [← trap s hn a]
    exact mem_image_of_mem _ h
-- END READER endpoint

structure Limit (p : X) (f : X → X) : Prop where
  fiber : ∀ x ∈ ⋂ n, S n, f x = p
  away : ∀ n, EqOn f (s.e n) (S n)ᶜ
  inside : ∀ n, MapsTo f (S n) (s.e n '' S n)

variable {s} {p : X} {f : X → X}

-- BEGIN READER approximation
theorem approximation (h : Limit s p f) {ε : ℝ} (hε : 0 < ε) :
    ∃ n, ∀ x, dist (f x) (s.e n x) < ε := by
  obtain ⟨n,hn⟩ := s.small ε hε
  refine ⟨n, fun x => ?_⟩
  by_cases hx : x ∈ S n
  · exact hn _ (h.inside n hx) _ (mem_image_of_mem _ hx)
  · rwa [h.away n hx, dist_self]
-- END READER approximation

-- BEGIN READER continuous
theorem continuous (h : Limit s p f) : Continuous f := by
  refine Metric.continuous_iff.mpr fun x ε hε => ?_
  have ht : 0 < ε / 3 := by linarith
  obtain ⟨n,hn⟩ := approximation h ht
  obtain ⟨δ,hδ,hd⟩ := Metric.continuous_iff.mp (s.e n).continuous x _ ht
  refine ⟨δ,hδ,fun y hy => ?_⟩
  have hx := hn x
  rw [dist_comm] at hx
  linarith [dist_triangle4 (f y) (s.e n y) (s.e n x) (f x), hn y, hd y hy]
-- END READER continuous

-- BEGIN READER onto
theorem onto (h : Limit s p f) (ha : (⋂ n, S n).Nonempty) :
    Function.Surjective f := by
  intro y
  by_cases hy : ∀ n, y ∈ s.e n '' S n
  · obtain ⟨a,ha⟩ := ha
    refine ⟨a, ?_⟩
    by_contra hne
    obtain ⟨n,hn⟩ := s.small _ (dist_pos.mpr hne)
    exact (lt_irrefl _) (hn _ (h.inside n (mem_iInter.mp ha n)) y (hy n))
  · obtain ⟨n,hn⟩ := not_forall.mp hy
    obtain ⟨x,rfl⟩ := (s.e n).surjective y
    exact ⟨x, h.away n (show x ∉ S n from fun k => hn (mem_image_of_mem _ k))⟩
-- END READER onto

-- BEGIN READER separated
theorem separated (h : Limit s p f) {x y : X} (he : f x = f y)
    (hx : x ∉ ⋂ n, S n) : x = y := by
  obtain ⟨n,hn⟩ := not_forall.mp (mt mem_iInter.mpr hx)
  rw [h.away n hn] at he
  by_cases hy : y ∈ S n
  · obtain ⟨w,hw,hw'⟩ := h.inside n hy
    exact (hn ((s.e n).injective (hw'.trans he.symm) ▸ hw)).elim
  · exact (s.e n).injective (he.trans (h.away n hy))
-- END READER separated

-- BEGIN READER fibers
theorem fibers (h : Limit s p f) : CellMap (⋂ n, S n) f := by
  intro x y
  constructor
  · intro he
    by_cases hxy : x = y
    · exact Or.inl hxy
    · exact Or.inr ⟨by_contra fun hx => hxy (separated h he hx),
        by_contra fun hy => hxy (separated h he.symm hy).symm⟩
  · rintro (rfl | ⟨hx,hy⟩)
    · rfl
    · exact (h.fiber x hx).trans (h.fiber y hy).symm
-- END READER fibers

-- BEGIN READER collapse
theorem collapse [CompactSpace X] (hn : Antitone S)
    (hS : ∀ n, IsClosed (S n)) (ha : (⋂ n, S n).Nonempty) (hc : CanShrink S) :
    ∃ g : X → X, Continuous g ∧ Function.Surjective g ∧
      CellMap (⋂ n, S n) g ∧ EqOn g id (S 0)ᶜ := by
  obtain ⟨s⟩ := stages hc
  obtain ⟨p,hp⟩ := landing s hn hS ha
  choose g hg using endpoint s hn hp
  have h : Limit s p g := ⟨fun x => (hg x).1, fun n x => (hg x).2.1 n,
    fun n x => (hg x).2.2 n⟩
  refine ⟨g, continuous h, onto h ha, fibers h, ?_⟩
  have h0 := h.away 0
  rw [s.start] at h0
  exact h0
-- END READER collapse

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y]

-- BEGIN READER compare
theorem compare [CompactSpace X] {A : Set X} {q : X → Y}
    (c : Continuous f) (u : Function.Surjective f) (m : CellMap A f)
    (cq : Continuous q) (uq : Function.Surjective q) (mq : CellMap A q) :
    ∃ e : X ≃ₜ Y, ∀ x, e (f x) = q x := by
  have hf := IsQuotientMap.of_surjective_continuous u c
  choose r hr using u
  let b : X → Y := fun x => q (r x)
  have eq : ∀ x, b (f x) = q x := fun x =>
    (mq _ _).mpr ((m _ _).mp (hr (f x)))
  have inj : Function.Injective b := by
    intro x y hxy
    exact (hr x).symm.trans (((m _ _).mpr ((mq _ _).mp hxy)).trans (hr y))
  have sur : Function.Surjective b := by
    intro y
    obtain ⟨x,rfl⟩ := uq y
    exact ⟨f x, eq x⟩
  have cb : Continuous b := by
    apply hf.continuous_iff.mpr
    rwa [show b ∘ f = q from funext eq]
  let e := Equiv.ofBijective b ⟨inj,sur⟩
  exact ⟨(show Continuous e from cb).homeoOfEquivCompactToT2,eq⟩
-- END READER compare

-- BEGIN READER side
theorem side [CompactSpace X] (hn : Antitone S)
    (hS : ∀ n, IsClosed (S n)) (ha : (⋂ n, S n).Nonempty) (hc : CanShrink S)
    {q : X → Y} (cq : Continuous q) (uq : Function.Surjective q)
    (mq : CellMap (⋂ n, S n) q) :
    ∃ e : X ≃ₜ Y, EqOn e q (S 0)ᶜ := by
  obtain ⟨g,c,u,m,hg⟩ := collapse hn hS ha hc
  obtain ⟨e,he⟩ := compare c u m cq uq mq
  exact ⟨e,fun x hx => (congrArg e (hg hx)).symm.trans (he x)⟩
-- END READER side

-- BEGIN READER singleton
theorem singleton [CompactSpace X] {q : X → Y} (cq : Continuous q)
    (cg : Continuous (q ∘ f)) (x : X) (h : ∀ z, q z = q (f x) → z = f x) :
    ContinuousAt f x := by
  intro V hV
  have t := cq.isClosedMap.eventually_nhds_fiber (p := fun z => z ∈ V)
    (q (f x)) (fun z hz => by rw [h z hz]; exact hV)
  have u := (cg.tendsto x).eventually t
  exact u.mono fun z hz => hz (f z) rfl
-- END READER singleton

-- BEGIN READER release
theorem release [CompactSpace X] {A B U : Set X} {q r : X → Y}
    (cq : Continuous q) (cr : Continuous r)
    (pair : ∀ x y, q x = q y ↔ x = y ∨ x ∈ A ∧ y ∈ A ∨ x ∈ B ∧ y ∈ B)
    (same : ∀ x y, r x = r y ↔ q x = q y)
    (hu : IsOpen U) (ha : A ⊆ U) (fix : EqOn r q U)
    (back : ∀ x, ∃ z, q z = r x) (miss : ∀ x z, q z = r x → z ∉ B) :
    ∃ g : X → X, Continuous g ∧ EqOn g id U ∧ q ∘ g = r ∧ CellMap B g := by
  classical
  choose k hk using back
  let g := fun x => if x ∈ U then x else k x
  have gu : EqOn g id U := fun x hx => ite_eq_left hx
  have lift : ∀ x, q (g x) = r x := by
    intro x
    by_cases h : x ∈ U
    · rw [gu h]
      exact (fix h).symm
    · simp only [g, ite_eq_right h, hk]
  have unique : ∀ x, x ∉ A → ∀ z, q z = q (g x) → z = g x := by
    intro x hx z hz
    rcases (pair _ _).mp hz with he | ⟨_,h⟩ | ⟨_,h⟩
    · exact he
    · have h' : q (g x) = q x := (same _ _).mp ((fix (ha h)).trans (lift x))
      rcases (pair _ _).mp h' with e | t | t
      · exact (hx (e ▸ h)).elim
      · exact (hx t.2).elim
      · exact (miss x _ (lift x) t.1).elim
    · exact (miss x _ (lift x) h).elim
  refine ⟨g, continuous_iff_continuousAt.mpr ?_, gu, funext lift, ?_⟩
  · intro x
    by_cases h : x ∈ A
    · exact continuousAt_id.congr ((hu.eventually_mem (ha h)).mono fun _ hz => (gu hz).symm)
    · exact singleton cq (by rw [show q ∘ g = r from funext lift]; exact cr) x (unique x h)
  · intro x y
    constructor
    · intro e
      have h := (same x y).mp ((lift x).symm.trans ((congrArg q e).trans (lift y)))
      rcases (pair _ _).mp h with eq | ⟨hx,hy⟩ | t
      · exact Or.inl eq
      · exact Or.inl ((gu (ha hx)).symm.trans (e.trans (gu (ha hy))))
      · exact Or.inr t
    · rintro (rfl | ⟨hx,hy⟩)
      · rfl
      have h : y ∉ A := fun hm => miss y y (fix (ha hm)).symm hy
      exact unique y h _ ((lift x).trans (((same _ _).mpr
        ((pair _ _).mpr (Or.inr (Or.inr ⟨hx,hy⟩)))).trans (lift y).symm))
-- END READER release

-- BEGIN READER embed
theorem embed [CompactSpace X] {A U W : Set X} {q r : X → Y}
    (cq : Continuous q) (cr : Continuous r) (mq : CellMap A q)
    (same : ∀ x y, r x = r y ↔ q x = q y)
    (hu : IsOpen U) (ha : A ⊆ U) (fix : EqOn r q U) (sub : A ⊆ W)
    (back : ∀ x, ∃ z ∈ W, q z = r x) :
    ∃ g : X → X, IsClosedEmbedding g ∧ EqOn g id U ∧ range g ⊆ W := by
  obtain ⟨g,cg,gu,lift,mg⟩ := release (B := ∅) cq cr
    (by simpa only [CellMap, mem_empty_iff_false, and_false, or_false] using mq)
    same hu ha fix (fun x => (back x).imp fun _ h => h.2) (by simp)
  refine ⟨g,cg.isClosedEmbedding (fun x y h => ((mg _ _).mp h).elim id
    fun t => (notMem_empty _ t.1).elim),gu,?_⟩
  rintro _ ⟨x,rfl⟩
  obtain ⟨z,hz,h⟩ := back x
  rcases (mq _ _).mp (h.trans (congrFun lift x).symm) with e | t
  · exact e ▸ hz
  · exact sub t.2
-- END READER embed
def clip (t x : ℝ) := max (-t) (min x t)

def slope (t c x : ℝ) := clip t x + c * (x - clip t x)

-- BEGIN READER clip_move
theorem clip_move {t c : ℝ} (ht : 0 < t) (hc : 0 < c) (x : ℝ) :
    clip t (slope t c x) = clip t x := by
  rcases le_total x (-t) with h | h
  · have d : clip t x = -t := max_eq_left ((min_le_left _ _).trans h)
    rw [slope, d]
    exact max_eq_left ((min_le_left _ _).trans
      (add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos hc.le (sub_nonpos.mpr h))))
  rcases le_total x t with k | k
  · have d : clip t x = x := by rw [clip, min_eq_left k, max_eq_right h]
    simp only [slope, d, sub_self, mul_zero, add_zero]
  · have a : -t ≤ t := by linarith
    have d : clip t x = t := by rw [clip, min_eq_right k, max_eq_right a]
    have b : t ≤ slope t c x := by
      rw [slope, d]
      exact le_add_of_nonneg_right (mul_nonneg hc.le (sub_nonneg.mpr k))
    rw [clip, min_eq_right b, max_eq_right a, d]
-- END READER clip_move

-- BEGIN READER reverse
theorem reverse {t c : ℝ} (ht : 0 < t) (hc : 0 < c) (x : ℝ) :
    slope t c⁻¹ (slope t c x) = x := by
  rw [slope, clip_move ht hc, slope, add_sub_cancel_left, inv_mul_cancel_left₀ hc.ne']
  exact add_sub_cancel _ _
-- END READER reverse

-- BEGIN READER cube
theorem cube {n : ℕ} {K V : Set (Fin n → ℝ)} (hc : IsCompact K) {a : Fin n → ℝ}
    (hv : V ∈ 𝓝 a) :
    ∃ e : (Fin n → ℝ) ≃ₜ (Fin n → ℝ), MapsTo e K V ∧
      ∃ U, IsOpen U ∧ a ∈ U ∧ EqOn e id U := by
  obtain ⟨ε,hε,hs⟩ := Metric.mem_nhds_iff.mp hv
  obtain ⟨r,hr⟩ := hc.isBounded.subset_ball a
  let R := max 1 r
  have hR : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let t := ε / 2
  have ht := half_pos hε
  let c := t / (R + t)
  have hpos : 0 < t := ht
  have h : 0 < c := div_pos hpos (add_pos hR hpos)
  let T : ℝ → ℝ ≃ₜ ℝ := fun b => {
    toFun := fun x => b + slope t c (x - b)
    invFun := fun x => b + slope t c⁻¹ (x - b)
    left_inv := fun x => by simp only [add_sub_cancel_left, reverse hpos h, add_sub_cancel]
    right_inv := fun x => by
      have e := reverse hpos (inv_pos.mpr h) (x - b)
      rw [inv_inv] at e
      simp only [add_sub_cancel_left, e, add_sub_cancel]
    continuous_toFun := by unfold slope clip; fun_prop
    continuous_invFun := by unfold slope clip; fun_prop }
  let e := Homeomorph.piCongrRight fun i => T (a i)
  refine ⟨e, ?_, Metric.ball a t, Metric.isOpen_ball, Metric.mem_ball_self hpos, ?_⟩
  · intro x hx
    apply hs
    refine (dist_pi_lt_iff hε).mpr fun i => ?_
    have d := (dist_pi_lt_iff hR).mp ((Metric.mem_ball.mp (hr hx)).trans_le (le_max_right 1 r)) i
    rw [Real.dist_eq] at d ⊢
    change |a i + slope t c (x i - a i) - a i| < ε
    rw [add_sub_cancel_left, slope]
    have bound : |clip t (x i - a i)| ≤ t := abs_le.mpr
      ⟨le_max_left _ _, max_le (by linarith) (min_le_right _ _)⟩
    have b := (abs_sub _ _).trans_lt (add_lt_add_of_lt_of_le d bound)
    apply (abs_add_le _ _).trans_lt
    rw [abs_mul, abs_of_pos h]
    have b' := mul_lt_mul_of_pos_left b h
    have eq : c * (R + t) = t := div_mul_cancel₀ _ (add_pos hR hpos).ne'
    linarith [show t = ε / 2 from rfl]
  · intro x hx
    funext i
    have d := (dist_pi_lt_iff hpos).mp (Metric.mem_ball.mp hx) i
    rw [Real.dist_eq] at d
    have b : clip t (x i - a i) = x i - a i := by
      rw [clip, min_eq_left (abs_lt.mp d).2.le, max_eq_right (abs_lt.mp d).1.le]
    change a i + slope t c (x i - a i) = x i
    rw [slope, b, sub_self, mul_zero, add_zero, add_sub_cancel]
-- END READER cube

-- BEGIN READER room
theorem room [CompactSpace X] {q : X → Y} (cq : Continuous q)
    {a : Y} (ha : a ∈ interior (range q)) {W : Set X}
    (ho : IsOpen W) (hw : q ⁻¹' {a} ⊆ W) : q '' W ∈ 𝓝 a := by
  have h := cq.isClosedMap.eventually_nhds_fiber (p := fun x => x ∈ W)
    a (fun _ hx => ho.mem_nhds (hw hx))
  apply Filter.mem_of_superset (Filter.inter_mem (mem_interior_iff_mem_nhds.mp ha) h)
  rintro y ⟨⟨x,rfl⟩,h'⟩
  exact ⟨x,h' x rfl,rfl⟩
-- END READER room

-- BEGIN READER one
theorem one [CompactSpace X] {n : ℕ} {q : X → Fin n → ℝ}
    (cq : Continuous q) {a : Fin n → ℝ} (ha : a ∈ interior (range q))
    {A W : Set X} (fiber : ∀ x, q x = a ↔ x ∈ A) (mq : CellMap A q)
    (ho : IsOpen W) (hw : A ⊆ W) :
    ∃ g : X → X, IsClosedEmbedding g ∧ A ⊆ interior (range g) ∧ range g ⊆ W ∧
      ∃ U, IsOpen U ∧ A ⊆ U ∧ EqOn g id U := by
  have h := room cq ha ho (fun x hx => hw ((fiber x).mp hx))
  obtain ⟨e,he,V,hv,va,ef⟩ := cube (isCompact_range cq) h
  have sub : A ⊆ q ⁻¹' V := fun x hx => mem_preimage.mpr ((fiber x).mpr hx ▸ va)
  obtain ⟨g,cg,gu,gw⟩ := embed cq (e.continuous.comp cq) mq
    (fun x y => e.injective.eq_iff) (hv.preimage cq) sub
    (fun _ hx => ef hx) hw (fun x => he (mem_range_self x))
  refine ⟨g,cg,?_,gw,_,hv.preimage cq,sub,gu⟩
  exact sub.trans (interior_maximal (fun x hx => ⟨x,gu hx⟩) (hv.preimage cq))
-- END READER one

-- BEGIN READER surround
theorem surround [CompactSpace X] {m n : ℕ} {j : X → Fin m → ℝ}
    (cj : Continuous j) (ij : Function.Injective j)
    {q : X → Fin n → ℝ} (cq : Continuous q) {a b : Fin n → ℝ} (ab : a ≠ b)
    (ha : a ∈ interior (range q)) (hb : b ∈ interior (range q))
    (inside : ∀ x, q x = a → j x ∈ interior (range j))
    (pair : ∀ x y, q x = q y ↔ x = y ∨ q x = a ∧ q y = a ∨ q x = b ∧ q y = b)
    {W : Set X} (ho : IsOpen W) (hw : q ⁻¹' {b} ⊆ W) :
    ∃ g : X → X, IsClosedEmbedding g ∧ q ⁻¹' {b} ⊆ interior (range g) ∧
      range g ⊆ W ∧ ∃ U, IsOpen U ∧ q ⁻¹' {b} ⊆ U ∧ EqOn g id U := by
  let D := j ⁻¹' interior (range j)
  have hh := room cq ha (isOpen_interior.preimage cj) (fun x hx => inside x hx)
  have h : q '' D ∩ {b}ᶜ ∈ 𝓝 a := Filter.inter_mem hh
    (isClosed_singleton.isOpen_compl.mem_nhds ab)
  obtain ⟨e,he,V,hv,va,ef⟩ := cube (isCompact_range cq) h
  have sub : q ⁻¹' {a} ⊆ q ⁻¹' V := preimage_mono (singleton_subset_iff.mpr va)
  obtain ⟨g,cg,_,lift,mg⟩ := release (A := q ⁻¹' {a}) (B := q ⁻¹' {b}) cq
    (e.continuous.comp cq) pair (fun x y => e.injective.eq_iff) (hv.preimage cq) sub
    (fun _ hx => ef hx) (fun x => by
      obtain ⟨w,_,hw'⟩ := (he (mem_range_self x)).1
      exact ⟨w,hw'⟩)
    (fun x z hz hz' => (he (mem_range_self x)).2 (hz.symm.trans hz'))
  obtain ⟨p,hp⟩ := interior_subset hb
  have qb : q (g p) = e b := (congrFun lift p).trans (congrArg e hp)
  have ne : e b ≠ a := by
    rw [← show e a = a from ef va]
    exact e.injective.ne ab.symm
  have nb : e b ≠ b := (he (interior_subset hb)).2
  have u : ∀ x, q x = e b → x = g p := by
    intro x hx
    rcases (pair x (g p)).mp (hx.trans qb.symm) with h' | t | t
    · exact h'
    · exact (ne (qb.symm.trans t.2)).elim
    · exact (nb (qb.symm.trans t.2)).elim
  have jp : j (g p) ∈ interior (range j) := by
    obtain ⟨x,hx,heq⟩ := (he (interior_subset hb)).1
    exact u x heq ▸ hx
  have gp : g p ∈ interior (range g) := by
    have d := e.isOpenMap.image_mem_nhds (mem_interior_iff_mem_nhds.mp hb)
    rw [← qb] at d
    have h₁ := cq.continuousAt (x := g p) d
    have h₂ := cq.continuousAt (x := g p) (isClosed_singleton.isOpen_compl.mem_nhds
      (show q (g p) ∈ {a}ᶜ from qb ▸ ne))
    have h₃ := cq.continuousAt (x := g p) (isClosed_singleton.isOpen_compl.mem_nhds
      (show q (g p) ∈ {b}ᶜ from qb ▸ nb))
    apply mem_interior_iff_mem_nhds.mpr
    apply Filter.mem_of_superset (Filter.mem_map.mp (Filter.inter_mem h₁ (Filter.inter_mem h₂ h₃)))
    rintro x ⟨⟨_,⟨y,rfl⟩,h'⟩,hx,hx'⟩
    rcases (pair (g y) x).mp ((congrFun lift y).trans h') with t | t | t
    · exact ⟨y,t⟩
    · exact (hx t.2).elim
    · exact (hx' t.2).elim
  have jgp : j (g p) ∈ interior (range (j ∘ g)) := by
    have t := room cj jp isOpen_interior (fun x hx => ij (show j x = j (g p) from hx) ▸ gp)
    exact mem_interior_iff_mem_nhds.mpr (Filter.mem_of_superset t (by
      rw [range_comp]
      exact image_mono interior_subset))
  apply one (cj.comp cg) jgp _ _ ho hw
  · intro x
    change j (g x) = j (g p) ↔ q x = b
    rw [ij.eq_iff, mg]
    exact ⟨fun h' => h'.elim (fun h'' => h'' ▸ hp) (fun t => t.1),
      fun hx => Or.inr ⟨hx,hp⟩⟩
  · exact fun x y => ij.eq_iff.trans (mg x y)
-- END READER surround

def ShrinksInside (C : Set X) : Prop :=
  ∃ z : X, ∀ K : Set X, IsClosed K → K ⊆ interior C →
    ∀ V ∈ 𝓝 z, ∃ h : X ≃ₜ X, EqOn h id Cᶜ ∧ MapsTo h K V

-- BEGIN READER paste
theorem paste [CompactSpace X] {C : Set X} (hC : IsClosed C)
    (e : C ≃ₜ C) (fix : ∀ x : C, x.val ∉ interior C → e x = x) :
    ∃ g : X ≃ₜ X, EqOn g id Cᶜ ∧ ∀ x : C, g x = e x := by
  classical
  let f := fun x : X => if h : x ∈ C then (e ⟨x,h⟩).val else x
  have inside : ∀ x : C, f x = e x := fun x => dite_eq_left x.property
  have outside : EqOn f id Cᶜ := fun _ hx => dite_eq_right hx
  have onc : ContinuousOn f C := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    rw [show C.domRestrict f = Subtype.val ∘ e from funext inside]
    exact continuous_subtype_val.comp e.continuous
  have off : ContinuousOn f (interior C)ᶜ := by
    refine continuous_id.continuousOn.congr (fun x hx => ?_)
    by_cases h : x ∈ C
    · exact (inside ⟨x,h⟩).trans (congrArg Subtype.val (fix ⟨x,h⟩ hx))
    · exact outside h
  have cf := onc.union_of_isClosed off hC isOpen_interior.isClosed_compl
  rw [show C ∪ (interior C)ᶜ = univ from eq_univ_of_forall
    (fun x => (em (x ∈ interior C)).imp_left fun h => interior_subset h),continuousOn_univ] at cf
  have inj : Function.Injective f := by
    intro x y h
    by_cases hx : x ∈ C
    · have h' := inside ⟨x,hx⟩
      by_cases hy : y ∈ C
      · exact congrArg Subtype.val (e.injective (Subtype.ext
          (h'.symm.trans (h.trans (inside ⟨y,hy⟩)))))
      · have t : (e ⟨x,hx⟩).val = y := h'.symm.trans (h.trans (outside hy))
        exact (hy (t ▸ (e ⟨x,hx⟩).property)).elim
    · by_cases hy : y ∈ C
      · have t : (e ⟨y,hy⟩).val = x := (inside ⟨y,hy⟩).symm.trans (h.symm.trans (outside hx))
        exact (hx (t ▸ (e ⟨y,hy⟩).property)).elim
      · exact (outside hx).symm.trans (h.trans (outside hy))
  have sur : Function.Surjective f := by
    intro x
    by_cases hx : x ∈ C
    · obtain ⟨y,hy⟩ := e.surjective ⟨x,hx⟩
      exact ⟨y,(inside y).trans (congrArg Subtype.val hy)⟩
    · exact ⟨x,outside hx⟩
  let d := Equiv.ofBijective f ⟨inj,sur⟩
  exact ⟨(show Continuous d from cf).homeoOfEquivCompactToT2,outside,inside⟩
-- END READER paste

variable {E : Type*} [NormedAddCommGroup E]

abbrev Disk (E : Type*) [NormedAddCommGroup E] := {x : E // ‖x‖ ≤ 1}

def den (c : ℝ) (x : Disk E) := 1 - ‖x.val‖ + c * ‖x.val‖

-- BEGIN READER positive
theorem positive {c : ℝ} (hc : 0 < c) (x : Disk E) : 0 < den c x := by
  unfold den
  rcases lt_or_eq_of_le x.property with h | h
  · exact add_pos_of_pos_of_nonneg (sub_pos.mpr h) (mul_nonneg hc.le (norm_nonneg _))
  · simpa only [h,sub_self,mul_one,zero_add] using hc
-- END READER positive

variable [NormedSpace ℝ E]

-- BEGIN READER radius
theorem radius {c : ℝ} (hc : 0 < c) (x : Disk E) :
    ‖(c / den c x) • x.val‖ = c * ‖x.val‖ / den c x ∧
    ‖(c / den c x) • x.val‖ ≤ 1 := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hc (positive hc x)), div_mul_eq_mul_div]
  exact ⟨rfl,(div_le_one (positive hc x)).mpr
    (le_add_of_nonneg_left (sub_nonneg.mpr x.property))⟩
-- END READER radius

def radial {c : ℝ} (hc : 0 < c) (x : Disk E) : Disk E :=
  ⟨(c / den c x) • x.val, (radius hc x).2⟩

-- BEGIN READER inverse
theorem inverse {c d : ℝ} (hc : 0 < c) (hd : 0 < d) (h : d * c = 1) (x : Disk E) :
    radial hd (radial hc x) = x := by
  have pos := positive hc x
  have key : den d (radial hc x) = 1 / den c x := by
    unfold den at pos ⊢
    change 1 - ‖(c / den c x) • x.val‖ + d * ‖(c / den c x) • x.val‖ = 1 / den c x
    rw [(radius hc x).1, ← mul_div_assoc, ← mul_assoc d, h, one_mul]
    unfold den
    field_simp
    ring
  apply Subtype.ext
  change (d / den d (radial hc x)) • (c / den c x) • x.val = x.val
  rw [key, smul_smul]
  have eq : d / (1 / den c x) * (c / den c x) = 1 := by
    field_simp
    exact h
  rw [eq, one_smul]
-- END READER inverse

-- BEGIN READER disk
theorem disk {c : ℝ} (hc : 0 < c) :
    ∃ h : Disk E ≃ₜ Disk E, (∀ x, h x = radial hc x) ∧
      ∀ x : Disk E, ‖x.val‖ = 1 → h x = x := by
  have ct : ∀ {d : ℝ} (hd : 0 < d), Continuous (radial (E := E) hd) := by
    intro d hd
    exact Continuous.subtype_mk ((continuous_const.div (show Continuous (den (E := E) d)
      by unfold den; fun_prop) (fun x => (positive hd x).ne')).smul continuous_subtype_val) _
  let h : Disk E ≃ₜ Disk E := {
    toFun := radial hc
    invFun := radial (inv_pos.mpr hc)
    left_inv := inverse hc _ (inv_mul_cancel₀ hc.ne')
    right_inv := inverse _ hc (mul_inv_cancel₀ hc.ne')
    continuous_toFun := ct _
    continuous_invFun := ct _ }
  refine ⟨h,fun x => rfl,fun x hx => Subtype.ext ?_⟩
  change (c / den c x) • x.val = x.val
  rw [den,hx,sub_self,mul_one,zero_add,div_self hc.ne',one_smul]
-- END READER disk

-- BEGIN READER small
theorem small {K : Set (Disk E)} (hk : IsCompact K)
    (hu : ∀ x ∈ K, ‖x.val‖ < 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ h : Disk E ≃ₜ Disk E, (∀ x : Disk E, ‖x.val‖ = 1 → h x = x) ∧
      ∀ x ∈ K, ‖(h x).val‖ < ε := by
  rcases K.eq_empty_or_nonempty with e | ne
  · exact ⟨Homeomorph.refl _,fun _ _ => rfl, by simp [e]⟩
  obtain ⟨z,hz,top⟩ := hk.exists_isMaxOn ne continuous_subtype_val.norm.continuousOn
  let c := ε * (1 - ‖z.val‖)
  have hc : 0 < c := mul_pos hε (sub_pos.mpr (hu z hz))
  obtain ⟨h,eq,hf⟩ := disk (E := E) hc
  refine ⟨h,hf,fun x hx => ?_⟩
  rw [eq]
  change ‖(c / den c x) • x.val‖ < ε
  rw [(radius hc x).1, div_lt_iff₀ (positive hc x)]
  have h₁ : c * ‖x.val‖ < c := mul_lt_of_lt_one_right hc (hu x hx)
  have h₂ : ‖x.val‖ ≤ ‖z.val‖ := top hx
  exact h₁.trans_le (mul_le_mul_of_nonneg_left
    ((sub_le_sub_left h₂ (1 : ℝ)).trans (le_add_of_nonneg_right
      (mul_nonneg hc.le (norm_nonneg _)))) hε.le)
-- END READER small

-- BEGIN READER shrink
theorem shrink [CompactSpace X] {C : Set X} (hC : IsClosed C)
    (e : C ≃ₜ Disk E) (hi : ∀ x : C, x.val ∈ interior C ↔ ‖(e x).val‖ < 1) :
    ShrinksInside C := by
  let z : Disk E := ⟨0,by simp⟩
  let i : Disk E → X := fun u => (e.symm u).val
  have ci : Continuous i := continuous_subtype_val.comp e.symm.continuous
  refine ⟨i z,fun K hk sub V hv => ?_⟩
  have nb : i ⁻¹' V ∈ 𝓝 z := ci.continuousAt hv
  obtain ⟨ε,hε,hb⟩ := Metric.mem_nhds_iff.mp nb
  have ic : IsClosedEmbedding i :=
    hC.isClosedEmbedding_subtypeVal.comp e.symm.isClosedEmbedding
  have im : ∀ u ∈ i ⁻¹' K, ‖u.val‖ < 1 := by
    intro u hu
    simpa only [Homeomorph.apply_symm_apply] using (hi (e.symm u)).mp (sub hu)
  obtain ⟨h,fix,sq⟩ := small (ic.isCompact_preimage hk.isCompact) im hε
  let d := (e.trans h).trans e.symm
  have fd : ∀ x : C, x.val ∉ interior C → d x = x := by
    intro x hx
    have r := le_antisymm (e x).property (le_of_not_gt (mt (hi x).mpr hx))
    change e.symm (h (e x)) = x
    rw [fix _ r,Homeomorph.symm_apply_apply]
  obtain ⟨g,gc,gd⟩ := paste hC d fd
  refine ⟨g,gc,fun x hx => ?_⟩
  let y : C := ⟨x,interior_subset (sub hx)⟩
  have a : e y ∈ i ⁻¹' K := by
    change (e.symm (e y)).val ∈ K
    rwa [Homeomorph.symm_apply_apply]
  rw [show g x = (d y).val from gd y]
  apply hb (a := h (e y))
  rw [Metric.mem_ball,Subtype.dist_eq,show z.val = 0 from rfl,dist_zero_right]
  exact sq _ a
-- END READER shrink

-- BEGIN READER nested
theorem nested {A W : Set X} (ha : IsClosed A) (ho : IsOpen W) (hw : A ⊆ W)
    (basis : ∀ U : Set X, IsOpen U → A ⊆ U →
      ∃ C : Set X, IsClosed C ∧ A ⊆ interior C ∧ C ⊆ U ∧ ShrinksInside C) :
    ∃ D : ℕ → Set X, Antitone D ∧ (∀ n, IsClosed (D n)) ∧ (⋂ n, D n) = A ∧
      D 0 ⊆ W ∧ CanShrink D := by
  let Cell := {C : Set X // IsClosed C ∧ A ⊆ interior C ∧ ShrinksInside C}
  have step' : ∀ (n : ℕ) (C : Cell), ∃ E : Cell,
      E.val ⊆ interior C.val ∩ ⋃ a ∈ A, Metric.ball a (1 / (n + 1 : ℝ)) := by
    intro n C
    have t : 0 < 1 / (n + 1 : ℝ) := by positivity
    have h := basis (interior C.val ∩ ⋃ a ∈ A, Metric.ball a (1 / (n + 1 : ℝ)))
      (isOpen_interior.inter (isOpen_iUnion fun _ => isOpen_iUnion fun _ => Metric.isOpen_ball))
      (fun x hx => ⟨C.property.2.1 hx, mem_iUnion₂.mpr ⟨x,hx,Metric.mem_ball_self t⟩⟩)
    obtain ⟨E,e,a,r,s'⟩ := h
    exact ⟨⟨E,e,a,s'⟩,r⟩
  choose next' hn using step'
  obtain ⟨C,c,u,v,w⟩ := basis W ho hw
  let seq : ℕ → Cell := Nat.rec (⟨C,c,u,w⟩ : Cell) next'
  let D := fun n => (seq n).val
  have hsub : ∀ n, D (n + 1) ⊆ interior (D n) :=
    fun n => (hn n (seq n)).trans inter_subset_left
  refine ⟨D,antitone_nat_of_succ_le (fun n => (hsub n).trans interior_subset),
    fun n => (seq n).property.1, ?_,v,?_⟩
  · refine Subset.antisymm ?_ (subset_iInter fun n => (seq n).property.2.1.trans interior_subset)
    intro x hx
    rw [← ha.closure_eq, Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨n,hn'⟩ := exists_nat_one_div_lt hε
    obtain ⟨a,ha',hxa⟩ := mem_iUnion₂.mp (hn n (seq n) (mem_iInter.mp hx (n+1))).2
    exact ⟨a,ha',(Metric.mem_ball.mp hxa).trans hn'⟩
  · intro n
    obtain ⟨z,hz⟩ := (seq n).property.2.2
    exact ⟨z,hz _ (seq (n+1)).property.1 (hsub n)⟩
-- END READER nested

-- BEGIN READER recognize
theorem recognize [CompactSpace X] {A W : Set X} (ha : IsClosed A) (ne : A.Nonempty)
    (ho : IsOpen W) (hw : A ⊆ W)
    (basis : ∀ U : Set X, IsOpen U → A ⊆ U →
      ∃ C : Set X, IsClosed C ∧ A ⊆ interior C ∧ C ⊆ U ∧ ShrinksInside C)
    {q : X → Y} (cq : Continuous q) (uq : Function.Surjective q) (mq : CellMap A q) :
    ∃ e : X ≃ₜ Y, EqOn e q Wᶜ := by
  obtain ⟨D,hn,hD,hA,hW,hc⟩ := nested ha ho hw basis
  rw [← hA] at ne mq
  obtain ⟨e,he⟩ := side hn hD ne hc cq uq mq
  exact ⟨e,he.mono (compl_subset_compl.mpr hW)⟩
-- END READER recognize

-- BEGIN READER cellular
theorem cellular [CompactSpace X] {A W : Set X} (ha : IsClosed A) (ne : A.Nonempty)
    (ho : IsOpen W) (hw : A ⊆ W)
    (basis : ∀ U : Set X, IsOpen U → A ⊆ U →
      ∃ C : Set X, IsClosed C ∧ A ⊆ interior C ∧ C ⊆ U ∧
        ∃ d : C ≃ₜ Disk E, ∀ x : C, x.val ∈ interior C ↔ ‖(d x).val‖ < 1)
    {q : X → Y} (cq : Continuous q) (uq : Function.Surjective q) (mq : CellMap A q) :
    ∃ e : X ≃ₜ Y, EqOn e q Wᶜ := by
  apply recognize ha ne ho hw _ cq uq mq
  intro U hU hA
  obtain ⟨C,c,u,v,d,hd⟩ := basis U hU hA
  exact ⟨C,c,u,v,shrink c d hd⟩
-- END READER cellular

end RicciFlow.Topology.BrownCollapse
