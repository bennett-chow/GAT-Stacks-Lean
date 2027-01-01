/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.GeometricCutoff
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith

/-!
# One accuracy bound on two successive intervals

The construction in Morgan and Tian, Chapter 17, replaces the provisional
ceiling on the preceding interval when the next one has been chosen. The
actual control is chosen only after all ceilings have been finalized.
The geometric input that makes the successive choices possible is separate.
-/

namespace RicciFlow.Poincare.TwoIntervals

-- BEGIN READER smooth_start
theorem smooth_start {R r : ℝ} (h : R ≤ 12) (hr : 0 < r) (hs : r ≤ 1 / 4) :
    R < (r ^ 2)⁻¹ := by
  rw [← one_div, lt_div_iff₀ (by positivity : 0 < r ^ 2)]
  have hb : r ^ 2 ≤ (1 / 4 : ℝ) ^ 2 := pow_le_pow_left₀ hr.le hs 2
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right h (sq_nonneg r)) (by linarith)
-- END READER smooth_start

-- BEGIN READER uniform
theorem uniform :
    (∀ r ∈ Set.Ioc (0 : ℝ) 1, ∃ κ : ℝ, 0 < κ ∧ κ ≤ r) ∧
      ¬ ∃ κ : ℝ, 0 < κ ∧ ∀ r ∈ Set.Ioc (0 : ℝ) 1, κ ≤ r := by
  refine ⟨fun r hr => ⟨r, hr.1, le_rfl⟩, ?_⟩
  rintro ⟨κ, hk, h⟩
  exact (half_lt_self hk).not_ge
    ((h (min (κ / 2) 1) ⟨lt_min (half_pos hk) one_pos, min_le_right _ _⟩).trans
      (min_le_left _ _))
-- END READER uniform

-- BEGIN READER combine
theorem combine {X : Type*} {r₀ κ₀ d₀ κ : ℝ} (e : ℝ → ℝ)
    (C N : ℝ → X → Prop) (allowed : ℝ → X → Prop)
    (down : ∀ {a u : ℝ} {x : X}, u ≤ a → allowed u x → allowed a x)
    (hk : κ ∈ Set.Ioc 0 κ₀)
    (nc : ∀ r ∈ Set.Ioc 0 r₀, e r ∈ Set.Ioc 0 d₀ ∧ ∀ x, allowed (e r) x → C r x → N κ x)
    (cn : ∃ r ∈ Set.Ioc 0 r₀, ∃ u ∈ Set.Ioc 0 (e r), ∀ x, allowed u x → C r x) :
    κ ∈ Set.Ioc 0 κ₀ ∧ ∃ r ∈ Set.Ioc 0 r₀, ∃ u ∈ Set.Ioc 0 d₀,
      ∀ x, allowed u x → C r x ∧ N κ x := by
  obtain ⟨r, hr, u, hu, hc⟩ := cn
  obtain ⟨he, hn⟩ := nc r hr
  exact ⟨hk, r, hr, u, ⟨hu.1, hu.2.trans he.2⟩, fun x hx =>
    ⟨hc x hx, hn x (down hu.2 hx) (hc x hx)⟩⟩
-- END READER combine

-- BEGIN READER schedule
theorem schedule {S : Type*} (init : S) (good : S → Prop)
    (cap : S → ℝ) (step : S → S → Prop) (hi : good init)
    (hp : ∀ s, good s → 0 < cap s)
    (extend : ∀ s, good s → ∃ t, good t ∧ step s t ∧ cap t ≤ cap s) :
    ∃ seq : ℕ → S, seq 0 = init ∧ (∀ n, good (seq n)) ∧
      (∀ n, step (seq n) (seq (n + 1))) ∧
      (∀ n, 0 < cap (seq n)) ∧ Antitone (cap ∘ seq) := by
  let next (s : Subtype good) : Subtype good :=
    ⟨(extend s s.property).choose, (extend s s.property).choose_spec.1⟩
  let f (n : ℕ) := Nat.rec (motive := fun _ => Subtype good)
    ⟨init, hi⟩ (fun _ s => next s) n
  refine ⟨fun n => f n, rfl, fun n => (f n).property,
    fun n => (extend (f n) (f n).property).choose_spec.2.1,
    fun n => hp (f n) (f n).property, antitone_nat_of_succ_le ?_⟩
  intro n
  exact (extend (f n) (f n).property).choose_spec.2.2
-- END READER schedule

/-- Right endpoints of the half-open time intervals, including the first. -/
noncomputable def edge (i : ℕ) : ℝ := 2 ^ i / 32

-- BEGIN READER edges
theorem edges : StrictMono edge ∧ ∀ t : ℝ, ∃ i : ℕ, t < edge i := by
  constructor
  · exact fun i j h => div_lt_div_of_pos_right
      (pow_lt_pow_right₀ (by norm_num : (1 : ℝ) < 2) h) (by norm_num)
  · intro t
    obtain ⟨i, hi⟩ := pow_unbounded_of_one_lt (t * 32) (by norm_num : (1 : ℝ) < 2)
    exact ⟨i, (lt_div_iff₀ (by norm_num : (0 : ℝ) < 32)).mpr hi⟩
-- END READER edges

/-- The first right endpoint strictly after t. We only need t ≥ 0. -/
noncomputable def index (t : ℝ) : ℕ := Nat.find (edges.2 t)

-- BEGIN READER right
theorem right (t : ℝ) (j : ℕ) : index t ≤ j ↔ t < edge j := by
  constructor
  · intro h
    have he : t < edge (index t) := Nat.find_spec (edges.2 t)
    exact he.trans_le (edges.1.monotone h)
  · exact Nat.find_min' (edges.2 t)
-- END READER right

-- BEGIN READER later
theorem later : Monotone index := by
  intro s t h
  exact (right s _).mpr (h.trans_lt ((right t _).mp le_rfl))
-- END READER later

-- BEGIN READER belongs
theorem belongs {t : ℝ} (j : ℕ) :
    index t = j + 1 ↔ t ∈ Set.Ico (edge j) (edge (j + 1)) := by
  rw [Set.mem_Ico, ← right, ← not_lt, ← right]
  omega
-- END READER belongs

-- BEGIN READER endpoint
theorem endpoint (j : ℕ) : index (edge j) = j + 1 := by
  exact (belongs _).mpr ⟨le_rfl, edges.1 (Nat.lt_succ_self j)⟩
-- END READER endpoint

variable {d : ℕ → ℝ}

/-- After stage n the entries with indices less than n are final.
At n the entry is provisional. Only j ≤ n belongs to the finite list. -/
def atStage (d : ℕ → ℝ) (n j : ℕ) : ℝ := d (min (j + 1) n)

-- BEGIN READER pair
theorem pair (d : ℕ → ℝ) (n : ℕ) :
    atStage d (n + 1) n = d (n + 1) ∧
    atStage d (n + 1) (n + 1) = d (n + 1) := by
  simp [atStage]
-- END READER pair

-- BEGIN READER finalizes
theorem finalizes (d : ℕ → ℝ) {j n : ℕ} (h : j < n) :
    atStage d n j = d (j + 1) := by
  exact congrArg d (min_eq_left h)
-- END READER finalizes

-- BEGIN READER compatible
theorem compatible (hd : Antitone d) {δ : ℝ} {j n : ℕ} (h : δ ≤ d (j + 1)) :
    δ ≤ atStage d n j := by
  exact h.trans (hd (min_le_left (j + 1) n))
-- END READER compatible

variable {T : Type*} {band : T → ℕ} {δ : T → ℝ}

-- BEGIN READER both
theorem both (hd : Antitone d) (hc : ∀ t, δ t ≤ d (band t + 1))
    {n : ℕ} {t : T} (h : n ≤ band t) : δ t ≤ d (n + 1) := by
  exact (hc t).trans (hd (Nat.succ_le_succ h))
-- END READER both

variable [Preorder T]

-- BEGIN READER interval
theorem interval (hd : Antitone d) (hc : ∀ t, δ t ≤ d (band t + 1))
    (hb : Monotone band) {n : ℕ} {a b : T} (ha : band a = n) {t : T}
    (ht : t ∈ Set.Icc a b) : δ t ≤ d (n + 1) := by
  exact both hd hc (ha ▸ hb ht.1)
-- END READER interval

-- BEGIN READER choose
theorem choose (hd : Antitone d) (hp : ∀ j, 0 < d j)
    (hb : Monotone band) {u : ℝ} (hu : 0 < u) :
    ∃ f : T → ℝ, Antitone f ∧ (∀ t, 0 < f t) ∧
      (∀ t, f t < u) ∧ (∀ t, f t < d (band t + 1)) ∧
      (∀ t n, f t ≤ atStage d n (band t)) ∧
      (∀ n t, n ≤ band t → f t ≤ d (n + 1)) := by
  let f (t : T) : ℝ := min u (d (band t + 1)) / 2
  have hf (t : T) : f t < min u (d (band t + 1)) :=
    half_lt_self (lt_min hu (hp _))
  have hcut (t : T) := (hf t).trans_le (min_le_right _ _)
  refine ⟨f, ?_, fun t => half_pos (lt_min hu (hp _)),
    fun t => (hf t).trans_le (min_le_left _ _), hcut,
    fun t n => compatible hd (hcut t).le,
    fun n t h => both hd (fun s => (hcut s).le) h⟩
  intro s t hst
  exact div_le_div_of_nonneg_right
    (min_le_min_left _ (hd (Nat.succ_le_succ (hb hst)))) (by norm_num)
-- END READER choose

-- BEGIN READER floor
theorem floor (hδ : Antitone δ) {r : T → ℝ} (hr : Antitone r)
    (hδp : ∀ t, 0 < δ t) (hrp : ∀ t, 0 < r t) {h : ℝ → ℝ → ℝ}
    (hm : ∀ {x y u v}, 0 < x → x ≤ y → 0 < u → u ≤ v → h x u ≤ h y v)
    (hp : ∀ x u, 0 < x → 0 < u → 0 < h x u) (b : T) :
    0 < h (δ b * r b) (δ b) ∧
      ∀ t ≤ b, h (δ b * r b) (δ b) ≤ h (δ t * r t) (δ t) := by
  have pos := mul_pos (hδp b) (hrp b)
  refine ⟨hp _ _ pos (hδp b), fun t ht => ?_⟩
  exact hm pos (mul_le_mul (hδ ht) (hr ht) (hrp b).le (hδp t).le) (hδp b) (hδ ht)
-- END READER floor

-- BEGIN READER strict_fit
theorem strict_fit {δ h r b r₀ : ℝ} (hr : r ≤ r₀) (hp : 0 < r₀)
    (hδ : 0 < δ) (hu : δ < min 1 (b / r₀)) (hs : h ≤ δ ^ 2 * r) : h < b := by
  have hd : δ ^ 2 < δ := by
    rw [sq]
    exact mul_lt_of_lt_one_right hδ (hu.trans_le (min_le_left _ _))
  have hb := (lt_div_iff₀ hp).mp (hu.trans_le (min_le_right _ _))
  exact hs.trans_lt ((mul_le_mul_of_nonneg_left hr (sq_nonneg _)).trans_lt
    ((mul_lt_mul_of_pos_right hd hp).trans hb))
-- END READER strict_fit

-- BEGIN READER controls
theorem controls (hd : Antitone d) (hp : ∀ j, 0 < d j)
    (r : ℕ → ℝ) (hr : Antitone r) (hrp : ∀ j, 0 < r j)
    {b : ℝ} (hb : 0 < b) :
    ∃ f : ℝ → ℝ, Antitone f ∧ (∀ t, 0 < f t) ∧
      (∀ t, f t < d 0) ∧ (∀ t, f t < d (index t + 1)) ∧
      (∀ t n, f t ≤ atStage d n (index t)) ∧
      (∀ j t, edge j ≤ t → f t ≤ d (j + 2)) ∧
      (∀ t, f t ^ 2 * r (index t) < b) := by
  have hu := lt_min one_pos (div_pos hb (hrp 0))
  obtain ⟨f, hm, hpos, hsmall, hfinal, hstage, hpair⟩ := choose hd hp later hu
  refine ⟨f, hm, hpos, fun t => (hfinal t).trans_le (hd (Nat.zero_le _)), hfinal,
    hstage, ?_, ?_⟩
  · intro j t ht
    have h := later ht
    rw [endpoint] at h
    exact hpair (j + 1) t h
  · intro t
    exact strict_fit (hr (Nat.zero_le _)) (hrp 0) (hpos t) (hsmall t) le_rfl
-- END READER controls

-- BEGIN READER threshold
theorem threshold {r R r' : ℝ} (hp : 0 < r') (hr : r' ≤ r) (h : (r' ^ 2)⁻¹ ≤ R) :
    (r ^ 2)⁻¹ ≤ R := by
  rw [← one_div] at h ⊢
  exact (one_div_le_one_div_of_le (by positivity : 0 < r' ^ 2)
    (pow_le_pow_left₀ hp.le hr 2)).trans h
-- END READER threshold

-- BEGIN READER earlier
theorem earlier {κ V r : ℝ} (hr : 0 ≤ r) (hv : κ * r ^ 3 ≤ V)
    {κ' : ℝ} (hk : κ' ≤ κ) : κ' * r ^ 3 ≤ V := by
  exact (mul_le_mul_of_nonneg_right hk (pow_nonneg hr _)).trans hv
-- END READER earlier

open DifferentialGeometry.PDE.RicciFlow.Surgery.Topology

-- BEGIN READER preserve
theorem preserve {H : ObservedHistory} {p q : CutoffParameters} {s : ℝ}
    (hs : H.time (Fin.last H.eventCount) < s)
    (old : ∀ i : Fin H.eventCount, GeometricCutoffRecord H i p) :
    ∃ new : ∀ i : Fin H.eventCount, GeometricCutoffRecord H i (p.spliceAt q s),
      ∀ i, (new i).delta = (old i).delta ∧ (new i).order = (old i).order ∧
        (new i).nominalRadius = (old i).nominalRadius ∧
        HEq (new i).neck (old i).neck ∧ (new i).static = (old i).static := by
  have h (i : Fin H.eventCount) : H.time i.succ ≠ s :=
    ((H.time_strictMono.monotone (Fin.le_last i.succ)).trans_lt hs).ne
  refine ⟨fun i => (old i).spliceParametersOfNe (q := q) (h i), fun i => ?_⟩
  exact ⟨(old i).spliceParametersOfNe_delta (h i), (old i).spliceParametersOfNe_order (h i),
    (old i).congrParameters_nominalRadius _ _ _ _ _ _ _ _,
    (old i).spliceParametersOfNe_neck_heq (h i), (old i).spliceParametersOfNe_static (h i)⟩
-- END READER preserve

end RicciFlow.Poincare.TwoIntervals
