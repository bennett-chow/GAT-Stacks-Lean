/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import RicciFlow.Analysis.Elliptic.TestedStokes
import Mathlib.MeasureTheory.Measure.Real
import RicciFlow.Analysis.Elliptic.MeanMixture
import RicciFlow.Analysis.Elliptic.MeanClosure
import RicciFlow.MeasureTheory.Measure.MixingMass

/-! # Extending an affine identity from open sets -/

open Set

namespace MeasureTheory

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]

/-- Equality of finite measures on the open sets determines them.
In particular no boundary-null hypothesis enters the proof. -/
theorem eq_of_open_masses {μ ν : Measure X} [IsFiniteMeasure μ]
    (h : ∀ U, IsOpen U → μ U = ν U) : μ = ν :=
  ext_of_generate_finite _ BorelSpace.measurable_eq isPiSystem_isOpen h (h _ isOpen_univ)

omit [TopologicalSpace X] [BorelSpace X] in
/-- A positive mixture can be taken in measures first and then
evaluated as a real number on a set. -/
theorem real_mass_mixture (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (s t : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t) (S : Set X) :
    (ENNReal.ofReal s • μ + ENNReal.ofReal t • ν).real S =
      s * μ.real S + t * ν.real S := by
  rw [measureReal_def, Measure.add_apply, Measure.smul_apply, Measure.smul_apply,
    smul_eq_mul, smul_eq_mul, ENNReal.toReal_add
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _))
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)),
    ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hs, ENNReal.toReal_ofReal ht]
  rfl

/-- The affine identity extends by uniqueness of finite Borel
measures. Applying it to the *identity* avoids having to extend an
inequality by taking differences of almost equal numbers. -/
theorem HasMixedStokes.slot_affine {n : ℕ} {P : Set (X → ℝ)} {m : (X → ℝ) → Measure X}
    {M : (Fin n → X → ℝ) → Measure X} {i : Fin n} {p q r : Fin n → X → ℝ}
    (h : HasMixedStokes P m n M) (sq : MatchesOff P i p q) (sr : MatchesOff P i p r)
    {t : ℝ} (ht : 0 ≤ t) (one : t ≤ 1)
    (eq : ∀ x, r i x = (1 - t) * p i x + t * q i x) (S : Set X) :
    (M r).real S = (1 - t) * (M p).real S + t * (M q).real S := by
  let _ := h.finite p sq.1
  let _ := h.finite q sq.2.1
  let _ := h.finite r sr.2.1
  have law : M r = ENNReal.ofReal (1 - t) • M p + ENNReal.ofReal t • M q := by
    apply eq_of_open_masses
    intro U hu
    have fin : (ENNReal.ofReal (1 - t) • M p + ENNReal.ofReal t • M q) U ≠ ⊤ := by
      rw [Measure.add_apply, Measure.smul_apply, Measure.smul_apply, smul_eq_mul, smul_eq_mul]
      exact ENNReal.add_ne_top.mpr
        ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _),
          ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)⟩
    rw [← ofReal_measureReal (μ := M r) (s := U),
      ← ofReal_measureReal (μ := ENNReal.ofReal (1 - t) • M p + ENNReal.ofReal t • M q)
        (s := U) fin,
      real_mass_mixture _ _ _ _ (sub_nonneg.mpr one) ht, h.slot_affine_open hu sq sr t eq]
  rw [law, real_mass_mixture _ _ _ _ (sub_nonneg.mpr one) ht]

end MeasureTheory

/-! # Replacing all the factors of a top power -/

open Set

namespace MeasureTheory

variable {X : Type*} {n : ℕ} {u v : X → ℝ} {P : Set (X → ℝ)}

/-- Put v in the slots of s and u elsewhere. -/
noncomputable def massSlots (s : Finset (Fin n)) (u v : X → ℝ) (i : Fin n) : X → ℝ :=
  if i ∈ s then v else u

/-- The tuple remains admissible at every intermediate stage. -/
theorem massSlots_mem (s : Finset (Fin n)) (hu : u ∈ P) (hv : v ∈ P) (i : Fin n) :
    massSlots s u v i ∈ P := by
  unfold massSlots
  split <;> assumption

/-- Replacing a new slot changes no other factor. -/
theorem massSlots_insert {i : Fin n} (s : Finset (Fin n)) (hu : u ∈ P) (hv : v ∈ P) :
    MatchesOff P i (massSlots s u v) (massSlots (insert i s) u v) := by
  refine ⟨massSlots_mem s hu hv, massSlots_mem _ hu hv, fun j hj => ?_⟩
  simp [massSlots, hj]

namespace HasMixedStokes

variable [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
  {m : (X → ℝ) → Measure X} {M : (Fin n → X → ℝ) → Measure X} {U : Set X}

/-- Pass between the two top powers one factor at a time. This works
also for degree zero, where both tuples are empty. -/
theorem diagonal_equal (h : HasMixedStokes P m n M) (hu : u ∈ P) (hv : v ∈ P)
    (ho : IsOpen U) (hyp : U = univ ∨ ∃ c, ∀ x ∈ U, v x - u x = c) :
    m v U = m u U := by
  have keep (s : Finset (Fin n)) : M (massSlots s u v) U = m u U := by
    induction s using Finset.induction_on with
    | empty =>
      have e : massSlots (∅ : Finset (Fin n)) u v = fun _ => u := by
        funext j
        simp [massSlots]
      rw [e, h.diagonal u hu]
    | @insert i s hi ih =>
      refine Eq.trans (h.slot_equal ho (massSlots_insert (i := i) s hu hv) ?_) ih
      simpa [massSlots, hi] using hyp
  have e : massSlots (Finset.univ : Finset (Fin n)) u v = fun _ => v := by
    funext j
    simp [massSlots]
  rw [h.diagonal v hv, ← e]
  exact keep Finset.univ

/-- Translate on every open set and then use Borel uniqueness. -/
theorem shift (h : HasMixedStokes P m n M) (hu : u ∈ P) (r : ℝ)
    (hv : (fun x => u x + r) ∈ P) : m (fun x => u x + r) = m u := by
  let hf := h.finite _ (fun _ => hv)
  rw [← h.diagonal _ hv] at hf
  apply eq_of_open_masses
  intro U ho
  exact h.diagonal_equal hu hv ho (.inr ⟨r, fun x _ => by ring⟩)

end HasMixedStokes

end MeasureTheory

/-! # Keeping a single positive term of the expansion -/

open Set Real

namespace MeasureTheory.HasMixedStokes

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
  {n : ℕ} {m : (X → ℝ) → Measure X} {M : (Fin n → X → ℝ) → Measure X}
  {u v : X → ℝ} {P : Set (X → ℝ)}

/-- Each replaced slot costs at most a factor 1 − t. No symmetry of
the mixed measures or binomial coefficient is required. -/
theorem retain (h : HasMixedStokes P m n M) (hu : u ∈ P) (hv : v ∈ P)
    {t : ℝ} (ht : 0 ≤ t) (one : t ≤ 1)
    (hf : (fun x => (1 - t) * u x + t * v x) ∈ P) (A : Set X) :
    (1 - t) ^ n * (m u).real A ≤ (m (fun x => (1 - t) * u x + t * v x)).real A := by
  let f := fun x => (1 - t) * u x + t * v x
  have pos := sub_nonneg.mpr one
  have keep (s : Finset (Fin n)) :
      (1 - t) ^ s.card * (m u).real A ≤ (M (massSlots s u f)).real A := by
    induction s using Finset.induction_on with
    | empty =>
      have eq : massSlots (∅ : Finset (Fin n)) u f = fun _ => u := by
        funext j
        simp [massSlots]
      rw [eq, ← h.diagonal u hu, Finset.card_empty, pow_zero, one_mul]
    | @insert i s hi ih =>
      let p := massSlots s u f
      let q := fun j => if j = i then v else p j
      have sq : MatchesOff P i p q := by
        refine ⟨massSlots_mem s hu hf, fun j => ?_, fun j hj => by simp [q, hj]⟩
        by_cases hj : j = i
        · simpa [q, hj] using hv
        simpa [q, hj] using massSlots_mem s hu hf j
      have line := h.slot_affine sq (massSlots_insert s hu hf) ht one
        (fun x => by simp [massSlots, q, p, hi, f]) A
      rw [line, Finset.card_insert_of_notMem hi, pow_succ', mul_assoc]
      exact (mul_le_mul_of_nonneg_left ih pos).trans
        (le_add_of_nonneg_right (mul_nonneg ht measureReal_nonneg))
  have full : massSlots (Finset.univ : Finset (Fin n)) u f = fun _ => f := by
    funext j
    simp [massSlots]
  have bound := keep Finset.univ
  rw [full, ← h.diagonal f hf, Finset.card_univ, Fintype.card_fin] at bound
  exact bound

/-- A mean class supplies convexity. The measured slot identity
and positivity supply the lower bound on every measurable set. -/
theorem mixing (h : HasMixedStokes P m n M)
    {Y I : Type*} [TopologicalSpace Y] [MeasurableSpace Y] [T2Space Y]
    [OpensMeasurableSpace Y] {D : I → LeviMean Y} {ι : X → Y}
    (cls : IsMeanClass D ι P) : HasMixingMass P m n := by
  intro u hu v hv t ht one
  suffices hf : (fun x => (1 - t) * u x + t * v x) ∈ P from
    ⟨hf, fun A _ => h.retain hu hv ht one hf A⟩
  obtain ⟨a, ca, rfl, ha⟩ := (cls u).mp hu
  obtain ⟨b, cb, rfl, hb⟩ := (cls v).mp hv
  refine (cls _).mpr ⟨fun y => (1 - t) * a y + t * b y,
    (continuous_const.mul ca).add (continuous_const.mul cb), rfl, fun i => ?_⟩
  simpa only [mul_zero] using
    (ha i).mix (hb i) ca.continuousOn cb.continuousOn ht one

end MeasureTheory.HasMixedStokes
