/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.StabilizedEmbeddingFamily
public import Mathlib.Topology.UnitInterval
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum

/-! # Extension of stabilized original embedding families to time one

Clamp the original time to each cutoff strictly below one. Each stage is
therefore defined and continuous on the entire original closed time interval.
Stabilization gives adjacent agreement on D_n, so the existing sequence
producer supplies the actual compact-open extension and its open embeddings.
Cofinality recovers every original time below one, and the endpoint retains
the exact original D_n equation. There is no limit-continuity or final
embedding hypothesis, and no invariance-of-domain argument.

Reference: J. M. Kister, *Microbundles are Fibre Bundles*, Annals of
Mathematics (2) 80 (1964), Proposition 5, p.194. Primary scan:
work/ks-references/Kister1964Microbundles.pdf,
https://www.maths.gla.ac.uk/~mpowell/Kister%201964.pdf.
The construction uses open-embedding inputs and an arbitrary parameter space.
-/

public section
noncomputable section

open Set Topology Metric Filter
open scoped unitInterval

namespace Smoothability.StabilizedEmbeddingTime

/-- The original half-open time interval, with its actual subspace topology. -/
abbrev BeforeOne := {t : ℝ // 0 ≤ t ∧ t < 1}

/-- The original inclusion of the half-open time interval into the closed interval. -/
@[expose] def toUnit : C(BeforeOne, I) :=
  ⟨fun t => ⟨t.val, t.property.1, t.property.2.le⟩,
    continuous_subtype_val.subtype_mk _⟩

/-- Clamp an original closed-interval time to an actual cutoff below one. -/
@[expose] def clamp (s : BeforeOne) : C(I, BeforeOne) :=
  ⟨fun t => ⟨min (t : ℝ) s.val,
      le_min t.property.1 s.property.1, (min_le_right _ _).trans_lt s.property.2⟩,
    (continuous_subtype_val.min continuous_const).subtype_mk _⟩

theorem clamp_of_ge (s : BeforeOne) (t : I) (h : s.val ≤ (t : ℝ)) :
    clamp s t = s := Subtype.ext (min_eq_right h)

theorem clamp_toUnit_of_le (s t : BeforeOne) (h : t ≤ s) :
    clamp s (toUnit t) = t := Subtype.ext (min_eq_left h)

theorem clamp_one (s : BeforeOne) : clamp s 1 = s :=
  clamp_of_ge s 1 s.property.2.le

variable {P E : Type*} [TopologicalSpace P] [NormedAddCommGroup E]

/-- Every finite stage is globally defined on the original closed time interval. -/
@[expose] def stage (A : C(P × BeforeOne, C(E, E))) (τ : ℕ → BeforeOne)
    (n : ℕ) : C(P × I, C(E, E)) :=
  A.comp ⟨fun q => (q.1, clamp (τ n) q.2),
    continuous_fst.prodMk ((clamp (τ n)).continuous.comp continuous_snd)⟩

/-- Monotone cutoffs and original tail stabilization give the exact adjacent
closed-disk equation. Both clamped times either equal t or lie above τ_n. -/
theorem stage_step (A : C(P × BeforeOne, C(E, E))) (τ : ℕ → BeforeOne)
    (hτ : Monotone τ)
    (hstable : ∀ n p t, τ n ≤ t → Set.EqOn (A (p, t)) (A (p, τ n))
      (closedBall (0 : E) (n : ℝ))) (n : ℕ) (q : P × I) :
    Set.EqOn (stage A τ (n + 1) q) (stage A τ n q)
      (closedBall (0 : E) (n : ℝ)) := by
  intro x hx
  have hcut : (τ n).val ≤ (τ (n + 1)).val := hτ (Nat.le_succ n)
  rcases le_total (q.2 : ℝ) (τ n).val with ht | ht
  · have heq : clamp (τ (n + 1)) q.2 = clamp (τ n) q.2 := by
      apply Subtype.ext
      change min (q.2 : ℝ) (τ (n + 1)).val = min (q.2 : ℝ) (τ n).val
      rw [min_eq_left (ht.trans hcut), min_eq_left ht]
    change A (q.1, clamp (τ (n + 1)) q.2) x = A (q.1, clamp (τ n) q.2) x
    rw [heq]
  · change A (q.1, clamp (τ (n + 1)) q.2) x = A (q.1, clamp (τ n) q.2) x
    rw [clamp_of_ge (τ n) q.2 ht]
    exact hstable n q.1 (clamp (τ (n + 1)) q.2) (le_min ht hcut) hx

variable [LocallyCompactSpace E]

/-- The actual original compact-open extension, constructed by stabilized
clamped stages. Cofinality is needed for recovery, not for this construction. -/
@[expose] def extension (A : C(P × BeforeOne, C(E, E))) (τ : ℕ → BeforeOne)
    (hτ : Monotone τ)
    (hstable : ∀ n p t, τ n ≤ t → Set.EqOn (A (p, t)) (A (p, τ n))
      (closedBall (0 : E) (n : ℝ))) : C(P × I, C(E, E)) :=
  StabilizedEmbeddingFamily.family (stage A τ) (stage_step A τ hτ hstable)

/-- Joint continuity is in the original parameter, time, and model coordinates. -/
theorem continuous_extension_evaluation (A : C(P × BeforeOne, C(E, E)))
    (τ : ℕ → BeforeOne) (hτ : Monotone τ)
    (hstable : ∀ n p t, τ n ≤ t → Set.EqOn (A (p, t)) (A (p, τ n))
      (closedBall (0 : E) (n : ℝ))) :
    Continuous fun z : (P × I) × E => extension A τ hτ hstable z.1 z.2 :=
  ContinuousMap.continuous_uncurry_of_continuous (extension A τ hτ hstable)

/-- The extension remains an open embedding on every original time fibre,
including time one, by the finite-stage open-embedding theorem. -/
theorem isOpenEmbedding_extension (A : C(P × BeforeOne, C(E, E)))
    (τ : ℕ → BeforeOne) (hτ : Monotone τ)
    (hstable : ∀ n p t, τ n ≤ t → Set.EqOn (A (p, t)) (A (p, τ n))
      (closedBall (0 : E) (n : ℝ)))
    (hA : ∀ p t, IsOpenEmbedding (A (p, t))) (q : P × I) :
    IsOpenEmbedding (extension A τ hτ hstable q) :=
  StabilizedEmbeddingFamily.isOpenEmbedding_family (stage A τ)
    (stage_step A τ hτ hstable) (fun n q => hA q.1 (clamp (τ n) q.2)) q

/-- The constructed map agrees with the original family at every actual time
below one. A maximum index simultaneously contains x and exceeds its time. -/
theorem extension_beforeOne_eq (A : C(P × BeforeOne, C(E, E)))
    (τ : ℕ → BeforeOne) (hτ : Monotone τ)
    (hcofinal : ∀ t : BeforeOne, ∃ n, t ≤ τ n)
    (hstable : ∀ n p t, τ n ≤ t → Set.EqOn (A (p, t)) (A (p, τ n))
      (closedBall (0 : E) (n : ℝ))) (p : P) (t : BeforeOne) :
    extension A τ hτ hstable (p, toUnit t) = A (p, t) := by
  apply ContinuousMap.ext
  intro x
  obtain ⟨k, hk⟩ := hcofinal t
  obtain ⟨m, hm⟩ := Set.iUnion_eq_univ_iff.mp (iUnion_closedBall_nat (0 : E)) x
  let n := max k m
  have ht : t ≤ τ n := hk.trans (hτ (le_max_left k m))
  have hx : x ∈ closedBall (0 : E) (n : ℝ) :=
    closedBall_subset_closedBall (Nat.cast_le.mpr (le_max_right k m)) hm
  calc
    extension A τ hτ hstable (p, toUnit t) x = stage A τ n (p, toUnit t) x :=
      StabilizedEmbeddingFamily.family_eqOn_closedBall (stage A τ)
        (stage_step A τ hτ hstable) n (p, toUnit t) hx
    _ = A (p, t) x := by
      change A (p, clamp (τ n) (toUnit t)) x = A (p, t) x
      rw [clamp_toUnit_of_le (τ n) t ht]

/-- The time-one endpoint retains the exact original closed-disk equation,
including every boundary point and the degenerate disk D_0. -/
theorem extension_endpoint_eqOn (A : C(P × BeforeOne, C(E, E)))
    (τ : ℕ → BeforeOne) (hτ : Monotone τ)
    (hstable : ∀ n p t, τ n ≤ t → Set.EqOn (A (p, t)) (A (p, τ n))
      (closedBall (0 : E) (n : ℝ))) (n : ℕ) (p : P) :
    Set.EqOn (extension A τ hτ hstable (p, 1)) (A (p, τ n))
      (closedBall (0 : E) (n : ℝ)) := by
  intro x hx
  calc
    extension A τ hτ hstable (p, 1) x = stage A τ n (p, 1) x :=
      StabilizedEmbeddingFamily.family_eqOn_closedBall (stage A τ)
        (stage_step A τ hτ hstable) n (p, 1) hx
    _ = A (p, τ n) x := by
      change A (p, clamp (τ n) 1) x = A (p, τ n) x
      rw [clamp_one]

/-- The original origin is fixed throughout the extension whenever it was
fixed throughout the actual original half-open-time family. -/
theorem extension_zero (A : C(P × BeforeOne, C(E, E)))
    (τ : ℕ → BeforeOne) (hτ : Monotone τ)
    (hstable : ∀ n p t, τ n ≤ t → Set.EqOn (A (p, t)) (A (p, τ n))
      (closedBall (0 : E) (n : ℝ)))
    (hzero : ∀ p t, A (p, t) 0 = 0) (q : P × I) :
    extension A τ hτ hstable q 0 = 0 :=
  StabilizedEmbeddingFamily.family_zero (stage A τ) (stage_step A τ hτ hstable)
    (fun q => hzero q.1 (clamp (τ 0) q.2)) q

/-- Kister's actual dyadic cutoffs, all strictly below one. -/
@[expose] def dyadicTime (n : ℕ) : BeforeOne :=
  ⟨1 - (1 / 2 : ℝ) ^ n,
    sub_nonneg.mpr (pow_le_one₀ (by norm_num) (by norm_num)),
    sub_lt_self 1 (pow_pos (by norm_num) n)⟩

theorem dyadicTime_monotone : Monotone dyadicTime := by
  intro n m hnm
  change 1 - (1 / 2 : ℝ) ^ n ≤ 1 - (1 / 2 : ℝ) ^ m
  exact sub_le_sub_left (pow_le_pow_of_le_one (by norm_num) (by norm_num) hnm) 1

/-- Cofinality is derived from the actual dyadic powers tending to zero. -/
theorem dyadicTime_cofinal (t : BeforeOne) : ∃ n, t ≤ dyadicTime n := by
  have hp : Tendsto (fun n : ℕ => (1 / 2 : ℝ) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hsmall : ∀ᶠ n : ℕ in atTop, (1 / 2 : ℝ) ^ n < 1 - t.val :=
    hp.eventually (isOpen_Iio.mem_nhds (sub_pos.mpr t.property.2))
  obtain ⟨n, hn⟩ := hsmall.exists
  refine ⟨n, ?_⟩
  change t.val ≤ 1 - (1 / 2 : ℝ) ^ n
  linarith

/-- The original dyadic instance of the full compact-open time extension. -/
@[expose] def dyadicExtension (A : C(P × BeforeOne, C(E, E)))
    (hstable : ∀ n p t, dyadicTime n ≤ t →
      Set.EqOn (A (p, t)) (A (p, dyadicTime n))
        (closedBall (0 : E) (n : ℝ))) : C(P × I, C(E, E)) :=
  extension A dyadicTime dyadicTime_monotone hstable

/-- The dyadic extension recovers the entire original half-open-time family. -/
theorem dyadicExtension_beforeOne_eq (A : C(P × BeforeOne, C(E, E)))
    (hstable : ∀ n p t, dyadicTime n ≤ t →
      Set.EqOn (A (p, t)) (A (p, dyadicTime n))
        (closedBall (0 : E) (n : ℝ))) (p : P) (t : BeforeOne) :
    dyadicExtension A hstable (p, toUnit t) = A (p, t) :=
  extension_beforeOne_eq A dyadicTime dyadicTime_monotone dyadicTime_cofinal hstable p t

end Smoothability.StabilizedEmbeddingTime
