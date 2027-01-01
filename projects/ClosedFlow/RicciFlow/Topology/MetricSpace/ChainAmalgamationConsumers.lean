/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Topology.MetricSpace.ChainAmalgamationCountable
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Real.Cardinality
import Mathlib.InformationTheory.Hamming

/-!
# Consumers of the chain amalgamation lemma

Journal Lemma 2.12 of Bamler, *Compactness theory of the space of Super Ricci
flows*, is used (Proposition 2.11 and the completeness of `d_GW_p`) to realize a
chain of pairwise common embeddings `Y k, Y (k + 1) → Z k` in one space with all
adjacent cross distances preserved. The first two theorems prove this for finite
and countable chains of arbitrary metric spaces.

The remaining, private, results test the finite and countable producers on one concrete
chain with distinct ambients `ℝ`, `ℝ × ℝ`, `ℂ` and the nonseparable space
`DiscreteLine × ℝ`, nonidentity embeddings, the empty overlap at position `1`,
and further overlaps that are empty exactly at the even positions `k + 3`. The
common target is forced to be nonseparable, so the separable amalgamation API
does not apply to this input.
-/

open Set Function TopologicalSpace

universe u v

namespace Metric

/-- **Finite chain realization.** Arbitrary metric spaces `Y 0, …, Y (n + 1)`,
each consecutive pair embedded isometrically by `left k`, `right k` into an
arbitrary metric space `Z k`, embed into ONE complete metric space so that every
adjacent cross distance is preserved exactly. -/
theorem exists_complete_chain_realization (n : ℕ)
    (Y : Fin (n + 2) → Type v) (Z : Fin (n + 1) → Type u)
    [∀ k, MetricSpace (Y k)] [∀ k, MetricSpace (Z k)]
    (left : ∀ k, Y k.castSucc → Z k) (right : ∀ k, Y k.succ → Z k)
    (hleft : ∀ k, Isometry (left k)) (hright : ∀ k, Isometry (right k)) :
    ∃ (W : Type u) (_ : MetricSpace W) (_ : CompleteSpace W) (ι : ∀ k, Y k → W),
      (∀ k, Isometry (ι k)) ∧
        ∀ k a b, dist (ι k.castSucc a) (ι k.succ b) = dist (left k a) (right k b) := by
  obtain ⟨W, _, _, ψ, φ, hψ, -, hp, hm⟩ := exists_complete_chain_amalgam n Z
    (fun k => Y k.castSucc.succ) (fun k => right k.castSucc) (fun k => left k.succ)
    (fun k => hright k.castSucc) (fun k => hleft k.succ)
  let ι : ∀ k, Y k → W :=
    Fin.cases (motive := fun k => Y k → W) (ψ 0 ∘ left 0) (fun k => ψ k ∘ right k)
  have hι0 : ι 0 = ψ 0 ∘ left 0 := Fin.cases_zero
  have hιs (k : Fin (n + 1)) : ι k.succ = ψ k ∘ right k := Fin.cases_succ k
  refine ⟨W, inferInstance, inferInstance, ι, fun k => ?_, fun k a b => ?_⟩
  · induction k using Fin.cases with
    | zero => exact hι0.symm ▸ (hψ 0).comp (hleft 0)
    | succ k => exact (hιs k).symm ▸ (hψ k).comp (hright k)
  · induction k using Fin.cases with
    | zero =>
      have h₀ : ι (Fin.castSucc 0) = ψ 0 ∘ left 0 := hι0
      rw [h₀, hιs 0]
      exact (hψ 0).dist_eq _ _
    | succ k =>
      have hk : ι k.succ.castSucc = ψ k.succ ∘ left k.succ :=
        (hιs k.castSucc).trans ((hp k).symm.trans (hm k))
      rw [hk, hιs k.succ]
      exact (hψ _).dist_eq _ _

/-- **Countable chain realization.** Arbitrary metric spaces `Y k`, each
consecutive pair embedded isometrically by `left k`, `right k` into an arbitrary
metric space `Z k`, embed into ONE complete metric space so that every adjacent
cross distance is preserved exactly. No separability is assumed. -/
theorem exists_complete_sequential_realization
    (Y : ℕ → Type v) (Z : ℕ → Type u) [∀ k, MetricSpace (Y k)] [∀ k, MetricSpace (Z k)]
    (left : ∀ k, Y k → Z k) (right : ∀ k, Y (k + 1) → Z k)
    (hleft : ∀ k, Isometry (left k)) (hright : ∀ k, Isometry (right k)) :
    ∃ (W : Type u) (_ : MetricSpace W) (_ : CompleteSpace W) (ι : ∀ k, Y k → W),
      (∀ k, Isometry (ι k)) ∧
        ∀ k a b, dist (ι k a) (ι (k + 1) b) = dist (left k a) (right k b) := by
  obtain ⟨W, _, _, ψ, φ, hψ, -, hp, hm⟩ := exists_complete_countable_chain_amalgam Z
    (fun k => Y (k + 1)) right (fun k => left (k + 1)) hright (fun k => hleft (k + 1))
  let ι : ∀ k, Y k → W := fun k =>
    Nat.casesOn (motive := fun k => Y k → W) k (ψ 0 ∘ left 0) (fun k => ψ k ∘ right k)
  refine ⟨W, inferInstance, inferInstance, ι, fun k => ?_, fun k a b => ?_⟩
  · cases k with
    | zero => exact (hψ 0).comp (hleft 0)
    | succ k => exact (hψ k).comp (hright k)
  · cases k with
    | zero => exact (hψ 0).dist_eq (left 0 a) (right 0 b)
    | succ k =>
      have hk : ι (k + 1) = ψ (k + 1) ∘ left (k + 1) := (hp k).symm.trans (hm k)
      rw [hk]
      exact (hψ (k + 1)).dist_eq (left (k + 1) a) (right (k + 1) b)

/-- A metric space receiving an isometric copy of a nonseparable metric space is
itself nonseparable. -/
theorem not_separableSpace_of_isometry {α β : Type*} [MetricSpace α] [MetricSpace β]
    {f : α → β} (hf : Isometry f) (hα : ¬ SeparableSpace α) : ¬ SeparableSpace β :=
  fun _ => hα hf.isEmbedding.separableSpace

namespace ChainAmalgamationTest

/-- An uncountable discrete metric space: the Hamming metric on one real
coordinate, in which distinct points are at distance one. -/
private abbrev DiscreteLine : Type := Hamming fun _ : Fin 1 => ℝ

/-- The discrete line is not separable. -/
private theorem not_separableSpace_discreteLine : ¬ SeparableSpace DiscreteLine := by
  rw [separableSpace_iff_countable]
  intro _
  let e : DiscreteLine ≃ ℝ := Hamming.toHamming.symm.trans (Equiv.funUnique (Fin 1) ℝ)
  exact not_countable e.symm.injective.countable

/-- A map into a product with a fixed first coordinate is an isometry if its
second coordinate is. -/
private theorem isometry_mk_left {α β γ : Type*} [PseudoMetricSpace α] [PseudoMetricSpace β]
    [PseudoMetricSpace γ] (a : α) {f : β → γ} (hf : Isometry f) :
    Isometry fun x => (a, f x) :=
  Isometry.of_dist_eq fun x y => by
    rw [Prod.dist_eq, dist_self, hf.dist_eq]
    exact max_eq_right dist_nonneg

/-- A map into a product with a fixed second coordinate is an isometry if its
first coordinate is. -/
private theorem isometry_mk_right {α β γ : Type*} [PseudoMetricSpace α] [PseudoMetricSpace β]
    [PseudoMetricSpace γ] (c : γ) {f : α → β} (hf : Isometry f) :
    Isometry fun x => (f x, c) :=
  Isometry.of_dist_eq fun x y => by
    rw [Prod.dist_eq, dist_self, hf.dist_eq]
    exact max_eq_left dist_nonneg

/-- The ambients of the test chain: `ℝ`, `ℝ × ℝ`, `ℂ`, then the nonseparable
space `DiscreteLine × ℝ`. -/
private def ambient : ℕ → Type
  | 0 => ℝ
  | 1 => ℝ × ℝ
  | 2 => ℂ
  | _ + 3 => DiscreteLine × ℝ

/-- The metrics of the test ambients. -/
private noncomputable instance instMetricSpaceAmbient : ∀ k, MetricSpace (ambient k)
  | 0 => inferInstanceAs (MetricSpace ℝ)
  | 1 => inferInstanceAs (MetricSpace (ℝ × ℝ))
  | 2 => inferInstanceAs (MetricSpace ℂ)
  | _ + 3 => inferInstanceAs (MetricSpace (DiscreteLine × ℝ))

/-- The overlaps of the test chain: `ℝ`, the empty space, then copies of `ℝ`
at positions `k + 2` that are empty exactly when `k` is odd. -/
private def overlap : ℕ → Type
  | 0 => ℝ
  | 1 => Empty
  | k + 2 => {_x : ℝ // Even k}

/-- The metrics of the test overlaps. -/
private noncomputable instance instMetricSpaceOverlap : ∀ k, MetricSpace (overlap k)
  | 0 => inferInstanceAs (MetricSpace ℝ)
  | 1 => inferInstanceAs (MetricSpace Empty)
  | k + 2 => inferInstanceAs (MetricSpace {_x : ℝ // Even k})

/-- The overlap at position `1` is empty. -/
private theorem isEmpty_overlap_one : IsEmpty (overlap 1) :=
  inferInstanceAs (IsEmpty Empty)

/-- The overlap at position `k + 3` is empty when `k` is even. -/
private theorem isEmpty_overlap_add_three {k : ℕ} (hk : Even k) : IsEmpty (overlap (k + 3)) :=
  ⟨fun x => Nat.not_even_iff_odd.2 hk.add_one x.2⟩

/-- The overlap at position `k + 3` is nonempty when `k` is odd. -/
private theorem nonempty_overlap_add_three {k : ℕ} (hk : Odd k) : Nonempty (overlap (k + 3)) :=
  ⟨(⟨0, hk.add_one⟩ : {_x : ℝ // Even (k + 1)})⟩

/-- The embeddings of the overlaps into the earlier ambients: a translation, the
empty map, a rotation `x ↦ x * I` and a slice inclusion. -/
private noncomputable def plus : ∀ k, overlap k → ambient k
  | 0 => fun x : ℝ => (x + 1 : ℝ)
  | 1 => fun x : Empty => x.elim
  | 2 => fun x : {_x : ℝ // Even 0} => ((x.1 : ℂ) * Complex.I : ℂ)
  | k + 3 => fun x : {_x : ℝ // Even (k + 1)} => (((0 : DiscreteLine), x.1) : DiscreteLine × ℝ)

/-- The embeddings of the overlaps into the later ambients: an axis inclusion,
the empty map, a reflected slice inclusion and a translated slice inclusion. -/
private noncomputable def minus : ∀ k, overlap k → ambient (k + 1)
  | 0 => fun x : ℝ => ((x, 0) : ℝ × ℝ)
  | 1 => fun x : Empty => x.elim
  | 2 => fun x : {_x : ℝ // Even 0} => (((0 : DiscreteLine), -x.1) : DiscreteLine × ℝ)
  | k + 3 => fun x : {_x : ℝ // Even (k + 1)} =>
      (((0 : DiscreteLine), x.1 + 1) : DiscreteLine × ℝ)

/-- The embeddings `plus k` are isometries. -/
private theorem isometry_plus : ∀ k, Isometry (plus k)
  | 0 => isometry_add_right (1 : ℝ)
  | 1 => fun x => x.elim
  | 2 => by
    have h : Isometry fun r : ℝ => (r : ℂ) * Complex.I := Isometry.of_dist_eq fun a b => by
      rw [Complex.dist_eq, ← sub_mul, norm_mul, Complex.norm_I, mul_one, ← Complex.ofReal_sub,
        Complex.norm_real, Real.dist_eq, Real.norm_eq_abs]
    exact h.comp isometry_subtype_coe
  | k + 3 => (isometry_mk_left (0 : DiscreteLine) isometry_id).comp
      (isometry_subtype_coe (s := {_x : ℝ | Even (k + 1)}))

/-- The embeddings `minus k` are isometries. -/
private theorem isometry_minus : ∀ k, Isometry (minus k)
  | 0 => isometry_mk_right (0 : ℝ) isometry_id
  | 1 => fun x => x.elim
  | 2 => (isometry_mk_left (0 : DiscreteLine) isometry_neg).comp
      (isometry_subtype_coe (s := {_x : ℝ | Even 0}))
  | k + 3 => (isometry_mk_left (0 : DiscreteLine) (isometry_add_right (1 : ℝ))).comp
      (isometry_subtype_coe (s := {_x : ℝ | Even (k + 1)}))

/-- The discrete line embeds isometrically into the ambient at position `3`. -/
private theorem isometry_discreteLine :
    Isometry fun d : DiscreteLine => ((d, (0 : ℝ)) : DiscreteLine × ℝ) :=
  isometry_mk_right (0 : ℝ) isometry_id

/-- **Finite multi-overlap consumer.** The four distinct ambients `ℝ`, `ℝ × ℝ`,
`ℂ` and `DiscreteLine × ℝ`, with overlaps `ℝ`, `∅` and `ℝ`, embed into one
complete metric space. The nonempty overlaps are identified through the actual
nonidentity embeddings, the cross distances from `3 ∈ ℝ` to `(0, 4) ∈ ℝ × ℝ`
and from `5i ∈ ℂ` to `(0, 2) ∈ DiscreteLine × ℝ` are exactly `4` and `7`, and the
common space is necessarily nonseparable. -/
private theorem finite_chain_consumer :
    ∃ (W : Type) (_ : MetricSpace W) (_ : CompleteSpace W)
      (ψ : ∀ k : Fin 4, ambient k → W),
      (∀ k, Isometry (ψ k)) ∧
      (∀ x : ℝ, ψ 0 (x + 1 : ℝ) = ψ 1 ((x, 0) : ℝ × ℝ)) ∧
      (∀ x : ℝ, ψ 2 ((x : ℂ) * Complex.I : ℂ) =
        ψ 3 (((0 : DiscreteLine), -x) : DiscreteLine × ℝ)) ∧
      dist (ψ 0 (3 : ℝ)) (ψ 1 (((0 : ℝ), (4 : ℝ)) : ℝ × ℝ)) = 4 ∧
      dist (ψ 2 (((5 : ℝ) : ℂ) * Complex.I : ℂ))
        (ψ 3 (((0 : DiscreteLine), (2 : ℝ)) : DiscreteLine × ℝ)) = 7 ∧
      ¬ SeparableSpace W := by
  obtain ⟨W, _, _, ψ, φ, hψ, -, hp, hm⟩ := exists_complete_chain_amalgam 3
    (fun k : Fin 4 => ambient k) (fun k : Fin 3 => overlap k)
    (fun k => plus k) (fun k => minus k) (fun k => isometry_plus k) (fun k => isometry_minus k)
  have glue (k : Fin 3) (x : overlap k) : ψ k.castSucc (plus k x) = ψ k.succ (minus k x) :=
    congrFun ((hp k).symm.trans (hm k)) x
  have glue₀ (x : ℝ) : ψ 0 (x + 1 : ℝ) = ψ 1 ((x, 0) : ℝ × ℝ) := glue 0 x
  have glue₂ (x : ℝ) : ψ 2 ((x : ℂ) * Complex.I : ℂ) =
      ψ 3 (((0 : DiscreteLine), -x) : DiscreteLine × ℝ) :=
    glue 2 (⟨x, ⟨0, rfl⟩⟩ : {_x : ℝ // Even 0})
  refine ⟨W, inferInstance, inferInstance, ψ, hψ, glue₀, glue₂, ?_, ?_, ?_⟩
  · have h₃ : (3 : ℝ) = 2 + 1 := by norm_num
    rw [h₃, glue₀ 2]
    refine ((hψ 1).dist_eq _ _).trans ?_
    change dist (((2 : ℝ), (0 : ℝ)) : ℝ × ℝ) ((0 : ℝ), (4 : ℝ)) = 4
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
    norm_num
  · rw [glue₂ 5]
    refine ((hψ 3).dist_eq _ _).trans ?_
    change dist (((0 : DiscreteLine), (-5 : ℝ)) : DiscreteLine × ℝ)
      ((0 : DiscreteLine), (2 : ℝ)) = 7
    rw [Prod.dist_eq, dist_self, Real.dist_eq]
    norm_num
  · exact not_separableSpace_of_isometry ((hψ 3).comp isometry_discreteLine)
      not_separableSpace_discreteLine

/-- **Countable consumer with a nonseparable input.** The whole test chain, with
infinitely many empty and infinitely many nonempty overlaps, embeds into one
complete metric space. Every nonempty overlap is identified through the actual
translated slice inclusions, which fixes the cross distances between consecutive
nonseparable ambients, and the common space is necessarily nonseparable. -/
private theorem countable_chain_consumer :
    ∃ (W : Type) (_ : MetricSpace W) (_ : CompleteSpace W) (ψ : ∀ k, ambient k → W),
      (∀ k, Isometry (ψ k)) ∧
      (∀ x : ℝ, ψ 0 (x + 1 : ℝ) = ψ 1 ((x, 0) : ℝ × ℝ)) ∧
      (∀ k, Odd k → ∀ x y : ℝ,
        dist (ψ (k + 3) (((0 : DiscreteLine), x) : DiscreteLine × ℝ))
          (ψ (k + 4) (((0 : DiscreteLine), y) : DiscreteLine × ℝ)) = |x + 1 - y|) ∧
      ¬ SeparableSpace W := by
  obtain ⟨W, _, _, ψ, φ, hψ, -, hp, hm⟩ :=
    exists_complete_countable_chain_amalgam ambient overlap plus minus isometry_plus
      isometry_minus
  have glue (k : ℕ) (x : overlap k) : ψ k (plus k x) = ψ (k + 1) (minus k x) :=
    congrFun ((hp k).symm.trans (hm k)) x
  refine ⟨W, inferInstance, inferInstance, ψ, hψ, fun x => glue 0 x, ?_, ?_⟩
  · intro k hk x y
    have h : ψ (k + 3) (((0 : DiscreteLine), x) : DiscreteLine × ℝ) =
        ψ (k + 4) (((0 : DiscreteLine), x + 1) : DiscreteLine × ℝ) :=
      glue (k + 3) (⟨x, hk.add_one⟩ : {_x : ℝ // Even (k + 1)})
    rw [h]
    refine ((hψ (k + 4)).dist_eq _ _).trans ?_
    change dist (((0 : DiscreteLine), x + 1) : DiscreteLine × ℝ) ((0 : DiscreteLine), y) = _
    rw [Prod.dist_eq, dist_self, Real.dist_eq]
    exact max_eq_right (abs_nonneg _)
  · exact not_separableSpace_of_isometry ((hψ 3).comp isometry_discreteLine)
      not_separableSpace_discreteLine

end ChainAmalgamationTest

end Metric
