/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.ParabolicLimitIdentificationLocal

/-! # The diagonal selection of a limit radius along a subsequence

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Lem_tdrrm`, l.4818–4823
(`Cl_tdrrm_Q`: "by repeating `Cl_rrm_conv_pt` for all `x' ∈ Q` and passing to a diagonal
subsequence"). Two layers.

* **Abstract** (`exists_subseq_forall_of_diagonal`): `Conv κ x v` is any predicate on
  subsequences `κ`, points `x` and values `v` that is invariant under dropping finitely many terms
  (`Conv (κ ∘ (· + m)) x v → Conv κ x v`). If every point has, along a further subsequence of
  every subsequence, a value for the hereditary form `Hered Conv` of `Conv`, and hereditary values
  on a countable set `Q` extend to values everywhere, then one subsequence of any given `κ₀`
  carries a value at every point. Only the diagonal argument is proved here; the pointwise
  selection and the extension are hypotheses.
* **Families of pairs** (`RadiusConvergesAlong`, `exists_subseq_radiusConvergesAlong`): for a pair
  family `P` with a correspondence `C`, a time-wise set `J` and any row radius
  `r n : (P (some n)).flow.SpaceTime → ℝ≥0∞`, `RadiusConvergesAlong C J r κ x v` says that the
  radii converge to `v` along every family converging to `x` within `C.reindex (Option.map κ)`.
  Its tail invariance is proved (`radiusConvergesAlong_of_shift`, from
  `pointConvergesWithin_reindex_comp`), so the abstract selection applies. No `Setting` is
  needed; the setting enters only through the two hypotheses.
-/

set_option autoImplicit false
noncomputable section
open Set Filter
open scoped Topology ENNReal

universe u v w w'

namespace Bamler.MetricFlow.SmoothConvergence

/-! ## The abstract diagonal argument -/

section Abstract

variable {X : Type w} {V : Type w'}

/-- **The hereditary form of a subsequence predicate**: `Conv` holds along every further
subsequence `κ ∘ σ`. -/
def Hered (Conv : (ℕ → ℕ) → X → V → Prop) (κ : ℕ → ℕ) (x : X) (v : V) : Prop :=
  ∀ σ : ℕ → ℕ, StrictMono σ → Conv (κ ∘ σ) x v

/-- `Hered` passes to further subsequences. -/
theorem Hered.comp {Conv : (ℕ → ℕ) → X → V → Prop} {κ ρ : ℕ → ℕ} {x : X} {v : V}
    (h : Hered Conv κ x v) (hρ : StrictMono ρ) : Hered Conv (κ ∘ ρ) x v :=
  fun σ hσ => h (ρ ∘ σ) (hρ.comp hσ)

/-- `Hered` implies `Conv` itself. -/
theorem Hered.self {Conv : (ℕ → ℕ) → X → V → Prop} {κ : ℕ → ℕ} {x : X} {v : V}
    (h : Hered Conv κ x v) : Conv κ x v :=
  h id strictMono_id

/-- **`Hered` is tail invariant** when `Conv` is: if `Hered Conv` holds along `κ (· + N)`, it holds
along `κ`. For `σ` strictly increasing, `σ (k + N) - N` is strictly increasing and
`κ (σ (k + N)) = κ ((σ (k + N) - N) + N)`. -/
theorem Hered.of_shift {Conv : (ℕ → ℕ) → X → V → Prop}
    (hshift : ∀ (κ : ℕ → ℕ) (x : X) (v : V) (m : ℕ), Conv (fun k => κ (k + m)) x v → Conv κ x v)
    {κ : ℕ → ℕ} {x : X} {v : V} (N : ℕ) (h : Hered Conv (fun k => κ (k + N)) x v) :
    Hered Conv κ x v := by
  intro σ hσ
  refine hshift (κ ∘ σ) x v N ?_
  have hge : ∀ k, N ≤ σ (k + N) := fun k => (Nat.le_add_left N k).trans (hσ.id_le _)
  have hs : StrictMono fun k => σ (k + N) - N := by
    intro a b hab
    simp only
    have := hσ (Nat.add_lt_add_right hab N)
    have h1 := hge a
    have h2 := hge b
    omega
  have := h _ hs
  convert this using 2 with k
  simp only [Function.comp_apply, Nat.sub_add_cancel (hge k)]

/-- **The diagonal selection** (`Cl_tdrrm_Q`, l.4818–4823, and the extension claim l.4834).
Given a tail-invariant `Conv`, a pointwise hereditary selection `hsel` (`Cl_rrm_conv_pt`) and an
extension `hext` from a countable set `Q` (the extension claim), every strictly increasing `κ₀`
has a strictly increasing `ρ` and values `rad x` with `Conv (κ₀ ∘ ρ) x (rad x)` for every `x`. -/
theorem exists_subseq_forall_of_diagonal (Conv : (ℕ → ℕ) → X → V → Prop)
    (hshift : ∀ (κ : ℕ → ℕ) (x : X) (v : V) (m : ℕ), Conv (fun k => κ (k + m)) x v → Conv κ x v)
    (hsel : ∀ κ : ℕ → ℕ, StrictMono κ → ∀ x : X,
      ∃ ρ : ℕ → ℕ, StrictMono ρ ∧ ∃ v : V, Hered Conv (κ ∘ ρ) x v)
    (hext : ∃ Q : Set X, Q.Countable ∧ ∀ κ : ℕ → ℕ, StrictMono κ →
      (∀ q ∈ Q, ∃ v : V, Hered Conv κ q v) → ∃ rad : X → V, ∀ x, Conv κ x (rad x))
    {κ₀ : ℕ → ℕ} (hκ₀ : StrictMono κ₀) :
    ∃ ρ : ℕ → ℕ, StrictMono ρ ∧ ∃ rad : X → V, ∀ x, Conv (κ₀ ∘ ρ) x (rad x) := by
  classical
  obtain ⟨Q, hQ, hQext⟩ := hext
  rcases Q.eq_empty_or_nonempty with hQe | hQne
  · obtain ⟨rad, hrad⟩ := hQext κ₀ hκ₀ (by simp [hQe])
    exact ⟨id, strictMono_id, rad, hrad⟩
  obtain ⟨e, rfl⟩ := hQ.exists_eq_range hQne
  choose ρ hρ w hw using hsel
  -- the successive subsequences `τ m`, each a subsequence of the previous one
  let τ : ℕ → {f : ℕ → ℕ // StrictMono f} := fun m =>
    Nat.rec (motive := fun _ => {f : ℕ → ℕ // StrictMono f}) ⟨id, strictMono_id⟩
    (fun j f => ⟨f.1 ∘ ρ (κ₀ ∘ f.1) (hκ₀.comp f.2) (e j),
      f.2.comp (hρ (κ₀ ∘ f.1) (hκ₀.comp f.2) (e j))⟩) m
  have hτs : ∀ j, (τ (j + 1)).1 =
      (τ j).1 ∘ ρ (κ₀ ∘ (τ j).1) (hκ₀.comp (τ j).2) (e j) := fun j => rfl
  have hτq : ∀ j, ∃ v, Hered Conv (κ₀ ∘ (τ (j + 1)).1) (e j) v := fun j =>
    ⟨w (κ₀ ∘ (τ j).1) (hκ₀.comp (τ j).2) (e j), by
      rw [hτs]; exact hw (κ₀ ∘ (τ j).1) (hκ₀.comp (τ j).2) (e j)⟩
  have hτf : ∀ i k, ∃ μ : ℕ → ℕ, StrictMono μ ∧ (τ (k + i)).1 = (τ i).1 ∘ μ := by
    intro i k
    induction k with
    | zero => exact ⟨id, strictMono_id, by simp⟩
    | succ k ih =>
      obtain ⟨μ, hμ, hμe⟩ := ih
      refine ⟨μ ∘ ρ (κ₀ ∘ (τ (k + i)).1) (hκ₀.comp (τ (k + i)).2) (e (k + i)),
        hμ.comp (hρ _ _ _), ?_⟩
      rw [show k + 1 + i = k + i + 1 by omega, hτs]
      funext n
      exact congrFun hμe _
  -- the diagonal
  let d : ℕ → ℕ := fun k => (τ k).1 k
  have hd : StrictMono d := by
    refine strictMono_nat_of_lt_succ fun k => ?_
    change (τ k).1 k < (τ (k + 1)).1 (k + 1)
    rw [hτs]
    exact ((τ k).2 (Nat.lt_succ_self k)).trans_le
      ((τ k).2.monotone ((hρ (κ₀ ∘ (τ k).1) (hκ₀.comp (τ k).2) (e k)).id_le _))
  have hdr : ∀ i k, ∃ m, d (k + i) = (τ i).1 m := fun i k => by
    obtain ⟨μ, -, hμe⟩ := hτf i k
    exact ⟨μ (k + i), by simp only [d, hμe, Function.comp_apply]⟩
  choose η hη using hdr
  have hηs : ∀ i, StrictMono (η i) := fun i a b hab => by
    have h := hd (Nat.add_lt_add_right hab i)
    rw [hη, hη] at h
    exact (τ i).2.lt_iff_lt.mp h
  have hdQ : ∀ q ∈ range e, ∃ v, Hered Conv (κ₀ ∘ d) q v := by
    rintro _ ⟨j, rfl⟩
    obtain ⟨v, hv⟩ := hτq j
    refine ⟨v, Hered.of_shift hshift (j + 1) ?_⟩
    have := hv.comp (hηs (j + 1))
    convert this using 2 with k
    simp only [Function.comp_apply, hη]
  obtain ⟨rad, hrad⟩ := hQext (κ₀ ∘ d) (hκ₀.comp hd) hdQ
  exact ⟨d, hd, rad, hrad⟩

end Abstract

/-! ## Radii on a family of pairs -/

section Pairs

variable {I : Option ℕ → Set ℝ} {P : ∀ o, MetricFlowPair.{u} (I o)} {A : Set ℝ}

/-- **The radii converge to `v` at `x` along `κ`**: for every family `ys` with
`(x, ys)` converging to `x` within `C.reindex (Option.map κ)` (journal Definition 6.10,
time-wise set `J`), `r (κ k) (ys k) → v`. -/
def RadiusConvergesAlong (C : MetricFlow.Correspondence.{u, v} (fun o => (P o).flow) A)
    (J : Set ℝ) (r : ∀ n : ℕ, (P (some n)).flow.SpaceTime → ℝ≥0∞) (κ : ℕ → ℕ)
    (x : (P none).flow.SpaceTime) (val : ℝ≥0∞) : Prop :=
  ∀ ys : ∀ k, (P (some (κ k))).flow.SpaceTime,
    (C.reindex (Option.map κ)).PointConvergesWithin
      (fun o => (extend (P := fun o => P (o.map κ)) x ys o).time)
      (fun o => (extend (P := fun o => P (o.map κ)) x ys o).point) J →
    Tendsto (fun k => r (κ k) (ys k)) atTop (𝓝 val)

variable {C : MetricFlow.Correspondence.{u, v} (fun o => (P o).flow) A} {J : Set ℝ}
  {r : ∀ n : ℕ, (P (some n)).flow.SpaceTime → ℝ≥0∞}

/-- **Tail invariance of `RadiusConvergesAlong`**: a family converging along `κ` converges along
`κ (· + m)` after dropping its first `m` terms (`pointConvergesWithin_reindex_comp`), and the
radii converge along the tail exactly when they converge (`tendsto_add_atTop_iff_nat`). -/
theorem radiusConvergesAlong_of_shift (κ : ℕ → ℕ) (x : (P none).flow.SpaceTime) (val : ℝ≥0∞)
    (m : ℕ) (h : RadiusConvergesAlong C J r (fun k => κ (k + m)) x val) :
    RadiusConvergesAlong C J r κ x val := by
  intro ys hys
  have hm : StrictMono fun k : ℕ => k + m := fun a b hab => Nat.add_lt_add_right hab m
  have h' := h (fun k => ys (k + m)) (pointConvergesWithin_reindex_comp (σ := κ) hm hys)
  exact (tendsto_add_atTop_iff_nat (f := fun k => r (κ k) (ys k)) m).mp h'

/-- **The diagonal selection for row radii** (`Cl_tdrrm_Q` and the extension claim of
`Lem_tdrrm`, l.4818–4834), for any pair family, correspondence, time-wise set and row radius:
the abstract selection `exists_subseq_forall_of_diagonal` with `RadiusConvergesAlong`. -/
theorem exists_subseq_radiusConvergesAlong
    (hsel : ∀ κ : ℕ → ℕ, StrictMono κ → ∀ x : (P none).flow.SpaceTime,
      ∃ ρ : ℕ → ℕ, StrictMono ρ ∧ ∃ val : ℝ≥0∞,
        Hered (RadiusConvergesAlong C J r) (κ ∘ ρ) x val)
    (hext : ∃ Q : Set (P none).flow.SpaceTime, Q.Countable ∧ ∀ κ : ℕ → ℕ, StrictMono κ →
      (∀ q ∈ Q, ∃ val : ℝ≥0∞, Hered (RadiusConvergesAlong C J r) κ q val) →
      ∃ rad : (P none).flow.SpaceTime → ℝ≥0∞, ∀ x, RadiusConvergesAlong C J r κ x (rad x))
    {κ₀ : ℕ → ℕ} (hκ₀ : StrictMono κ₀) :
    ∃ ρ : ℕ → ℕ, StrictMono ρ ∧ ∃ rad : (P none).flow.SpaceTime → ℝ≥0∞,
      ∀ x, RadiusConvergesAlong C J r (κ₀ ∘ ρ) x (rad x) :=
  exists_subseq_forall_of_diagonal (RadiusConvergesAlong C J r)
    (fun κ x val m h => radiusConvergesAlong_of_shift κ x val m h) hsel hext hκ₀

end Pairs

end Bamler.MetricFlow.SmoothConvergence
