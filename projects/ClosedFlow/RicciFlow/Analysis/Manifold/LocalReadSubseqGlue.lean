/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Analysis.Manifold.LocalReadConvergence
import Mathlib.Topology.Compactness.Lindelof

/-! # Gluing local subsequential limits by a diagonal argument

Generic pieces of the preimage-limit step of Bamler III, arXiv:2009.03243v2,
`RF-30-arxiv-2.tex`, lines 5800–5838 (the Arzelà–Ascoli and diagonal argument behind the
points `(x'_i, t'_i) → x'_∞` within `𝒞`, l.5815).

* `LocalReadConvergenceAt`: the pointwise body of `LocalReadConvergence`
  (`localReadConvergence_iff`), with its locality in the limit (`LocalReadConvergenceAt.congr`)
  and its stability under reindexing (`LocalReadConvergenceAt.reindex`).
* `exists_subseq_of_local_subseq` (the diagonal argument): on a Lindelöf space `N`, if every
  point has an open neighbourhood on which every subsequence has a further subsequence
  converging pointwise to a limit with a local property `P` (stable under reindexing, local in
  the limit), and limits in a set `S ⊇ {ι x}` are unique, then one subsequence converges on all
  of `N` to one limit with `P` everywhere.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Manifold DifferentialGeometry.CheegerGromovCompactness
open scoped Manifold ContDiff Topology

namespace RicciFlow.Analysis.Manifold

/-! ## Reindexing and restricting `C^∞` convergence -/

/-- `C^∞` convergence on compacta survives a reindexing `σ → ∞`. -/
theorem mapCInfConvergenceOnCompacts_comp_tendsto {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {U : Set E}
    {Φ : ℕ → E → F} {Φinf : E → F} (h : MapCInfConvergenceOnCompacts U Φ Φinf)
    {σ : ℕ → ℕ} (hσ : Tendsto σ atTop atTop) :
    MapCInfConvergenceOnCompacts U (fun j => Φ (σ j)) Φinf := by
  intro K hK hKU p ε hε
  obtain ⟨k0, hk0⟩ := h K hK hKU p ε hε
  obtain ⟨j0, hj0⟩ := eventually_atTop.1 (hσ.eventually (eventually_ge_atTop k0))
  exact ⟨j0, fun j hj r hr x hx => hk0 (σ j) (hj0 j hj) r hr x hx⟩

/-- `C^∞` convergence on compacta of a set gives it on compacta of a subset. -/
theorem mapCInfConvergenceOnCompacts_mono {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {U V : Set E}
    {Φ : ℕ → E → F} {Φinf : E → F} (hUV : U ⊆ V) (h : MapCInfConvergenceOnCompacts V Φ Φinf) :
    MapCInfConvergenceOnCompacts U Φ Φinf :=
  fun K hK hKU p => h K hK (hKU.trans hUV) p

/-! ## Local reads at one point -/

variable {n : ℕ} {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]

variable (n) in
/-- **`Θ_j → ι` through local reads at `x`**: the body of `LocalReadConvergence` at one point. -/
def LocalReadConvergenceAt {Y : Type*} (Θ : ℕ → N → Y) (ι : N → Y) (x : N) : Prop :=
  ∃ (e : EuclideanSpace ℝ (Fin n) → Y) (W : Set N)
    (θ : N → EuclideanSpace ℝ (Fin n)) (θs : ℕ → N → EuclideanSpace ℝ (Fin n)),
    IsOpen W ∧ x ∈ W ∧ ContMDiffOn (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ θ W ∧
    (∀ x' ∈ W, ι x' = e (θ x')) ∧
    Function.Bijective (mfderiv (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) θ x) ∧
    (∀ᶠ j in atTop, ContMDiffOn (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ (θs j) W ∧
      ∀ x' ∈ W, Θ j x' = e (θs j x')) ∧
    ∀ c ∈ atlas (EuclideanSpace ℝ (Fin n)) N,
      MapCInfConvergenceOnCompacts (c.target ∩ c.symm ⁻¹' W)
        (fun j z => θs j (c.symm z)) (fun z => θ (c.symm z))

/-- `LocalReadConvergence` is `LocalReadConvergenceAt` at every point. -/
theorem localReadConvergence_iff {Y : Type*} {Θ : ℕ → N → Y} {ι : N → Y} :
    LocalReadConvergence n Θ ι ↔ ∀ x, LocalReadConvergenceAt n Θ ι x :=
  Iff.rfl

/-- `LocalReadConvergenceAt` only depends on the limit near the point. -/
theorem LocalReadConvergenceAt.congr {Y : Type*} {Θ : ℕ → N → Y} {ι ι' : N → Y} {x : N}
    (h : LocalReadConvergenceAt n Θ ι x) (hι : ι =ᶠ[𝓝 x] ι') :
    LocalReadConvergenceAt n Θ ι' x := by
  obtain ⟨e, W, θ, θs, hW, hxW, hθ, hιe, hbij, hev, hconv⟩ := h
  obtain ⟨U, hU, hUo, hxU⟩ := eventually_nhds_iff.1 hι
  refine ⟨e, W ∩ U, θ, θs, hW.inter hUo, ⟨hxW, hxU⟩, hθ.mono inter_subset_left,
    fun x' hx' => (hU x' hx'.2).symm.trans (hιe x' hx'.1), hbij, ?_, fun c hc => ?_⟩
  · filter_upwards [hev] with j hj
    exact ⟨hj.1.mono inter_subset_left, fun x' hx' => hj.2 x' hx'.1⟩
  · exact mapCInfConvergenceOnCompacts_mono
      (inter_subset_inter_right _ (preimage_mono inter_subset_left)) (hconv c hc)

/-- `LocalReadConvergenceAt` survives an eventual reindexing `Θ'_j = Θ_{σ j}`, `σ → ∞`. -/
theorem LocalReadConvergenceAt.reindex {Y : Type*} {Θ Θ' : ℕ → N → Y} {ι : N → Y} {x : N}
    (h : LocalReadConvergenceAt n Θ ι x) {σ : ℕ → ℕ} (hσ : Tendsto σ atTop atTop)
    (hΘ : ∀ᶠ j in atTop, Θ' j = Θ (σ j)) : LocalReadConvergenceAt n Θ' ι x := by
  obtain ⟨e, W, θ, θs, hW, hxW, hθ, hιe, hbij, hev, hconv⟩ := h
  refine ⟨e, W, θ, fun j => θs (σ j), hW, hxW, hθ, hιe, hbij, ?_,
    fun c hc => mapCInfConvergenceOnCompacts_comp_tendsto (hconv c hc) hσ⟩
  filter_upwards [hσ.eventually hev, hΘ] with j hj hj'
  exact ⟨hj.1, fun x' hx' => by rw [hj']; exact hj.2 x' hx'⟩

/-! ## The diagonal argument -/

/-- **Local subsequential limits glue to one subsequential limit** (the diagonal argument).
Let `N` be Lindelöf, and `P Θ ι x` a property of a sequence `Θ`, a limit `ι` and a point `x`,
local in `ι`, stable under eventual reindexing of `Θ`, and forcing `ι x ∈ S`, where limits in
`S` are unique. If every `x` has an open neighbourhood `O` such that every subsequence `ψ₀` has
a further subsequence `ψ₁` and a limit `ι` with `Θ_{ψ₀ ψ₁ j} x' → ι x'` and `P` at all
`x' ∈ O`, then one subsequence `ψ` and one limit `ι` have both at every point of `N`. -/
theorem exists_subseq_of_local_subseq {N Y : Type*} [TopologicalSpace N] [LindelofSpace N]
    [TopologicalSpace Y] (Θ : ℕ → N → Y) (S : Set Y)
    (hS : ∀ y₁ ∈ S, ∀ y₂ ∈ S, ∀ u : ℕ → Y, Tendsto u atTop (𝓝 y₁) →
      Tendsto u atTop (𝓝 y₂) → y₁ = y₂)
    (P : (ℕ → N → Y) → (N → Y) → N → Prop)
    (hPS : ∀ Θ' ι x, P Θ' ι x → ι x ∈ S)
    (hPcongr : ∀ Θ' ι ι' x, P Θ' ι x → ι =ᶠ[𝓝 x] ι' → P Θ' ι' x)
    (hPreindex : ∀ Θ' Θ'' ι x (σ : ℕ → ℕ), Tendsto σ atTop atTop →
      (∀ᶠ j in atTop, Θ'' j = Θ' (σ j)) → P Θ' ι x → P Θ'' ι x)
    (hloc : ∀ x, ∃ O : Set N, IsOpen O ∧ x ∈ O ∧ ∀ ψ₀ : ℕ → ℕ, StrictMono ψ₀ →
      ∃ ψ₁ : ℕ → ℕ, StrictMono ψ₁ ∧ ∃ ι : N → Y, ∀ x' ∈ O,
        Tendsto (fun j => Θ (ψ₀ (ψ₁ j)) x') atTop (𝓝 (ι x')) ∧
        P (fun j => Θ (ψ₀ (ψ₁ j))) ι x') :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∃ ι : N → Y, ∀ x,
      Tendsto (fun j => Θ (ψ j) x) atTop (𝓝 (ι x)) ∧ P (fun j => Θ (ψ j)) ι x := by
  classical
  rcases isEmpty_or_nonempty N with hN | hN
  · exact ⟨id, strictMono_id, fun x => isEmptyElim x, fun x => isEmptyElim x⟩
  choose O hO hxO hstep using hloc
  choose ψ₁ hψ₁ ι₁ hι₁ using hstep
  obtain ⟨t, htc, htU⟩ := countable_cover_nhds (fun x => (hO x).mem_nhds (hxO x))
  have hmemU : ∀ x, ∃ y ∈ t, x ∈ O y := by
    intro x
    have hx : x ∈ ⋃ y ∈ t, O y := htU ▸ mem_univ x
    obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.1 hx
    exact ⟨y, hy, hxy⟩
  have htne : t.Nonempty := by
    obtain ⟨x⟩ := hN
    obtain ⟨y, hy, -⟩ := hmemU x
    exact ⟨y, hy⟩
  obtain ⟨f, hf⟩ := htc.exists_eq_range htne
  have hcov : ∀ x, ∃ m, x ∈ O (f m) := by
    intro x
    obtain ⟨y, hy, hxy⟩ := hmemU x
    rw [hf] at hy
    obtain ⟨m, rfl⟩ := hy
    exact ⟨m, hxy⟩
  -- The nested subsequences `seq (m + 1) = seq m ∘ ψ₁ (f m) (seq m)`.
  let seq : ℕ → {ψ : ℕ → ℕ // StrictMono ψ} := fun m =>
    Nat.rec (motive := fun _ => {ψ : ℕ → ℕ // StrictMono ψ}) ⟨id, strictMono_id⟩
      (fun m s => ⟨fun j => s.1 (ψ₁ (f m) s.1 s.2 j), s.2.comp (hψ₁ (f m) s.1 s.2)⟩) m
  have hseq : ∀ m j, (seq (m + 1)).1 j = (seq m).1 (ψ₁ (f m) (seq m).1 (seq m).2 j) :=
    fun _ _ => rfl
  have hnest : ∀ m k, m ≤ k →
      ∃ τ : ℕ → ℕ, StrictMono τ ∧ ∀ i, (seq k).1 i = (seq m).1 (τ i) := by
    intro m k hmk
    induction k, hmk using Nat.le_induction with
    | base => exact ⟨id, strictMono_id, fun _ => rfl⟩
    | succ k _ ih =>
      obtain ⟨τ, hτ, hτe⟩ := ih
      exact ⟨fun i => τ (ψ₁ (f k) (seq k).1 (seq k).2 i), hτ.comp (hψ₁ _ _ _),
        fun i => by rw [hseq, hτe]⟩
  choose τ hτ hτe using hnest
  -- The diagonal subsequence.
  let ψ : ℕ → ℕ := fun j => (seq j).1 j
  have hψ : StrictMono ψ := by
    refine strictMono_nat_of_lt_succ fun j => ?_
    change (seq j).1 j < (seq (j + 1)).1 (j + 1)
    rw [hseq]
    exact (seq j).2 (lt_of_lt_of_le (Nat.lt_succ_self j) ((hψ₁ (f j) _ _).id_le (j + 1)))
  have hre : ∀ m, ∃ σ : ℕ → ℕ, Tendsto σ atTop atTop ∧
      ∀ᶠ j in atTop, ψ j = (seq (m + 1)).1 (σ j) := by
    intro m
    refine ⟨fun j => if h : m + 1 ≤ j then τ (m + 1) j h j else j, ?_, ?_⟩
    · refine tendsto_atTop_mono (fun j => ?_) tendsto_id
      split_ifs with h
      · exact (hτ (m + 1) j h).id_le j
      · exact le_rfl
    · filter_upwards [eventually_ge_atTop (m + 1)] with j hj
      split_ifs with h
      · exact hτe (m + 1) j h j
      · exact absurd hj h
  choose σ hσ hσe using hre
  -- The local limits along the diagonal subsequence.
  let ιm : ℕ → N → Y := fun m => ι₁ (f m) (seq m).1 (seq m).2
  have hloc' : ∀ m, ∀ x' ∈ O (f m), Tendsto (fun j => Θ (ψ j) x') atTop (𝓝 (ιm m x')) ∧
      P (fun j => Θ (ψ j)) (ιm m) x' := by
    intro m x' hx'
    obtain ⟨h1, h2⟩ := hι₁ (f m) (seq m).1 (seq m).2 x' hx'
    have heq : ∀ᶠ j in atTop,
        Θ (ψ j) = Θ ((seq m).1 (ψ₁ (f m) (seq m).1 (seq m).2 (σ m j))) := by
      filter_upwards [hσe m] with j hj
      rw [hj]
    refine ⟨?_, hPreindex (fun j => Θ ((seq m).1 (ψ₁ (f m) (seq m).1 (seq m).2 j)))
      (fun j => Θ (ψ j)) (ιm m) x' (σ m) (hσ m) heq h2⟩
    refine (h1.comp (hσ m)).congr' ?_
    filter_upwards [heq] with j hj
    exact (congrFun hj x').symm
  -- The glued limit.
  let mx : N → ℕ := fun x => Nat.find (hcov x)
  have hmx : ∀ x, x ∈ O (f (mx x)) := fun x => Nat.find_spec (hcov x)
  have hagree : ∀ m, ∀ x' ∈ O (f m), ιm (mx x') x' = ιm m x' := by
    intro m x' hx'
    obtain ⟨h1, h2⟩ := hloc' m x' hx'
    obtain ⟨h1', h2'⟩ := hloc' (mx x') x' (hmx x')
    exact hS _ (hPS _ _ _ h2') _ (hPS _ _ _ h2) _ h1' h1
  refine ⟨ψ, hψ, fun x => ιm (mx x) x, fun x => ?_⟩
  obtain ⟨h1, h2⟩ := hloc' (mx x) x (hmx x)
  have hev : ιm (mx x) =ᶠ[𝓝 x] fun x' => ιm (mx x') x' := by
    filter_upwards [(hO (f (mx x))).mem_nhds (hmx x)] with x' hx'
    exact (hagree _ x' hx').symm
  exact ⟨h1, hPcongr _ _ _ x h2 hev⟩

end RicciFlow.Analysis.Manifold
