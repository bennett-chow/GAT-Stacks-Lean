/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.ChartGradientFlowForwardToEnd
import RicciFlow.Bamler.Structure.TimeDepLocalFlowNhdsProof
import RicciFlow.Bamler.Structure.Thm1569SlabForwardChartLeavesProof
import RicciFlow.Bamler.Structure.Thm1569FourNoDevWA

/-! # (ode-chain) `TimeDepForwardToEndStatement`, proved (J732)

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, Theorem 15.69, the ODE step of the
paragraph "Next, suppose that `Δ ≥ 3`" (l.5722–5725). Generic: no Bamler data enters.

* `timeDepForwardExtend`: forward twin of `timeDepBackwardChain`. A solution through `(σ, p)`
  on `(σ - ε, c₁)` is extended to `(σ - ε, c₂)` without changing it on `(-∞, c₀]`, `c₀ < c₁`,
  given local solutions of a uniform length `r` at every point of `[σ, c₂] × K` and confinement in
  `K`. Junctions `e ∈ [c₀, s)` advance the right end by `r / 2` per step
  (`hasMFDerivAt_glue_at_junction`).
* `timeDepForwardToEnd`: the times `B n = b - (b - σ)/(n + 2)` increase to `b`. Recursion over
  `n` (uniform existence time on `[σ, B (n + 2)] × K` from the proved
  `timeDepUniformLocalFlow_of_nhds timeDepLocalFlowNhds`) gives solutions `γₙ` on
  `(σ - ε, B (n + 1))` with `γₖ = γₘ` on `(-∞, B m]` for `m ≤ k`. The limit curve
  `s ↦ γ_{N s} s` (`s < B (N s)`) agrees with `γₙ` near every `s < B n`. No uniqueness is used.

The closed chain: (ode-chain) → (fw-nd) (`thm1569SlabRadiusNoEarlyDeath'_of_forwardToEnd`, J722)
→ (ER-fwd) (`thm1569SlabRadiusForwardExistence'_of_noEarlyDeath'`, J703) → `hEnd`
(`thm1569EndpointLimit'_of_forwardExistence`) → Theorem 15.69 at `Δ = 4` without `hEnd`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Manifold Bundle DifferentialGeometry
open scoped Manifold ContDiff Topology
universe u uE
namespace RicciFlow.Bamler.Structure

/-- **Forward extension under confinement** (generic; no regularity of `X`). Let every
`(e, x) ∈ [σ, c₂] × K` have an integral curve of `X` through it on `(e - r, e + r)`, and let
every integral curve through `(σ, p)` on `(σ - ε, τ')`, `σ < τ' ≤ c₂`, stay in `K` on `[σ, τ')`.
A solution `γ` through `(σ, p)` on `(σ - ε, c₁)` extends to a solution on `(σ - ε, c₂)` equal to
`γ` on `(-∞, c₀]`, for any `σ ≤ c₀ < c₁`. -/
theorem timeDepForwardExtend {d : ℕ} {M : Type u} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) M]
    (X : ℝ → (x : M) → TangentSpace (𝓡 d) x) {σ c₀ c₁ c₂ ε r : ℝ} (p : M) (K : Set M)
    (hσc₀ : σ ≤ c₀) (hc₀₁ : c₀ < c₁) (hr : 0 < r)
    (hloc : ∀ e ∈ Icc σ c₂, ∀ x ∈ K, ∃ W : ℝ → M, W e = x ∧
      ∀ t ∈ Ioo (e - r) (e + r), HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡 d) W t
        ((1 : ℝ →L[ℝ] ℝ).smulRight (X t (W t))))
    (hconf : ∀ τ' ∈ Ioc σ c₂, ∀ γ : ℝ → M, γ σ = p →
      (∀ s ∈ Ioo (σ - ε) τ', HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡 d) γ s
        ((1 : ℝ →L[ℝ] ℝ).smulRight (X s (γ s)))) → ∀ s ∈ Ico σ τ', γ s ∈ K)
    (γ : ℝ → M) (hγσ : γ σ = p)
    (hγ : ∀ s ∈ Ioo (σ - ε) c₁, HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡 d) γ s
        ((1 : ℝ →L[ℝ] ℝ).smulRight (X s (γ s)))) :
    ∃ γ' : ℝ → M, (∀ t ≤ c₀, γ' t = γ t) ∧ ∀ s ∈ Ioo (σ - ε) c₂,
      HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡 d) γ' s ((1 : ℝ →L[ℝ] ℝ).smulRight (X s (γ' s))) := by
  have key : ∀ k : ℕ, ∃ γ' : ℝ → M, (∀ t ≤ c₀, γ' t = γ t) ∧
      ∀ s ∈ Ioo (σ - ε) (min c₂ (c₁ + k * (r / 2))), HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡 d) γ' s
        ((1 : ℝ →L[ℝ] ℝ).smulRight (X s (γ' s))) := by
    intro k
    induction k with
    | zero =>
      refine ⟨γ, fun t _ => rfl, fun s hs => hγ s ⟨hs.1, ?_⟩⟩
      have h2 := hs.2
      simp only [Nat.cast_zero, zero_mul, add_zero] at h2
      exact lt_of_lt_of_le h2 (min_le_right _ _)
    | succ k ih =>
      obtain ⟨γ', hγ'c, hγ'⟩ := ih
      set s := min c₂ (c₁ + k * (r / 2)) with hs
      rcases le_or_gt c₂ s with hsc | hsc
      · refine ⟨γ', hγ'c, fun t ht => hγ' t ⟨ht.1, ?_⟩⟩
        exact lt_of_lt_of_le ht.2 ((min_le_left _ _).trans hsc)
      · have hle : c₁ + k * (r / 2) ≤ c₂ := by
          by_contra hcon
          have h' : s = c₂ := by rw [hs]; exact min_eq_left (le_of_not_ge hcon)
          linarith
        have hs1 : s = c₁ + k * (r / 2) := by rw [hs]; exact min_eq_right hle
        have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
        have hc₀s : c₀ < s := by rw [hs1]; nlinarith
        set e := max (s - r / 4) c₀ with he
        have hes : e < s := max_lt (by linarith) hc₀s
        have hc₀e : c₀ ≤ e := le_max_right _ _
        have hse : s - r / 4 ≤ e := le_max_left _ _
        have hγ'σ : γ' σ = p := by rw [hγ'c σ hσc₀, hγσ]
        have hγ'e : γ' e ∈ K :=
          hconf s ⟨by linarith, hsc.le⟩ γ' hγ'σ hγ' e ⟨by linarith, hes⟩
        obtain ⟨W, hWe, hW⟩ := hloc e ⟨by linarith, by linarith⟩ (γ' e) hγ'e
        have hglue := hasMFDerivAt_glue_at_junction X γ' W (a := σ - ε) (b := e + r) hWe.symm
          (fun t ht => hγ' t ⟨ht.1, lt_of_le_of_lt ht.2 hes⟩)
          (fun t ht => hW t ⟨by linarith [ht.1], ht.2⟩)
        refine ⟨fun t => if t ≤ e then γ' t else W t, fun t ht => ?_,
          fun t ht => hglue t ⟨ht.1, ?_⟩⟩
        · dsimp only
          rw [ite_eq_left (ht.trans hc₀e)]
          exact hγ'c t ht
        · have h1 := ht.2
          have h2 := min_le_right c₂ (c₁ + ((k + 1 : ℕ) : ℝ) * (r / 2))
          push_cast at h1 h2
          linarith
  obtain ⟨k, hk⟩ := exists_nat_ge ((c₂ - c₁) / (r / 2))
  obtain ⟨γ', hc, hγ'⟩ := key k
  refine ⟨γ', hc, fun s hs => hγ' s ⟨hs.1, lt_min hs.2 ?_⟩⟩
  rw [div_le_iff₀ (by positivity)] at hk
  linarith [hs.2]

/-- **(ode-chain) `TimeDepForwardToEndStatement`, proved**: recursion over the times
`B n = b - (b - σ)/(n + 2) ↑ b` with `timeDepForwardExtend`, and the limit curve. -/
theorem timeDepForwardToEnd : TimeDepForwardToEndStatement.{u} := by
  intro d M _ _ _ _ X a σ b haσ hσb hX p K hK hpK hconf
  have hU : ∀ c, c < b → ∃ r : ℝ, 0 < r ∧ ∀ e ∈ Icc σ c, ∀ x ∈ K, ∃ W : ℝ → M, W e = x ∧
      ∀ t ∈ Ioo (e - r) (e + r), HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡 d) W t
        ((1 : ℝ →L[ℝ] ℝ).smulRight (X t (W t))) := fun c hc =>
    timeDepUniformLocalFlow_of_nhds timeDepLocalFlowNhds d M X a b hX σ c haσ hc K hK
  set B : ℕ → ℝ := fun n => b - (b - σ) / ((n : ℝ) + 2) with hB
  have hBlt : ∀ n, B n < b := by
    intro n
    have : 0 < (b - σ) / ((n : ℝ) + 2) := div_pos (by linarith) (by positivity)
    change b - (b - σ) / ((n : ℝ) + 2) < b
    linarith
  have hσB : ∀ n, σ < B n := by
    intro n
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have : (b - σ) / ((n : ℝ) + 2) < b - σ := div_lt_self (by linarith) (by linarith)
    change σ < b - (b - σ) / ((n : ℝ) + 2)
    linarith
  have hBs : ∀ n, B n < B (n + 1) := by
    intro n
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have : (b - σ) / (((n + 1 : ℕ) : ℝ) + 2) < (b - σ) / ((n : ℝ) + 2) :=
      div_lt_div_of_pos_left (by linarith) (by positivity) (by push_cast; linarith)
    change b - (b - σ) / ((n : ℝ) + 2) < b - (b - σ) / (((n + 1 : ℕ) : ℝ) + 2)
    linarith
  have hBm : Monotone B := monotone_nat_of_le_succ fun n => (hBs n).le
  have hex : ∀ s, s < b → ∃ n, s < B n := by
    intro s hs
    obtain ⟨n, hn⟩ := exists_nat_gt ((b - σ) / (b - s))
    refine ⟨n, ?_⟩
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    rw [div_lt_iff₀ (by linarith)] at hn
    have : (b - σ) / ((n : ℝ) + 2) < b - s := by
      rw [div_lt_iff₀ (by positivity)]
      nlinarith
    change s < b - (b - σ) / ((n : ℝ) + 2)
    linarith
  obtain ⟨r₁, hr₁, hloc₁⟩ := hU (B 1) (hBlt 1)
  obtain ⟨W₀, hW₀σ, hW₀⟩ := hloc₁ σ ⟨le_rfl, (hσB 1).le⟩ p hpK
  obtain ⟨γ₀, hγ₀c, hγ₀⟩ := timeDepForwardExtend X p K (c₀ := σ) (c₁ := σ + r₁) (c₂ := B 1)
    le_rfl (by linarith) hr₁ hloc₁
    (fun τ' hτ' γ hγσ hγ => hconf τ' ⟨hτ'.1, hτ'.2.trans (hBlt 1).le⟩ r₁ hr₁ γ hγσ hγ)
    W₀ hW₀σ hW₀
  have hstep : ∀ n : ℕ, ∀ γ : ℝ → M, γ σ = p →
      (∀ s ∈ Ioo (σ - r₁) (B (n + 1)), HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡 d) γ s
        ((1 : ℝ →L[ℝ] ℝ).smulRight (X s (γ s)))) →
      ∃ γ' : ℝ → M, (∀ t ≤ B n, γ' t = γ t) ∧ ∀ s ∈ Ioo (σ - r₁) (B (n + 1 + 1)),
        HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡 d) γ' s ((1 : ℝ →L[ℝ] ℝ).smulRight (X s (γ' s))) := by
    intro n γ hγσ hγ
    obtain ⟨r, hr, hloc⟩ := hU (B (n + 1 + 1)) (hBlt _)
    exact timeDepForwardExtend X p K (hσB n).le (hBs n) hr hloc
      (fun τ' hτ' γ hγσ hγ => hconf τ' ⟨hτ'.1, hτ'.2.trans (hBlt _).le⟩ r₁ hr₁ γ hγσ hγ)
      γ hγσ hγ
  choose! F hFc hFd using hstep
  obtain ⟨seq, hseq0, hseqS⟩ : ∃ seq : ℕ → ℝ → M, seq 0 = γ₀ ∧
      ∀ n, seq (n + 1) = F n (seq n) :=
    ⟨fun n => Nat.rec (motive := fun _ => ℝ → M) γ₀ (fun k g => F k g) n, rfl, fun _ => rfl⟩
  have hP : ∀ n : ℕ, seq n σ = p ∧ ∀ s ∈ Ioo (σ - r₁) (B (n + 1)), HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡 d)
      (seq n) s ((1 : ℝ →L[ℝ] ℝ).smulRight (X s (seq n s))) := by
    intro n
    induction n with
    | zero =>
      rw [hseq0]
      exact ⟨(hγ₀c σ le_rfl).trans hW₀σ, hγ₀⟩
    | succ k ih =>
      rw [hseqS]
      exact ⟨(hFc k (seq k) ih.1 ih.2 σ (hσB k).le).trans ih.1, hFd k (seq k) ih.1 ih.2⟩
  have hagree : ∀ m k, m ≤ k → ∀ t ≤ B m, seq k t = seq m t := by
    intro m k hmk
    induction k, hmk using Nat.le_induction with
    | base => intro t _; rfl
    | succ k hmk ih =>
      intro t ht
      rw [hseqS, hFc k (seq k) (hP k).1 (hP k).2 t (ht.trans (hBm hmk)), ih t ht]
  obtain ⟨N, hN⟩ : ∃ N : ℝ → ℕ, ∀ s, s < b → s < B (N s) :=
    ⟨fun s => Classical.epsilon fun n => s < B n, fun s hs => Classical.epsilon_spec (hex s hs)⟩
  refine ⟨r₁, hr₁, fun s => seq (N s) s, (hP _).1, fun s hs => ?_⟩
  have hsN := hN s hs.2
  have heq : (fun s' => seq (N s') s') =ᶠ[𝓝 s] seq (N s) := by
    filter_upwards [Iio_mem_nhds hsN, Iio_mem_nhds hs.2] with s' h1 h2
    have h3 := hN s' h2
    rcases le_total (N s') (N s) with h | h
    · exact (hagree (N s') (N s) h s' h3.le).symm
    · exact hagree (N s) (N s') h s' h1.le
  exact ((hP (N s)).2 s ⟨hs.1, hsN.trans (hBs _)⟩).congr_of_eventuallyEq heq

/-! ## The closed chain to `hEnd` and Theorem 15.69 at `Δ = 4` -/

section Chain

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **(fw-nd) `Thm1569SlabRadiusNoEarlyDeathStatement'`, proved** (J722 over (ode-chain)). -/
theorem thm1569SlabRadiusNoEarlyDeath'_closed {n Δ : ℕ} :
    Thm1569SlabRadiusNoEarlyDeathStatement'.{u} E n Δ :=
  thm1569SlabRadiusNoEarlyDeath'_of_forwardToEnd timeDepForwardToEnd

/-- **(ER-fwd) `Thm1569SlabRadiusForwardExistenceStatement'`, proved** (J703 over (fw-nd)). -/
theorem thm1569SlabRadiusForwardExistence'_closed {n Δ : ℕ} :
    Thm1569SlabRadiusForwardExistenceStatement'.{u} E n Δ :=
  thm1569SlabRadiusForwardExistence'_of_noEarlyDeath' thm1569SlabRadiusNoEarlyDeath'_closed

/-- **`hEnd` `Thm1569EndpointLimitStatement'`, proved** (over (ER-fwd)). -/
theorem thm1569EndpointLimit'_closed {n Δ : ℕ} :
    Thm1569EndpointLimitStatement'.{u} E n Δ :=
  thm1569EndpointLimit'_of_forwardExistence thm1569SlabRadiusForwardExistence'_closed

end Chain

/-- **`hEnd` in the box 2.18 binder shape, proved** (`ℝⁿ`, `Δ = 4`, universe `0`). -/
theorem thm1569EndpointLimit'_four_coneALE :
    ∀ (n : ℕ) [NeZero n], Thm1569EndpointLimitStatement'.{0} (EuclideanSpace ℝ (Fin n)) n 4 :=
  fun _ _ => thm1569EndpointLimit'_closed

/-- **Theorem 15.69 at `Δ = 4` in every dimension over `hT`, `hK`, `hP`**: J697's
`thm1569_four_coneALE_noCSR` with `hEnd` discharged. -/
theorem thm1569_four_coneALE_noCSR_noEnd
    (hT : ∀ (n : ℕ) [NeZero n], Thm1569TensorStatement.{0} (EuclideanSpace ℝ (Fin n)))
    (hK : ∀ (n : ℕ) [NeZero n], Thm1569KernelStatement.{0} (EuclideanSpace ℝ (Fin n)))
    (hP : ∀ (n : ℕ) [NeZero n], Thm1569StructureStatement.{0} (EuclideanSpace ℝ (Fin n)) n 4) :
    ∀ (n : ℕ) [NeZero n], Thm1569Statement.{0, 0} (EuclideanSpace ℝ (Fin n)) n 4 :=
  thm1569_four_coneALE_noCSR hT hK hP thm1569EndpointLimit'_four_coneALE

/-- **Theorem 15.69 at `Δ = 4` in every dimension over (T-1a), (T-2), `hK`, `hP`**: J697's
`thm1569_four_coneALE_noCSR_children` with (ER-fwd) discharged. -/
theorem thm1569_four_coneALE_noCSR_children_noEnd
    (hband : ∀ (n : ℕ) [NeZero n],
      Thm1569RowTensorBandStatement.{0} (EuclideanSpace ℝ (Fin n)))
    (hpass : ∀ (n : ℕ) [NeZero n],
      Thm1569TensorLimitPassageStatement.{0} (EuclideanSpace ℝ (Fin n)))
    (hK : ∀ (n : ℕ) [NeZero n], Thm1569KernelStatement.{0} (EuclideanSpace ℝ (Fin n)))
    (hP : ∀ (n : ℕ) [NeZero n], Thm1569StructureStatement.{0} (EuclideanSpace ℝ (Fin n)) n 4) :
    ∀ (n : ℕ) [NeZero n], Thm1569Statement.{0, 0} (EuclideanSpace ℝ (Fin n)) n 4 :=
  thm1569_four_coneALE_noCSR_children hband hpass hK hP
    fun _ _ => thm1569SlabRadiusForwardExistence'_closed

end RicciFlow.Bamler.Structure
