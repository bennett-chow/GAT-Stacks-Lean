/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.RegularPartAlong

/-! # The shared Theorem 9.21 child along the given sequence, closed over two children

Bamler II, arXiv v2 `synthflow31-arxiv-2.tex`, `Thm_smooth_convergence` (Theorem 9.31,
journal 9.21) and Definition 9.30 (journal 9.20); Bamler III, arXiv:2009.03243v2.

`LimitRowSmoothConvergenceAlongStatement E` (`RegularPartAlong.lean`) is closed here
(`limitRowSmoothConvergenceAlong_of_children`) over two children:

* `LimitRowSliceAlongStatement E` (the core, Theorem 9.31 at one window time): for every window
  time `t` of the limit there are maps `χ k : X^∞_t → M_{φ k}` along the **whole** sequence `φ`
  satisfying clauses (A) and (B) of the shared child at the time `t`. These are the slices at
  time `t` of the time-preserving maps `ψ_k : U_k → V_k` of Theorem 9.31 (one exhaustion
  `U_1 ⊂ U_2 ⊂ ⋯` of `ℛ*` along the whole sequence), extended arbitrarily off `U_k`.
* `LimitRowAlongCaptureStatement E` (clause (C)): row points with a curvature-radius floor and a
  kernel-density floor at relative times in a compact subinterval of the window subconverge to a
  point of a regular chart of the limit, with convergence of the scalar curvature. It does not
  involve the maps `ψ`.

The assembly glues the slice maps into one space-time map
`ψ k x = χ_{t(x)} k (x)` for `t(x) ∈ (a, 0)` (and the pole of the row otherwise). Clause (A) and
(B) of the shared child only read `ψ k` on a single slice, so they are those of the slice maps.

Correction to the docstring of (C) in `RegularPartAlong.lean`: the radius floor and the volume
noncollapsing produce a witness of Definition 9.30 along the further subsequence, so the limit
point lies in `ℛ*` of that subsequence (equivalently in `ℛ` by Theorem 9.31, and then in `ℛ*`
of the whole sequence by `Cor_RRstar_RR`); it is not directly a point of `ℛ*` of the whole
sequence.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff ENNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private local instance {Y : ℝ} (X : LimitRow.{u} E Y) : MeasurableSpace X.M := borel _
private local instance {Y : ℝ} (X : LimitRow.{u} E Y) : BorelSpace X.M := ⟨rfl⟩

variable (E) in
/-- **The core child: Bamler II, Theorem 9.31 (journal 9.21) at one window time, along the
given sequence.** In the situation of `LimitRowSmoothConvergenceAlongStatement E`, for every
time `t` of the limit in the window `(a, 0)` there are maps `χ k : X^∞_t → M_{φ k}` such that

* (A) for every regular chart `c` of the limit with `t ∈ c.times` whose slice at `t` lies in
  `ℛ*`, a nonempty chart has dimension `dim E`, and there is a `SliceConvergence` of the rows at
  times `T_k + t` to `(c.Carrier, c.metric t)` along `φ` whose charts are `χ k ∘ c_t`;
* (B) for every compact `K ⊆ ℛ*_t` there is `r₀ > 0` with, eventually, `r_Rm(χ k y) ≥ r₀` on
  `K` at time `T_k + t`, and for every `ε > 0`, eventually `ν^∞_t(K) ≤ ν^k_{T_k+t}(χ k '' K) + ε`.

*Why true.* Theorem 9.31 gives open `U_1 ⊂ U_2 ⊂ ⋯` exhausting `ℛ*` (of the whole sequence,
Definition 9.30) and time-preserving diffeomorphisms `ψ_k : U_k → V_k ⊆ ℛ^k` with
`ψ_k^* g_k → g^∞`, `v_k ∘ ψ_k → v^∞` in `C^∞_loc(ℛ*)`, for the tail `k ≥ M`; `χ k` is the
spatial part of `ψ_k` on the slice `U_{k-M} ∩ X^∞_t`, extended arbitrarily. (A): domains
`c_t⁻¹(U_{k-M})`; metric convergence from that of `ψ_k^* g_k`; the radius floor from the
curvature bound on a compact space-time neighbourhood in `ℛ*`; the density floor from
`v^∞ > 0` on `ℛ` (full support and the strong maximum principle); the dimension from
invariance of domain. (B): the same radius floor, and `ν^k(χ_k(K)) = ∫_K (v_k ∘ ψ_k)
d(ψ_k^* g_k) → ∫_K v^∞ dg^∞ = ν^∞_t(K)` by injectivity of `ψ_k` on `U_k ⊇ K`. -/
def LimitRowSliceAlongStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y),
    Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      IsLimitRowSlabLimit Z φ R C → ∀ (a : ℝ) (M : ℕ),
      (∀ k, (Z (φ (k + M))).shiftStart < a) →
      Setting (limitRowWindow Z φ R M a) (limitRowWindowCorrespondence Z φ R C M a)
        (∅ ∩ Ioo a 0) (bamlerHn (Module.finrank ℝ E)) →
      ∀ (hI : ∀ o, (limitRowWindow Z φ R M a o).times.OrdConnected)
        (hIn : ∀ o, (limitRowWindow Z φ R M a o).times.Nontrivial)
        (hcompat : RegularPartsCompatible (limitRowWindow Z φ R M a)),
      ∀ (t : R.times) (htw : (t : ℝ) ∈ Ioo a 0),
      ∃ χ : ∀ k : ℕ, R.flow.Slice t → (Z (φ k)).M,
        -- (A) slice convergence in every chart whose slice at `t` lies in `ℛ*`
        (∀ (c : R.flow.RegularChart) (hs : (t : ℝ) ∈ c.times),
          (∀ y : c.Carrier, limitRowWindowPoint Z φ R M a (c.times_subset hs) htw
              (c.slice ⟨t, hs⟩ y) ∈
            smoothSet (limitRowWindowCorrespondence Z φ R C M a) (∅ ∩ Ioo a 0) hI hIn
              hcompat) →
          (Nonempty c.Carrier → c.dim = Module.finrank ℝ E) ∧
          ∃ L : SliceConvergence Z φ t (c.metric t),
            ∀ k y, L.chart k y = χ k (c.slice ⟨t, hs⟩ y)) ∧
        -- (B) radius floor and mass capture on compact subsets of `ℛ*_t`
        (∀ (K : Set (R.flow.Slice t)), IsCompact K →
          (∀ y ∈ K, limitRowWindowPoint Z φ R M a t.2 htw y ∈
            smoothSet (limitRowWindowCorrespondence Z φ R C M a) (∅ ∩ Ioo a 0) hI hIn
              hcompat) →
          ∃ r₀ : ℝ, 0 < r₀ ∧
            (∀ᶠ k in atTop, ∀ y ∈ K, ENNReal.ofReal r₀ ≤
              curvatureRadius (Z (φ k)).S (χ k y) ((Z (φ k)).T + t)) ∧
            ∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop,
              (R.conjugate.probability t : Measure (R.flow.Slice t)) K ≤
                conjugateKernelMeasure (Z (φ k)).S.base.metric (Z (φ k)).K (Z (φ k)).T
                  (Z (φ k)).p ((Z (φ k)).T + t) (χ k '' K) + ENNReal.ofReal ε)

variable (E) in
/-- **Clause (C) of the shared child: row-to-limit capture with scalar curvature** (Bamler II,
Theorem 9.31(a), (c) and Definition 9.30). In the situation of
`LimitRowSmoothConvergenceAlongStatement E`, row points `x j` of `Z (φ (ξ₀ j))` at times
`T + τ j`, `τ j ∈ [b₁, b₂]`, `a < b₁`, `-1 ≤ b₁`, `b₂ < 0`, with curvature radius `≥ r₀` and pole
kernel density `≥ δ` have a further subsequence `ξ`, a regular chart `c` of the limit, a chart
time `s ∈ [b₁, b₂]` and a point `z` with `τ (ξ j) → s` and convergence of the scalar curvatures
to that of `c.metric s` at `z`.

*Why true.* The band `-1 ≤ b₁` keeps the pointed Nash entropy `≥ -Y`, so the Gaussian upper
bound and the density floor `δ` bound the distance of `x j` from the `H_n`-centres of the pole
kernels; tightness of the conjugate kernels gives a further subsequence converging within the
correspondence to a point `x^∞` at a time `s ∈ [b₁, b₂]`. The radius floor and the volume
noncollapsing give a witness of Definition 9.30 along that subsequence, so `x^∞` is a point of
smooth convergence of the subsequence; Theorem 9.31(c) for the subsequence writes
`x j = ψ_j(q j)` with `q j → x^∞` in a regular chart `c`, and the `C²` convergence of the
metrics there gives the scalar curvature. -/
def LimitRowAlongCaptureStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y),
    Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      IsLimitRowSlabLimit Z φ R C → ∀ (a : ℝ) (M : ℕ),
      (∀ k, (Z (φ (k + M))).shiftStart < a) →
      Setting (limitRowWindow Z φ R M a) (limitRowWindowCorrespondence Z φ R C M a)
        (∅ ∩ Ioo a 0) (bamlerHn (Module.finrank ℝ E)) →
      ∀ (b₁ b₂ : ℝ), a < b₁ → -1 ≤ b₁ → b₂ < 0 → ∀ r₀ : ℝ, 0 < r₀ → ∀ δ : ℝ, 0 < δ →
        ∀ ξ₀ : ℕ → ℕ, StrictMono ξ₀ →
        ∀ (τ : ℕ → ℝ) (x : ∀ j, (Z (φ (ξ₀ j))).M), (∀ j, τ j ∈ Icc b₁ b₂) →
        (∀ j, ENNReal.ofReal r₀ ≤
          curvatureRadius (Z (φ (ξ₀ j))).S (x j) ((Z (φ (ξ₀ j))).T + τ j)) →
        (∀ j, δ ≤ (Z (φ (ξ₀ j))).K (Z (φ (ξ₀ j))).p (Z (φ (ξ₀ j))).T (x j)
          ((Z (φ (ξ₀ j))).T + τ j)) →
        ∃ ξ : ℕ → ℕ, StrictMono ξ ∧ ∃ (c : R.flow.RegularChart) (s : ℝ),
          s ∈ c.times ∧ s ∈ Icc b₁ b₂ ∧ ∃ z : c.Carrier,
            Tendsto (fun j => τ (ξ j)) atTop (𝓝 s) ∧
            Tendsto (fun j => metricScalarAt
              ((Z (φ (ξ₀ (ξ j)))).S.base.metric ((Z (φ (ξ₀ (ξ j)))).T + τ (ξ j)))
              (x (ξ j))) atTop (𝓝 (metricScalarAt (c.metric s) z))

/-- **The shared child over its two children**: glue the slice maps of
`LimitRowSliceAlongStatement E` into one space-time map (the pole off the window), and take
clause (C) from `LimitRowAlongCaptureStatement E`. -/
theorem limitRowSmoothConvergenceAlong_of_children
    (hcore : LimitRowSliceAlongStatement.{u} E)
    (hcap : LimitRowAlongCaptureStatement.{u} E) :
    LimitRowSmoothConvergenceAlongStatement.{u} E := by
  intro _ Y Z hlim φ R C hZ a M hlt hS hI hIn hcompat
  choose χ hA hB using hcore Y Z hlim φ R C hZ a M hlt hS hI hIn hcompat
  classical
  let ψ : ∀ k : ℕ, R.flow.SpaceTime → (Z (φ k)).M := fun k x =>
    if h : (x.time : ℝ) ∈ Ioo a 0 then χ x.time h k x.point else (Z (φ k)).p
  refine ⟨ψ, ?_, ?_, hcap Y Z hlim φ R C hZ a M hlt hS⟩
  · intro c s hs hsw hpts
    obtain ⟨hd, L, hL⟩ := hA ⟨s, c.times_subset hs⟩ hsw c hs hpts
    refine ⟨hd, L, fun k y => ?_⟩
    rw [hL k y]
    change _ = if h : s ∈ Ioo a 0 then _ else _
    rw [dite_eq_left hsw]
    rfl
  · intro s hs hsw K hK hKs
    obtain ⟨r₀, hr₀, hrad, hmass⟩ := hB ⟨s, hs⟩ hsw K hK hKs
    have hψ : ∀ k (y : R.flow.Slice ⟨s, hs⟩), ψ k ⟨⟨s, hs⟩, y⟩ = χ ⟨s, hs⟩ hsw k y := by
      intro k y
      change (if h : s ∈ Ioo a 0 then _ else _) = _
      rw [dite_eq_left hsw]
    refine ⟨r₀, hr₀, ?_, fun ε hε => ?_⟩
    · filter_upwards [hrad] with k hk y hy
      rw [hψ]
      exact hk y hy
    · filter_upwards [hmass ε hε] with k hk
      have himg : ((fun y => ψ k ⟨⟨s, hs⟩, y⟩) '' K) = χ ⟨s, hs⟩ hsw k '' K := by
        simp only [hψ]
      rw [himg]
      exact hk

end RicciFlow.Bamler.Structure
