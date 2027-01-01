/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.RegularPartSliceEngine
import RicciFlow.Bamler.Structure.RegularPartMass

/-! # Smooth convergence on `ℛ*` along the given sequence: one shared child

Bamler II (Inventiones 2023), Theorem 9.21 (arXiv v2 numbering 9.31, `Thm_smooth_convergence`)
and Definition 9.20; Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, `Cor_RRstar_RR`
(line 5264) and the proof of `Prop_eps_reg_codim_2` (lines 5911, 5946–5949).

The shared child `LimitRowSmoothConvergenceAlongStatement E` is Theorem 9.21 for a far tail of
an `𝔽`-limit of limit rows restricted to a window `Ioo a 0` on which `Setting` holds, along the
**given** sequence `φ` (no further subsequence), in global form: one family of spatial maps
`ψ k : R.flow.SpaceTime → (Z (φ k)).M` (the spatial parts of the time-preserving maps
`ψ_k(x) = (ψ k x, T_k + t(x))` of Theorem 9.21), such that

* (A) in every regular chart `c` of the limit whose slice at a window time `s` lies in `ℛ*`,
  the composites `ψ k ∘ c(·, s)` are the charts of a `SliceConvergence` (exhaustion, `C^∞`
  convergence of the pulled back metrics, curvature-radius and kernel floors), and a nonempty
  chart has dimension `dim E` (Theorem 9.21(a));
* (B) on every compact `K ⊆ ℛ*_s` the images `ψ k '' K` have a uniform curvature-radius floor
  and capture, in the limit, at least the `ν^∞_s`-mass of `K` (Theorem 9.21(a), density line,
  with `dν^∞_s = v^∞ dg^∞_s` on `ℛ_s`);
* (C) row points at relative times in a compact subinterval of the window, with curvature
  radius `≥ r₀` and kernel density `≥ δ`, subconverge to a point of a regular chart of the
  limit, with convergence of the scalar curvature (Theorem 9.21(a), (c), Definition 9.20).

The three consumers are closed over it:

* `limitRowSmoothSetSlice_of_along` : `LimitRowSmoothSetSliceStatement E` from (A);
* `regularPartCompactCapture_of_along` : `RegularPartCompactCaptureStatement E n` from (B) and
  `LimitRowRegularStarStatement E` (`ℛ ⊆ ℛ*`);
* `regularScaleScalarCapture_of_along` : `RegularScaleScalarCaptureStatement E n` from (C).

## Whole sequence versus subsequence

`ℛ*` is defined (Definition 9.20, `smoothSet`) by witnesses along the whole sequence, and
Theorem 9.21 is stated in the source along that same sequence. The repository's atlas form
`thm921_atlas_of_setting` only gives, along a further subsequence of every subsequence, a
chartwise atlas. The whole-sequence form follows by the subsequence principle applied to the
real numbers `d_k = inf_ψ (distance of ψ^* g_k from g^∞ on U_m, …)`: every subsequence has a
further subsequence along which `d_k → 0`, hence `d_k → 0`, and near-optimal maps give `ψ k`.
The maps are E-generic (the rows are modelled on `E`); no chart transport `E → ℝⁿ` is used.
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
private local instance {n : ℕ} {Y : ℝ} (X : CodimTwoBadRowGen.{u} E n Y) :
    MeasurableSpace X.M := borel _
private local instance {n : ℕ} {Y : ℝ} (X : CodimTwoBadRowGen.{u} E n Y) :
    BorelSpace X.M := ⟨rfl⟩

variable (E) in
/-- **The shared child: a consumer-tailored fragment of Bamler II, Theorem 9.21 (arXiv 9.31;
synthflow31 l.5430) along the given sequence, on a window.** It is NOT the full theorem: it
keeps only per-slice spatial `C^∞` convergence in charts (A), radius floors and lower mass
semicontinuity (B), and the forward capture (C); it omits `ψ_k^* ∂_t → ∂_t`, the `C^∞`
convergence of `v_k ∘ ψ_k`, and the heat-kernel clauses (b), (d), (e), (f).

For an `𝔽`-limit `(φ, R, C)` of limit rows with tolerances tending to zero, a window
`Ioo a 0` and a tail `M` on which `Setting` holds, there are spatial maps
`ψ k : R.flow.SpaceTime → (Z (φ k)).M` (a point `x` of the limit at time `t` goes to the row
point `ψ k x` at time `T_k + t`) such that:

* (A) for every regular chart `c` of `R` and window time `s ∈ c.times` whose slice lies in
  `ℛ*`, a nonempty chart has dimension `dim E`, and there is a `SliceConvergence` of the rows at
  times `T_k + s` to `(c.Carrier, c.metric s)` along `φ` whose charts are `ψ k ∘ c(·, s)`;
* (B) for every window time `s` and compact `K ⊆ ℛ*_s` there is `r₀ > 0` with, eventually,
  `r_Rm(ψ k y, T_k + s) ≥ r₀` on `K`, and for every `ε > 0`, eventually
  `ν^∞_s(K) ≤ ν^k_{T_k + s}(ψ k '' K) + ε`;
* (C) for row points `x j` of `Z (φ (ξ₀ j))` at times `T + τ j`, `τ j ∈ [b₁, b₂]`,
  `a < b₁`, `-1 ≤ b₁`, `b₂ < 0`, with curvature radius `≥ r₀` and pole kernel density `≥ δ`,
  there are a further subsequence `ξ`, a regular chart `c`, a chart time `s ∈ [b₁, b₂]` and a
  point `z` with `τ (ξ j) → s` and convergence of the scalar curvatures to that of
  `c.metric s` at `z`.

*Why true.* Theorem 9.21 gives open `U_1 ⊂ U_2 ⊂ ⋯` exhausting `ℛ*` and time-preserving
diffeomorphisms `ψ_k : U_k → V_k ⊆ ℛ^k` along the whole sequence (see the module docstring)
with `ψ_k^* g_k → g^∞`, `ψ_k^* ∂_t → ∂_t`, `v_k ∘ ψ_k → v^∞` in `C^∞_loc(ℛ*)`; extend the
spatial parts arbitrarily off `U_k`. (A): `c(·, s)` is a smooth embedding into `ℛ*_s`
(compatibility of regular charts), so the composites are smooth charts with metric
convergence; the floors are those of (B) and `v^∞ > 0` on `ℛ`. (B): a compact space-time
neighbourhood of `K × {s}` lies in `ℛ*` (open), giving a curvature bound there and, since
`ψ_k` is almost isometric, row balls of a small uniform radius about `ψ_k(K)` inside its
image; and `ν^k(ψ_k(K)) = ∫_K (v_k ∘ ψ_k) d(ψ_k^* g_k) → ∫_K v^∞ dg^∞ = ν^∞_s(K)` (injectivity
of `ψ_k`). (C): the Gaussian upper bound (Nash entropy `≥ -Y` at scale `1`, `T - t ≤ 1`) and
the density floor bound the distance of `x j` from the `H_n`-centers, so a subsequence
converges within `C` to some `x^∞` at a time `s ∈ [b₁, b₂]`; the radius floor and the volume
noncollapsing make `x^∞ ∈ ℛ* ⊆ ℛ`, and Theorem 9.21(c) writes `x j = ψ(q j)` with `q j → x^∞`,
so the `C²` convergence of the metrics near `x^∞` gives the scalar curvature. -/
def LimitRowSmoothConvergenceAlongStatement : Prop :=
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
      ∃ ψ : ∀ k : ℕ, R.flow.SpaceTime → (Z (φ k)).M,
        -- (A) slice convergence in every chart whose slice lies in `ℛ*`
        (∀ (c : R.flow.RegularChart) (s : ℝ) (hs : s ∈ c.times) (hsw : s ∈ Ioo a 0),
          (∀ y : c.Carrier, limitRowWindowPoint Z φ R M a (c.times_subset hs) hsw
              (c.slice ⟨s, hs⟩ y) ∈
            smoothSet (limitRowWindowCorrespondence Z φ R C M a) (∅ ∩ Ioo a 0) hI hIn
              hcompat) →
          (Nonempty c.Carrier → c.dim = Module.finrank ℝ E) ∧
          ∃ L : SliceConvergence Z φ s (c.metric s),
            ∀ k y, L.chart k y = ψ k (c.toSpaceTime (y, ⟨s, hs⟩))) ∧
        -- (B) radius floor and mass capture on compact subsets of `ℛ*_s`
        (∀ (s : ℝ) (hs : s ∈ R.times) (hsw : s ∈ Ioo a 0)
          (K : Set (R.flow.Slice ⟨s, hs⟩)), IsCompact K →
          (∀ y ∈ K, limitRowWindowPoint Z φ R M a hs hsw y ∈
            smoothSet (limitRowWindowCorrespondence Z φ R C M a) (∅ ∩ Ioo a 0) hI hIn
              hcompat) →
          ∃ r₀ : ℝ, 0 < r₀ ∧
            (∀ᶠ k in atTop, ∀ y ∈ K, ENNReal.ofReal r₀ ≤
              curvatureRadius (Z (φ k)).S (ψ k ⟨⟨s, hs⟩, y⟩) ((Z (φ k)).T + s)) ∧
            ∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop,
              (R.conjugate.probability ⟨s, hs⟩ : Measure (R.flow.Slice ⟨s, hs⟩)) K ≤
                conjugateKernelMeasure (Z (φ k)).S.base.metric (Z (φ k)).K (Z (φ k)).T
                  (Z (φ k)).p ((Z (φ k)).T + s)
                  ((fun y => ψ k ⟨⟨s, hs⟩, y⟩) '' K) + ENNReal.ofReal ε) ∧
        -- (C) row-to-limit capture with scalar curvature
        (∀ (b₁ b₂ : ℝ), a < b₁ → -1 ≤ b₁ → b₂ < 0 → ∀ r₀ : ℝ, 0 < r₀ → ∀ δ : ℝ, 0 < δ →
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
                (x (ξ j))) atTop (𝓝 (metricScalarAt (c.metric s) z)))

/-! ## Consumer (1): the slice child of the slice engine -/

/-- **`LimitRowSmoothSetSliceStatement E` over the shared child**, clause (A). -/
theorem limitRowSmoothSetSlice_of_along
    (hA : LimitRowSmoothConvergenceAlongStatement.{u} E) :
    LimitRowSmoothSetSliceStatement.{u} E := by
  intro _ Y Z hlim φ R C hZ a M hlt hS hI hIn hcompat c s hs hsw hpts hne
  obtain ⟨ψ, h1, -, -⟩ := hA Y Z hlim φ R C hZ a M hlt hS hI hIn hcompat
  obtain ⟨hd, L, -⟩ := h1 c s hs hsw hpts
  exact ⟨hd hne, ⟨L⟩⟩

/-! ## Consumer (2): compact capture on the regular part -/

/-- **`RegularPartCompactCaptureStatement E n` over the shared child** (clause (B)) and
`ℛ ⊆ ℛ*` (`LimitRowRegularStarStatement E`), on the window `Ioo (-a - 1) 0`. -/
theorem regularPartCompactCapture_of_along {n : ℕ}
    (hA : LimitRowSmoothConvergenceAlongStatement.{u} E)
    (hstar : LimitRowRegularStarStatement.{u} E) :
    RegularPartCompactCaptureStatement.{u} E n := by
  intro _ _ Y X hlim φ R C hX a ha ht K hK hreg
  have hZ := isLimitRowSlabLimit_of_isBadRowSlabLimit hX
  obtain ⟨N, hN⟩ := IsLimitRowSlabLimit.exists_setting_restrict hlim hZ (-a - 1)
  obtain ⟨hlt, hS⟩ := hN N le_rfl
  have hsw : -a ∈ Ioo (-a - 1) 0 := ⟨by linarith, by linarith⟩
  have hI := hS.ordConnected_times
  have hIn := limitRowWindow_nontrivial (by linarith) hlt hS
  have hcompat := hS.regularPartsCompatible'
  obtain ⟨ψ, -, hB, -⟩ := hA Y (fun i => (X i).toLimitRow) hlim φ R C hZ (-a - 1) N hlt hS
    hI hIn hcompat
  have hstarK : ∀ y ∈ K, limitRowWindowPoint (fun i => (X i).toLimitRow) φ R N (-a - 1) ht hsw
      y ∈ smoothSet (limitRowWindowCorrespondence (fun i => (X i).toLimitRow) φ R C N (-a - 1))
        (∅ ∩ Ioo (-a - 1) 0) hI hIn hcompat := fun y hy =>
    hstar Y (fun i => (X i).toLimitRow) hlim φ R C hZ (-a - 1) N hS hI hIn hcompat
      (limitRowWindowPoint_mem_regularPart _ φ R hZ.2.1 N (-a - 1) ht hsw y (hreg y hy))
  obtain ⟨r₀, hr₀, hrad, hmass⟩ := hB (-a) ht hsw K hK hstarK
  refine ⟨r₀, hr₀, fun ε hε => ?_⟩
  filter_upwards [hrad, hmass ε hε] with k hk1 hk2
  rw [← sub_eq_add_neg] at hk2
  refine hk2.trans (add_le_add (measure_mono ?_) le_rfl)
  rintro _ ⟨y, hy, rfl⟩
  have h := hk1 y hy
  rw [← sub_eq_add_neg] at h
  exact h

/-! ## Consumer (3): row-to-limit capture with scalar curvature -/

/-- **`RegularScaleScalarCaptureStatement E n` over the shared child**, clause (C), on the
window `Ioo (-1) 0` with the relative times `τ j = t j - T`. -/
theorem regularScaleScalarCapture_of_along {n : ℕ}
    (hA : LimitRowSmoothConvergenceAlongStatement.{u} E) :
    RegularScaleScalarCaptureStatement.{u} E n := by
  intro _ _ Y X hlim φ R C hX θ hθ r₀ hr₀ δ hδ ξ₀ hξ₀ t x ht hx
  have hZ := isLimitRowSlabLimit_of_isBadRowSlabLimit hX
  obtain ⟨N, hN⟩ := IsLimitRowSlabLimit.exists_setting_restrict hlim hZ (-1)
  obtain ⟨hlt, hS⟩ := hN N le_rfl
  have hI := hS.ordConnected_times
  have hIn := limitRowWindow_nontrivial (by norm_num) hlt hS
  have hcompat := hS.regularPartsCompatible'
  obtain ⟨-, -, -, hC⟩ := hA Y (fun i => (X i).toLimitRow) hlim φ R C hZ (-1) N hlt hS
    hI hIn hcompat
  have hθ0 : 0 < θ := hθ.1
  have hθ1 : θ ≤ 1 / 4 := hθ.2
  have hTt (j : ℕ) : (X (φ (ξ₀ j))).T + (t j - (X (φ (ξ₀ j))).T) = t j := by ring
  obtain ⟨ξ, hξ, c, s, hs, hsI, z, -, hT⟩ := hC (-2 * θ) (-θ) (by linarith) (by linarith)
    (by linarith) r₀ hr₀ δ hδ ξ₀ hξ₀ (fun j => t j - (X (φ (ξ₀ j))).T) x
    (fun j => ⟨by linarith [(ht j).1], by linarith [(ht j).2]⟩)
    (fun j => by
      change ENNReal.ofReal r₀ ≤ curvatureRadius (X (φ (ξ₀ j))).S (x j)
        ((X (φ (ξ₀ j))).T + (t j - (X (φ (ξ₀ j))).T))
      rw [hTt]
      exact (hx j).1)
    (fun j => by
      change δ ≤ (X (φ (ξ₀ j))).K (X (φ (ξ₀ j))).p (X (φ (ξ₀ j))).T (x j)
        ((X (φ (ξ₀ j))).T + (t j - (X (φ (ξ₀ j))).T))
      rw [hTt]
      exact (hx j).2)
  refine ⟨ξ, hξ, c, s, hs, by linarith [hsI.2], z, ?_⟩
  refine hT.congr fun j => ?_
  change metricScalarAt ((X (φ (ξ₀ (ξ j)))).S.base.metric
      ((X (φ (ξ₀ (ξ j)))).T + (t (ξ j) - (X (φ (ξ₀ (ξ j)))).T))) (x (ξ j)) = _
  rw [hTt]

end RicciFlow.Bamler.Structure
