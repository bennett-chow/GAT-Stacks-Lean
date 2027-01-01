/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Box210
import RicciFlow.Bamler.Structure.Box210IntrinsicTail

/-! # Theorem 15.45 (a) in the setting of Subsection 2.3, closed over three children

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, Theorem `Thm_NN_in_limit` (a) (l.5251),
proof l.5276–5302, in the Subsection 2.3 setting by `Thm_more_general_F_limit` (l.666–671).

`Box210IntrinsicConvergenceStatement` (`Box210.lean`) is closed by
`box210IntrinsicConvergence_of_children` over three statement-only children:

* `Box210IntrinsicBoundsStatement` (**the uniform bounds**, `Prop_L_infty_HK_bound`,
  `Prop_int_ealphaf`, and l.5283–5291): one `B` with `f ≥ -B` and `∫ e^{f/2} dν ≤ B` for the
  limit and eventually for the rows.
* `Box210IntrinsicTightStatement` (**inner regularity at the null condition**): compact sets
  `G ⊆ R* ∩ R_s` exhaust `ν_{x;s}|_{R_s}` up to `ε`.
* `Box210IntrinsicGoodStatement` (**smooth convergence on compacts of `R*`**, Bamler II,
  Theorem 9.21 (f)): along a further subsequence of every subsequence, for every such compact
  `G`, row sets `G_k` with the masses off `G_k` eventually at most `ν(R_s ∖ G) + ε` and the
  integrals over `G_k` within `ε` of the one over `G`.

The proof (complete): the pointwise bound `|f| ≤ B + η⁻¹ + 4η e^{f/2}` controls the integrals
off `G` and `G_k` (`abs_integral_sub_setIntegral_le_of_exp_half`, in place of the source's
Cauchy–Schwarz), `tendsto_of_forall_approx` chooses `η` and `ε`, and
`tendsto_of_subseq_tendsto` gives convergence of the whole sequence from the subsequence form.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair Bamler.MetricFlow
open Bamler.MetricFlow.SmoothConvergence
open RicciFlow.Bamler.Entropy
open scoped Topology ENNReal NNReal
universe u

namespace RicciFlow.Bamler.Structure

section Integrand

variable {I : Set ℝ}

/-- **The measure of the entropy integral**: `ν_{x; 𝔱(x) - τ}` restricted to the regular slice
`R_{𝔱(x) - τ}`, as in `limitPointedNash`. -/
def nashBaseMeasure (F : MetricFlow.{u} I) (x : F.SpaceTime) (τ : ℝ)
    (h : 0 < τ ∧ (x.time : ℝ) - τ ∈ I) : Measure (F.Slice ⟨_, h.2⟩) :=
  (F.kernel ⟨_, h.2⟩ x.time (sub_le_self _ h.1.le) x.point).restrict (regularSlice F ⟨_, h.2⟩)

/-- `nashBaseMeasure` is finite: a restriction of a probability measure. -/
theorem nashBaseMeasure_isFiniteMeasure (F : MetricFlow.{u} I) (x : F.SpaceTime) (τ : ℝ)
    (h : 0 < τ ∧ (x.time : ℝ) - τ ∈ I) : IsFiniteMeasure (nashBaseMeasure F x τ h) := by
  unfold nashBaseMeasure
  infer_instance

/-- **The entropy integrand** `f_x = -log K(x; ·) - (n/2) log(4πτ)`, as in `limitPointedNash`. -/
def nashIntegrand (F : MetricFlow.{u} I) (n : ℕ) (x : F.SpaceTime) (τ : ℝ)
    (h : 0 < τ ∧ (x.time : ℝ) - τ ∈ I) : F.Slice ⟨_, h.2⟩ → ℝ :=
  fun y => -Real.log (F.regularPartHeatKernel x ⟨⟨_, h.2⟩, y⟩) -
    (n : ℝ) / 2 * Real.log (4 * Real.pi * τ)

/-- `limitPointedNash` is the integral of `nashIntegrand` against `nashBaseMeasure`. -/
theorem limitPointedNash_eq_nashBase (F : MetricFlow.{u} I) (n : ℕ) (x : F.SpaceTime)
    (τ : ℝ) (h : 0 < τ ∧ (x.time : ℝ) - τ ∈ I) :
    limitPointedNash F n x τ =
      (∫ y, nashIntegrand F n x τ h y ∂nashBaseMeasure F x τ h) - (n : ℝ) / 2 := by
  rw [limitPointedNash, dite_eq_left_of_eq_true (eq_true h)]
  rfl

/-- **The two source bounds against `ν` itself** with one constant `B`: `f_x ≥ -B` a.e. on
`R_s`, and `e^{f_x/2}` is integrable on `R_s` with `∫_{R_s} e^{f_x/2} dν_{x;s} ≤ B` (that is,
`∫ e^{-f/2} dg ≤ (4πτ)^{n/2} B`). A hypothesis shape, not a conclusion. -/
def NashBaseBounds (F : MetricFlow.{u} I) (n : ℕ) (x : F.SpaceTime) (τ : ℝ)
    (h : 0 < τ ∧ (x.time : ℝ) - τ ∈ I) (B : ℝ) : Prop :=
  (∀ᵐ y ∂nashBaseMeasure F x τ h, -B ≤ nashIntegrand F n x τ h y) ∧
    Integrable (fun y => Real.exp (nashIntegrand F n x τ h y / 2)) (nashBaseMeasure F x τ h) ∧
    ∫ y, Real.exp (nashIntegrand F n x τ h y / 2) ∂nashBaseMeasure F x τ h ≤ B

end Integrand

/-- **Child (uniform bounds)** (Bamler III, proof of `Thm_NN_in_limit` (a), l.5283–5291, and
(`eq_fxpinfty_bounds`)). In the hypotheses of `Box210IntrinsicConvergenceStatement`, there is one
`B ≥ 0` such that `NashBaseBounds` holds at `x'_∞` and, for large `k`, at `x'_k` whenever
`t'_k - τ` is a row time.

*Why true.* `Lem_conv_P_star` and `Prop_NN_variation_bound` with the noncollapsing (2.13) give
`𝒩_{x'_k,t'_k}(τ) ≥ -C`; then `Prop_L_infty_HK_bound` (Bamler I) gives `f_{x'_k} ≥ -C` on all of
`M_k` and `Prop_int_ealphaf` gives `∫ e^{-f/2} dg_{k, t'_k - τ} ≤ C`, while on the rows the regular
slice is all of `M_k` and `K` is the smooth positive kernel (`Box210RowNashStatement`). Through
the maps `ψ_k` of Bamler II, Theorem 9.21, these pass to `f_{x'_∞}` on `R*_{t'_∞ - τ}`, and
`R_s ∖ R*_s` is `ν`-null by the null hypothesis. -/
def Box210IntrinsicBoundsStatement : Prop :=
  ∀ {n : ℕ} [NeZero n] {Y₀ τ₀ : ℝ} {Tinf : ℝ≥0∞} (L : NoncollapsedRFLimit n Y₀ τ₀ Tinf)
    (hS : Setting (pairFamily L.toSmoothSeq Tinf L.limit) L.C ∅ (bamlerHn n))
    (hIn : ∀ o, (pairFamily L.toSmoothSeq Tinf L.limit o).times.Nontrivial)
    (t' : ∀ o : Option ℕ, (pairFamily L.toSmoothSeq Tinf L.limit o).times)
    (x' : ∀ o : Option ℕ, (pairFamily L.toSmoothSeq Tinf L.limit o).flow.Slice (t' o)),
    L.C.PointConvergesWithin t' x' ∅ →
    ∀ (τ : ℝ) (hτ : 0 < τ) (hbase : (t' none : ℝ) - τ ∈ L.limit.times),
      L.flow.kernel ⟨_, hbase⟩ (t' none) (sub_le_self _ hτ.le) (x' none)
          {y | (⟨⟨_, hbase⟩, y⟩ : L.flow.SpaceTime) ∉
            smoothSet L.C ∅ hS.ordConnected_times hIn hS.regularPartsCompatible'} = 0 →
      ∃ B : ℝ, 0 ≤ B ∧ NashBaseBounds L.flow n ⟨t' none, x' none⟩ τ ⟨hτ, hbase⟩ B ∧
        ∀ᶠ k in atTop, ∀ hk : 0 < τ ∧
            ((t' (some k) : ℝ) - τ ∈ (pairFamily L.toSmoothSeq Tinf L.limit (some k)).times),
          NashBaseBounds (pairFamily L.toSmoothSeq Tinf L.limit (some k)).flow n
            ⟨t' (some k), x' (some k)⟩ τ hk B

/-- **Child (inner regularity at the null condition).** If `s = 𝔱(x) - τ` is a limit time and
`ν_{x;s}(𝒮*_s) = 0`, then for every `ε > 0` some compact `G ⊆ R_s ∩ R*_s` has
`ν_{x;s}(R_s ∖ G) ≤ ε`.

*Why true.* `R_s ∖ R*_s ⊆ 𝒮*_s` is `ν`-null. `R*` below `sup I^∞` is open and contained in `R`
(Bamler II, Theorem 9.21, pinned as `domain_below_of_export`), so `R_s ∩ R*_s` is open in the
slice, and a finite Borel measure on the Polish slice is inner regular by compact sets. -/
def Box210IntrinsicTightStatement : Prop :=
  ∀ {n : ℕ} [NeZero n] {Y₀ τ₀ : ℝ} {Tinf : ℝ≥0∞} (L : NoncollapsedRFLimit n Y₀ τ₀ Tinf)
    (hS : Setting (pairFamily L.toSmoothSeq Tinf L.limit) L.C ∅ (bamlerHn n))
    (hIn : ∀ o, (pairFamily L.toSmoothSeq Tinf L.limit o).times.Nontrivial)
    (t : L.limit.times) (x : L.flow.Slice t) (τ : ℝ) (hτ : 0 < τ)
    (hbase : (t : ℝ) - τ ∈ L.limit.times),
    L.flow.kernel ⟨_, hbase⟩ t (sub_le_self _ hτ.le) x
        {y | (⟨⟨_, hbase⟩, y⟩ : L.flow.SpaceTime) ∉
          smoothSet L.C ∅ hS.ordConnected_times hIn hS.regularPartsCompatible'} = 0 →
    ∀ ε : ℝ, 0 < ε → ∃ G : Set (L.flow.Slice ⟨_, hbase⟩), IsCompact G ∧
      G ⊆ regularSlice L.flow ⟨_, hbase⟩ ∧
      (∀ y ∈ G, (⟨⟨_, hbase⟩, y⟩ : L.flow.SpaceTime) ∈
        smoothSet L.C ∅ hS.ordConnected_times hIn hS.regularPartsCompatible') ∧
      nashBaseMeasure L.flow ⟨t, x⟩ τ ⟨hτ, hbase⟩ Gᶜ ≤ ENNReal.ofReal ε

/-- **Child (smooth convergence on compacts of `R*`)** (Bamler III, l.5293–5302, with Bamler II,
Theorem 9.21 (f), pinned chartwise as `ConjugateTendsto` in `thm921_atlas_of_setting`). In the
hypotheses of `Box210IntrinsicConvergenceStatement`, along a further subsequence `σ ∘ ns` of
every subsequence `σ`: for every compact `G ⊆ R_s ∩ R*_s`, `s = t'_∞ - τ`, and every `ε > 0`,
for large `k` there is a measurable `G_k` in the `k`-th row slice with
`ν_k(R_k ∖ G_k) ≤ ν(R_s ∖ G) + ε` and `|∫_{G_k} f_{x'_k} dν_k - ∫_G f_{x'_∞} dν| ≤ ε`.

*Why true.* Take `G_k = ψ_k(G)` through the chart members covering `G` (finitely many, by
compactness and local finiteness). Since `x'_k → x'_∞` within `𝔉`, the conjugate heat kernels
`ν_{x'_k}` converge within `𝔉`, so by Theorem 9.21 (f) their densities, and the metrics, converge
smoothly on a neighbourhood of `G`; hence `ν_k(G_k) → ν(G)` and the integrals of `f e^{-f}`
converge. On the rows `ν_k(R_k) = 1`, and `ν(R_s) = 1` by the null hypothesis since
`R*_s ⊆ R_s`, so `ν_k(R_k ∖ G_k) = 1 - ν_k(G_k) → 1 - ν(G) = ν(R_s ∖ G)`. -/
def Box210IntrinsicGoodStatement : Prop :=
  ∀ {n : ℕ} [NeZero n] {Y₀ τ₀ : ℝ} {Tinf : ℝ≥0∞} (L : NoncollapsedRFLimit n Y₀ τ₀ Tinf)
    (hS : Setting (pairFamily L.toSmoothSeq Tinf L.limit) L.C ∅ (bamlerHn n))
    (hIn : ∀ o, (pairFamily L.toSmoothSeq Tinf L.limit o).times.Nontrivial)
    (t' : ∀ o : Option ℕ, (pairFamily L.toSmoothSeq Tinf L.limit o).times)
    (x' : ∀ o : Option ℕ, (pairFamily L.toSmoothSeq Tinf L.limit o).flow.Slice (t' o)),
    L.C.PointConvergesWithin t' x' ∅ →
    ∀ (τ : ℝ) (hτ : 0 < τ) (hbase : (t' none : ℝ) - τ ∈ L.limit.times),
      L.flow.kernel ⟨_, hbase⟩ (t' none) (sub_le_self _ hτ.le) (x' none)
          {y | (⟨⟨_, hbase⟩, y⟩ : L.flow.SpaceTime) ∉
            smoothSet L.C ∅ hS.ordConnected_times hIn hS.regularPartsCompatible'} = 0 →
      ∀ σ : ℕ → ℕ, StrictMono σ → ∃ ns : ℕ → ℕ, StrictMono ns ∧
        ∀ G : Set (L.flow.Slice ⟨_, hbase⟩), IsCompact G →
          G ⊆ regularSlice L.flow ⟨_, hbase⟩ →
          (∀ y ∈ G, (⟨⟨_, hbase⟩, y⟩ : L.flow.SpaceTime) ∈
            smoothSet L.C ∅ hS.ordConnected_times hIn hS.regularPartsCompatible') →
          ∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop, ∀ hk : 0 < τ ∧ ((t' (some (σ (ns k))) : ℝ) - τ ∈
              (pairFamily L.toSmoothSeq Tinf L.limit (some (σ (ns k)))).times),
            ∃ Gk : Set ((pairFamily L.toSmoothSeq Tinf L.limit (some (σ (ns k)))).flow.Slice
                ⟨_, hk.2⟩),
              MeasurableSet Gk ∧
              nashBaseMeasure (pairFamily L.toSmoothSeq Tinf L.limit (some (σ (ns k)))).flow
                  ⟨t' (some (σ (ns k))), x' (some (σ (ns k)))⟩ τ hk Gkᶜ ≤
                nashBaseMeasure L.flow ⟨t' none, x' none⟩ τ ⟨hτ, hbase⟩ Gᶜ +
                  ENNReal.ofReal ε ∧
              |(∫ y in Gk, nashIntegrand
                    (pairFamily L.toSmoothSeq Tinf L.limit (some (σ (ns k)))).flow n
                    ⟨t' (some (σ (ns k))), x' (some (σ (ns k)))⟩ τ hk y
                  ∂nashBaseMeasure (pairFamily L.toSmoothSeq Tinf L.limit (some (σ (ns k)))).flow
                    ⟨t' (some (σ (ns k))), x' (some (σ (ns k)))⟩ τ hk) -
                ∫ y in G, nashIntegrand L.flow n ⟨t' none, x' none⟩ τ ⟨hτ, hbase⟩ y
                  ∂nashBaseMeasure L.flow ⟨t' none, x' none⟩ τ ⟨hτ, hbase⟩| ≤ ε

/-- **Theorem 15.45 (a) in the Subsection 2.3 setting, closed over its three children.** -/
theorem box210IntrinsicConvergence_of_children (hbd : Box210IntrinsicBoundsStatement)
    (htight : Box210IntrinsicTightStatement) (hgood : Box210IntrinsicGoodStatement) :
    Box210IntrinsicConvergenceStatement := by
  intro n _ Y₀ τ₀ Tinf L hS hIn t' x' hconv τ hτ hbase hnull
  obtain ⟨B, hB0, ⟨hl1, hl2, hl3⟩, hrow⟩ := hbd L hS hIn t' x' hconv τ hτ hbase hnull
  have hTt : Tendsto (fun k => ((t' (some k) : ℝ))) atTop (𝓝 (t' none : ℝ)) :=
    ((Correspondence.pointConvergesWithin_iff _ _ _ _).1 hconv).1
  have hev := eventually_sub_sq_mem_times hS (fun o => ⟨t' o, x' o⟩) hbase hTt hτ.le
  refine tendsto_of_subseq_tendsto fun ns hns => ?_
  obtain ⟨φ, -, hnsφ⟩ := strictMono_subseq_of_tendsto_atTop hns
  obtain ⟨ms, hms, hG⟩ := hgood L hS hIn t' x' hconv τ hτ hbase hnull (ns ∘ φ) hnsφ
  refine ⟨φ ∘ ms, ?_⟩
  have hsub : Tendsto (fun k => (ns ∘ φ) (ms k)) atTop atTop :=
    hnsφ.tendsto_atTop.comp hms.tendsto_atTop
  refine tendsto_of_forall_approx hB0 fun η hη ε hε => ?_
  obtain ⟨G, hGc, hGR, hGs, hGm⟩ := htight L hS hIn (t' none) (x' none) τ hτ hbase hnull ε hε
  filter_upwards [hsub.eventually hrow, hsub.eventually hev, hG G hGc hGR hGs ε hε]
    with k hkb hke hkg
  have hk : 0 < τ ∧ ((t' (some ((ns ∘ φ) (ms k))) : ℝ) - τ ∈
      (pairFamily L.toSmoothSeq Tinf L.limit (some ((ns ∘ φ) (ms k)))).times) := ⟨hτ, hke.1⟩
  obtain ⟨Gk, hGkm, hGkμ, hGkI⟩ := hkg hk
  obtain ⟨hr1, hr2, hr3⟩ := hkb hk
  change |limitPointedNash (pairFamily L.toSmoothSeq Tinf L.limit (some ((ns ∘ φ) (ms k)))).flow
      n ⟨t' (some ((ns ∘ φ) (ms k))), x' (some ((ns ∘ φ) (ms k)))⟩ τ -
    limitPointedNash L.flow n ⟨t' none, x' none⟩ τ| ≤ _
  rw [limitPointedNash_eq_nashBase _ _ _ _ hk,
    limitPointedNash_eq_nashBase _ _ _ _ ⟨hτ, hbase⟩]
  have := nashBaseMeasure_isFiniteMeasure L.flow ⟨t' none, x' none⟩ τ ⟨hτ, hbase⟩
  have := nashBaseMeasure_isFiniteMeasure
    (pairFamily L.toSmoothSeq Tinf L.limit (some ((ns ∘ φ) (ms k)))).flow
    ⟨t' (some ((ns ∘ φ) (ms k))), x' (some ((ns ∘ φ) (ms k)))⟩ τ hk
  have e1 := abs_integral_sub_setIntegral_le_of_exp_half hB0 hη hr1 hr2 hr3 hGkm
  have e2 := abs_integral_sub_setIntegral_le_of_exp_half hB0 hη hl1 hl2 hl3
    hGc.isClosed.measurableSet
  have m1 : (nashBaseMeasure L.flow ⟨t' none, x' none⟩ τ ⟨hτ, hbase⟩).real Gᶜ ≤ ε :=
    ENNReal.toReal_le_of_le_ofReal hε.le hGm
  have m2 : (nashBaseMeasure (pairFamily L.toSmoothSeq Tinf L.limit
      (some ((ns ∘ φ) (ms k)))).flow ⟨t' (some ((ns ∘ φ) (ms k))),
        x' (some ((ns ∘ φ) (ms k)))⟩ τ hk).real Gkᶜ ≤ 2 * ε := by
    refine ENNReal.toReal_le_of_le_ofReal (by positivity) (hGkμ.trans ?_)
    rw [two_mul, ENNReal.ofReal_add hε.le hε.le]
    gcongr
  have hBη : 0 ≤ B + η⁻¹ := by positivity
  have p1 := mul_le_mul_of_nonneg_left m1 hBη
  have p2 := mul_le_mul_of_nonneg_left m2 hBη
  rw [abs_le] at e1 e2 hGkI ⊢
  constructor <;> nlinarith [e1.1, e1.2, e2.1, e2.2, hGkI.1, hGkI.2]

end RicciFlow.Bamler.Structure
