/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Box210Intrinsic
import RicciFlow.Bamler.Structure.Box210BoundsSmooth

/-! # The uniform bounds of Theorem 15.45 (a) in the setting of Subsection 2.3, over children

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Thm_NN_in_limit` (a),
l.5283–5291 (`eq_fxpinfty_bounds`), in the Subsection 2.3 setting by `Thm_more_general_F_limit`
(l.666–671); Bamler I, arXiv:2008.07093v3, Theorem 7.1 and `Lem_lower_scal`.

`box210IntrinsicBounds_of_children` proves `Box210IntrinsicBoundsStatement` (`Box210Intrinsic.lean`)
over three statement-only children:

* `Box210BoundsRowFloorStatement` (**the uniform Nash floor**, `Lem_conv_P_star`,
  `Prop_NN_variation_bound` and (2.13)): `𝒩_{x'_k, t'_k}(τ) ≥ -Y` for large `k`.
* `Box210BoundsRowIdentStatement` (**the rows' integrand**): on a row pair, the smooth bounds
  `f ≥ -B` on `M_k` and `∫ e^{f/2} dν ≤ B`, `f` the smooth `kernelPotential` of `(g_k, K_k)`,
  give `NashBaseBounds` for the intrinsic integrand. Proved: `box210BoundsRowIdent`
  (`Box210BoundsIdent.lean`), which also gives `box210IntrinsicBounds_of_floor_limit`.
* `Box210BoundsLimitStatement` (**passage to the limit**, Bamler II, Theorem 9.21): rows with
  `NashBaseBounds` at one `B` for large `k` give `NashBaseBounds` at `x'_∞` with the same `B`.

The proved glue: a limit time `a < t'_∞ - τ` is eventually a row time with
`a + c ≤ t'_k - τ`, `c = (t'_∞ - τ - a)/2`; `kernelPotential_bounds_of_nashFloor`
(`Box210BoundsSmooth.lean`: `Prop_L_infty_HK_bound`, `Prop_int_ealphaf`, `Lem_lower_scal`) turns
the floor into the two smooth bounds with constants depending only on `n`, `c`, `τ` and `Y`.
No subsequence is taken.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair Bamler.MetricFlow
open Bamler.MetricFlow.SmoothConvergence
open RicciFlow.Bamler.Entropy RicciFlow.Analysis.Heat.Evolving
open RicciFlow.Bamler.HeatKernelBootstrap
open RicciFlow.Analysis.Heat.SmoothKernel (borelOf)
open scoped Topology ENNReal NNReal

namespace RicciFlow.Bamler.Structure

attribute [local instance] borelOf

/-- **Child (the uniform Nash floor at the row points)** (Bamler III, `Lem_conv_P_star`, l.4476,
with `Prop_NN_variation_bound` and the noncollapsing (2.13), l.660–662; Bamler I,
Corollary 5.11). If `x'_k → x'_∞` within `𝔉`, `τ > 0` and `t'_∞ - τ` is a limit time, then for
some `Y` the smooth entropies `𝒩_{x'_k, t'_k}(τ)` of `(g_k, K_k)` are `≥ -Y` for large `k`.

*Why true.* By the source remark l.663–665 there are points `(y_k, t''_k)` of the `k`-th row,
`t''_k` close to `0`, with `d_{W_1}(δ_{y_k}, μ_{k, t''_k})` small and
`𝒩_{y_k, t''_k}(τ₀ + |t''_k|) ≥ -Y₀ - 1`. The conjugate flows `μ_k` converge within `𝔉`, so by
`Lem_conv_P_star` (as in `exists_eventually_wassersteinOnePrimal_conjugate_kernel_lt`)
`d_{W_1}(μ_{k,s}, ν_{x'_k; s}) < A₀` at a fixed earlier limit time `s`, uniformly in `k`; hence
`x'_k ∈ P*(y_k; A₀ + 1, ·)` and `Prop_NN_variation_bound` (Bamler I, Corollary 5.11, with the
waiting-time and scale variation of Theorem 5.9 under the scalar bound `R ≥ -n/(2(t + T_k))`)
gives one floor at the fixed scale `τ`, the past room `t'_k - τ + T_k` being bounded below. -/
def Box210BoundsRowFloorStatement : Prop :=
  ∀ {n : ℕ} [NeZero n] {Y₀ τ₀ : ℝ} {Tinf : ℝ≥0∞} (L : NoncollapsedRFLimit n Y₀ τ₀ Tinf)
    (t' : ∀ o : Option ℕ, (pairFamily L.toSmoothSeq Tinf L.limit o).times)
    (x' : ∀ o : Option ℕ, (pairFamily L.toSmoothSeq Tinf L.limit o).flow.Slice (t' o)),
    L.C.PointConvergesWithin t' x' ∅ →
    ∀ τ : ℝ, 0 < τ → (t' none : ℝ) - τ ∈ L.limit.times →
      ∃ Y : ℝ, ∀ᶠ k in atTop,
        -Y ≤ pointedNashEntropy (L.g k) (L.K k) ((t' (some k) : ℝ) - τ) (t' (some k))
          (x' (some k)).val

/-- **Child (the rows' integrand is the smooth Nash potential)** (Bamler III, Subsection 15.1,
l.4531–4539). For a point `z` of the `k`-th row pair and `τ > 0` with `𝔱(z) - τ` a row time:
if the smooth potential `f = kernelPotential` of `(g_k, K_k)` at `(z, 𝔱(z))` and `𝔱(z) - τ`
satisfies `f ≥ -B` on `M_k` and `∫ e^{f/2} dν_{z; 𝔱(z) - τ} ≤ B`, then `NashBaseBounds` holds
for the intrinsic integrand of the row pair with the same `B`.

*Why true.* As in `box210RowNash` (`NashSupportRowIdentityBox210.lean`): since `(-T_k, 0)` has
no greatest element, the support pair's slice at `s = 𝔱(z) - τ` is all of `M_k`, every point
of it is regular (the identity chart of `(M_k, g_k)`), so `R_s` is the whole slice; the kernel
`ν_{z;s}` is `K_k(z, 𝔱(z); ·, s) dg_s` (`metricFlowOfRicciFlowOn_kernel`), and by uniqueness of
continuous densities the intrinsic `K(z; ·)` is `K_k(z, 𝔱(z); ·, s)`. So the intrinsic integrand
is `f` and `ν|_{R_s}` is the conjugate kernel measure, transported along `Subtype.val`;
`e^{f/2}` is continuous on the compact `M_k`, hence integrable. -/
def Box210BoundsRowIdentStatement : Prop :=
  ∀ {n : ℕ} [NeZero n] {Y₀ τ₀ : ℝ} {Tinf : ℝ≥0∞} (L : NoncollapsedRFLimit n Y₀ τ₀ Tinf) (k : ℕ)
    (z : (pairFamily L.toSmoothSeq Tinf L.limit (some k)).flow.SpaceTime) (τ : ℝ)
    (hk : 0 < τ ∧ (z.time : ℝ) - τ ∈ (pairFamily L.toSmoothSeq Tinf L.limit (some k)).times)
    (B : ℝ),
    (∀ y, -B ≤ kernelPotential (L.g k) (L.K k) ((z.time : ℝ) - τ) z.time z.point.val y) →
    ∫ y, Real.exp (kernelPotential (L.g k) (L.K k) ((z.time : ℝ) - τ) z.time z.point.val y / 2)
        ∂conjugateKernelMeasure (L.g k) (L.K k) z.time z.point.val ((z.time : ℝ) - τ) ≤ B →
    NashBaseBounds (pairFamily L.toSmoothSeq Tinf L.limit (some k)).flow n z τ hk B

/-- **Child (passage of the bounds to the limit)** (Bamler III, l.5285–5291, through Bamler II,
Theorem 9.21). In the hypotheses of `Box210IntrinsicBoundsStatement`, if for large `k` the rows
satisfy `NashBaseBounds` at `x'_k` with one `B ≥ 0` whenever `t'_k - τ` is a row time, then
`NashBaseBounds` holds at `x'_∞` with the same `B`.

*Why true.* On a row the kernel is continuous and positive, so the a.e. floor `f_k ≥ -B` holds
everywhere. Since `x'_k → x'_∞` within `𝔉`, the kernels `K(x'_k; ·)` converge smoothly to
`K(x'_∞; ·)` on `R*_s` through the maps `ψ_k` of Theorem 9.21, so `f_∞ ≥ -B` on `R*_s`, and
`R_s ∖ R*_s` is `ν`-null by the null hypothesis. With `e^{f/2} dν = (4πτ)^{-n/2} e^{-f/2} dg`,
Fatou on compact subsets `G` of `R*_s ∩ R_s` gives `∫_G e^{f_∞/2} dν ≤ liminf_k ∫ e^{f_k/2} dν_k
≤ B`, and inner regularity gives the bound on `R_s`; the integrand is measurable on `R_s`, where
`K(x'_∞; ·)` is continuous, and nonnegative, so it is integrable. -/
def Box210BoundsLimitStatement : Prop :=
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
      ∀ B : ℝ, 0 ≤ B →
        (∀ᶠ k in atTop, ∀ hk : 0 < τ ∧
            ((t' (some k) : ℝ) - τ ∈ (pairFamily L.toSmoothSeq Tinf L.limit (some k)).times),
          NashBaseBounds (pairFamily L.toSmoothSeq Tinf L.limit (some k)).flow n
            ⟨t' (some k), x' (some k)⟩ τ hk B) →
        NashBaseBounds L.flow n ⟨t' none, x' none⟩ τ ⟨hτ, hbase⟩ B

/-- **The uniform bounds of Theorem 15.45 (a), closed over the floor, the rows' integrand and
the passage to the limit.** -/
theorem box210IntrinsicBounds_of_children (hfloor : Box210BoundsRowFloorStatement)
    (hid : Box210BoundsRowIdentStatement) (hlim : Box210BoundsLimitStatement) :
    Box210IntrinsicBoundsStatement := by
  intro n _ Y₀ τ₀ Tinf L hS hIn t' x' hconv τ hτ hbase hnull
  obtain ⟨Y, hY⟩ := hfloor L t' x' hconv τ hτ hbase
  obtain ⟨a, ha, has⟩ := hS.leftOpen none _ (L.limit.subset hbase)
  set c : ℝ := ((t' none : ℝ) - τ - a) / 2 with hcdef
  have hc : 0 < c := by rw [hcdef]; linarith
  have hTt : Tendsto (fun k => ((t' (some k) : ℝ))) atTop (𝓝 (t' none : ℝ)) :=
    ((Correspondence.pointConvergesWithin_iff _ _ _ _).1 hconv).1
  have haa : Icc a a ⊆ (none : Option ℕ).elim (limitTimes Tinf)
      (fun i => limitTimes (L.toSmoothSeq.T i)) := by
    intro y hy
    rw [le_antisymm hy.2 hy.1]
    exact ha
  have hev_a : ∀ᶠ k in atTop, a ∈ limitTimes (L.toSmoothSeq.T k) :=
    (hS.converges a a haa).2.1.mono fun _ hk => hk.1 (left_mem_Icc.2 le_rfl)
  have hev_room : ∀ᶠ k in atTop, a + c ≤ (t' (some k) : ℝ) - τ := by
    have hlt : a + c < (t' none : ℝ) - τ := by rw [hcdef]; linarith
    filter_upwards [(hTt.sub_const τ).eventually (lt_mem_nhds hlt)] with k hk
    exact hk.le
  set nn : ℝ := (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) : ℝ) with hnn
  set B1 : ℝ := Real.log (kernelBound (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)))
      (nn / (2 * c) * τ)) + Y + nn / 2 * Real.log (4 * Real.pi) with hB1
  set B2 : ℝ := Real.exp ((nn + τ * (nn / (2 * c))) * (1 / 2)) with hB2
  set B : ℝ := max (max B1 B2) 0 with hB
  have hB0 : 0 ≤ B := le_max_right _ _
  have hB1B : B1 ≤ B := (le_max_left _ _).trans (le_max_left _ _)
  have hB2B : B2 ≤ B := (le_max_right _ _).trans (le_max_left _ _)
  have hrow : ∀ᶠ k in atTop, ∀ hk : 0 < τ ∧
      ((t' (some k) : ℝ) - τ ∈ (pairFamily L.toSmoothSeq Tinf L.limit (some k)).times),
      NashBaseBounds (pairFamily L.toSmoothSeq Tinf L.limit (some k)).flow n
        ⟨t' (some k), x' (some k)⟩ τ hk B := by
    filter_upwards [hY, hev_a, hev_room] with k hYk hak hroom
    intro hk
    have htk : ((t' (some k) : ℝ)) ∈ limitTimes (L.toSmoothSeq.T k) :=
      (pairFamily L.toSmoothSeq Tinf L.limit (some k)).subset (t' (some k)).2
    have hwin : Icc a (t' (some k) : ℝ) ⊆ limitTimes (L.toSmoothSeq.T k) := fun r hr =>
      (limitTimes_ordConnected _).out hak htk hr
    obtain ⟨h1, h2⟩ := kernelPotential_bounds_of_nashFloor (L.toSmoothSeq.isRicciFlowOn k)
      (L.toSmoothSeq.isKernel k) hc hroom (sub_lt_self _ hτ) hwin (x' (some k)).val hYk
    simp only [sub_sub_cancel] at h1 h2
    refine hid L k ⟨t' (some k), x' (some k)⟩ τ hk B (fun y => ?_) (h2.trans hB2B)
    exact (neg_le_neg hB1B).trans (h1 y)
  exact ⟨B, hB0, hlim L hS hIn t' x' hconv τ hτ hbase hnull B hB0 hrow, hrow⟩

end RicciFlow.Bamler.Structure
