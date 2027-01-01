/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Thm1528LengthLipschitzSplit
import RicciFlow.Bamler.MetricFlow.Lipschitz

/-! # Theorem 15.28(c) at `Δ ≥ 4`: the heat-difference bound (A), split

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of Theorem 15.28(c), l.5019–5084.
The node is child (A) `Thm1528HeatDifferenceBoundStatement` (`Thm1528LengthLipschitzSplit.lean`):
for `t < s < 0` the heat flow of `ū := f χ_{ℛ_t}` is `1`-Lipschitz on `X_s`.

## Route (source)

* **(A-claim)** `Thm1528HeatDifferenceClaimStatement`: the Claim of l.5034–5078 along a cutoff
  sequence. There are bounded Borel functions `v_k` on `X_t` (`v_k = u_k η_{r_k}`: a smooth
  bounded-support approximation `u_k` of `f`, l.5023–5027, times the cutoff `η_{r_k}` of
  Lemma 15.27(b), `r_k → 0`) with `v_k → ū` `ν_{y;t}`-almost everywhere for every `y ∈ X_σ`,
  `t < σ < 0`, and, for almost every `σ ∈ (t, 0)` (the times of time-wise convergence) and all
  `y', y'' ∈ X_σ`, `∫ v_k dν_{y';t} - ∫ v_k dν_{y'';t} ≤ c_k d_σ(y', y'')` with `c_k → 1`.
* **`r → 0`** (l.5080–5084, proved here): dominated convergence gives the bound
  `∫ ū dν_{y';t} - ∫ ū dν_{y'';t} ≤ d_σ(y', y'')` at almost every `σ`.
* **a.e. `σ` ⇒ every `s`** (proved here): for `t < s < 0` pick an admissible `σ ∈ (t, s)`; the
  function `g := ∫ ū dν_{·;t}` is bounded and `1`-Lipschitz on `X_σ`, by reproduction
  `∫ ū dν_{y;t} = ∫ g dν_{y;σ}` for `y ∈ X_s`, and the heat flow preserves Lipschitz constants
  (`MetricFlow.lipschitzWith_heat`, the `W₁` monotonicity).
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open RicciFlow.Analysis.Heat.Evolving DifferentialGeometry.PDE.RicciFlow
open MeasureTheory.ProbabilityMeasure ProbabilityTheory
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

variable (E) in
/-- **Child (A-claim): the Claim along a cutoff sequence** (Bamler III l.5021–5078; about
400–700 lines, to be split further). In the setting of (A): for `t < 0` and `f` bounded by `K`
and `d_{g_t}`-`1`-Lipschitz on `ℛ_t`, there are Borel functions `v_k` on `X_t`, uniformly
bounded, with `v_k → f χ_{ℛ_t}` almost everywhere for every backward kernel `ν_{y;t}`,
`y ∈ X_σ`, `t < σ < 0`, such that for almost every `σ ∈ (t, 0)` and all `y', y'' ∈ X_σ`
there are `c_k → 1` with `∫ v_k dν_{y';t} - ∫ v_k dν_{y'';t} ≤ c_k d_σ(y', y'')`.

*Why true (source):* `v_k := u_k η_{r_k}` on `ℛ_t`, `0` off it, where `u_k` is a smooth
`L_k`-Lipschitz approximation of `f` with bounded support (`L_k → 1`, l.5023–5027) and `η_r`
is the cutoff of Lemma 15.27(b), so `∫ (|∇v_k| - 1)₊ ≤ C(u_k) r_k^{.5}` (l.5031, `Δ ≥ 4`);
choose `r_k` with `C(u_k) r_k^{.5} ≤ 1/k`. Convergence: `η_r → 1` on `{r̃ > 0} ⊇ ℛ*_t` and
`ν_{y;t}(X_t \ ℛ*_t) = 0` (Theorem 15.28(b)). Bound: at a time `σ` of time-wise convergence,
transplant `v_k` to the rows by `ψ_i`, solve the heat equation, use `□|∇u*| ≤ 0` and the
Bamler I Gaussian kernel bound along a minimizing time-`σ` geodesic between the row points
`y'_i → y'`, `y''_i → y''`, and let `i → ∞`: `c_k = L_k + C(σ, y', y'')/k`.
Further split along the source: (i) cutoff family and its gradient excess bound (Lem 15.27(b),
`Thm1528DimensionBound` Minkowski content); (ii) row transplant `v_{k,i}` and its excess
bound; (iii) row gradient bound `|∇u*| - 1 ≤ C r^{.5}` along the geodesic; (iv) row-to-limit
passage of `∫ v_{k,i} dν_{y'_i;t}` at a time-wise time. -/
def Thm1528HeatDifferenceClaimStatement (n Δ : ℕ) : Prop :=
  Thm1528NullSliceEveryStatement.{u} E n Δ →
  ∀ [NeZero (Module.finrank ℝ E)], Module.finrank ℝ E = n →
  CanonicalSplittingRegularity.{u} n Δ → 4 ≤ Δ →
  ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y), Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      IsLimitRowSlabLimit Z φ R C → ∀ (a : ℝ) (M : ℕ),
      (∀ j, (Z (φ (j + M))).shiftStart < a) →
      Setting (limitRowWindow Z φ R M a) (limitRowWindowCorrespondence Z φ R C M a)
        (∅ ∩ Ioo a 0) (bamlerHn (Module.finrank ℝ E)) →
      ∀ (hI : R.times.OrdConnected) (hIn : R.times.Nontrivial)
        (hc : ∀ ψ χ : R.flow.RegularChart, ψ.toRegularPartChart.Compatible χ.toRegularPartChart)
        (t : R.times), (t : ℝ) < 0 → ∀ (f : R.flow.Slice t → ℝ) (K : ℝ),
        (∀ p : R.flow.Slice t, (⟨t, p⟩ : R.flow.SpaceTime) ∈ R.flow.regularPart → |f p| ≤ K) →
        (∀ (p q : R.flow.Slice t) (hp : (⟨t, p⟩ : R.flow.SpaceTime) ∈ R.flow.regularPart)
          (hq : (⟨t, q⟩ : R.flow.SpaceTime) ∈ R.flow.regularPart),
          ENNReal.ofReal (f p - f q) ≤
            (R.flow.regularPartSpacetime hI hIn hc).sliceEDist (t : ℝ) ⟨⟨t, p⟩, hp⟩ ⟨⟨t, q⟩, hq⟩) →
        ∃ v : ℕ → R.flow.Slice t → ℝ, (∀ k, Measurable (v k)) ∧
          (∃ B : ℝ, ∀ k z, |v k z| ≤ B) ∧
          (∀ (σ : R.times) (htσ : t < σ), (σ : ℝ) < 0 → ∀ y : R.flow.Slice σ,
            ∀ᵐ z ∂(R.flow.kernel t σ htσ.le y),
              Tendsto (fun k => v k z) atTop (𝓝 (thm1528RegularSliceIndicator R.flow t f z))) ∧
          ∀ᵐ σ : ℝ ∂(volume.restrict (Ioo (t : ℝ) 0)), ∀ (hσ : σ ∈ R.times)
            (htσ : t < (⟨σ, hσ⟩ : R.times)) (y' y'' : R.flow.Slice ⟨σ, hσ⟩),
            ∃ c : ℕ → ℝ, Tendsto c atTop (𝓝 1) ∧ ∀ k,
              (∫ z, v k z ∂(R.flow.kernel t ⟨σ, hσ⟩ htσ.le y')) -
                ∫ z, v k z ∂(R.flow.kernel t ⟨σ, hσ⟩ htσ.le y'') ≤ c k * dist y' y''

/-- Passing to the limit in `a_k - b_k ≤ c_k d` with `c_k → 1`. -/
theorem sub_le_of_tendsto_mul_bound {a b c : ℕ → ℝ} {A B d : ℝ}
    (ha : Tendsto a atTop (𝓝 A)) (hb : Tendsto b atTop (𝓝 B)) (hc : Tendsto c atTop (𝓝 1))
    (h : ∀ k, a k - b k ≤ c k * d) : A - B ≤ d := by
  have := le_of_tendsto_of_tendsto' (ha.sub hb) (hc.mul_const d) h
  simpa using this

/-- **Child (A) over (A-claim):** dominated convergence (`r → 0`) at almost every time, then
every time by reproduction and preservation of Lipschitz constants under the heat flow. -/
theorem thm1528HeatDifferenceBound_of_claim {n Δ : ℕ}
    (hA : Thm1528HeatDifferenceClaimStatement.{u} E n Δ) :
    Thm1528HeatDifferenceBoundStatement.{u} E n Δ := by
  intro hnull _ hn hΔ h4 Y Z hlim φ R C hZ a M hlt hS hI hIn hc t ht f K hfK hf s hts hs0 y' y''
  obtain ⟨v, hvm, ⟨B, hvB⟩, hconv, hae⟩ :=
    hA hnull hn hΔ h4 Y Z hlim φ R C hZ a M hlt hS hI hIn hc t ht f K hfK hf
  set F := thm1528RegularSliceIndicator R.flow t f with hFdef
  -- integrability of `ū` and convergence of the integrals at every time `σ ∈ (t, 0)`
  have hint : ∀ (σ : R.times) (htσ : t < σ), (σ : ℝ) < 0 → ∀ y : R.flow.Slice σ,
      Integrable F (R.flow.kernel t σ htσ.le y) ∧
      (∀ᵐ z ∂(R.flow.kernel t σ htσ.le y), ‖F z‖ ≤ B) ∧
      Tendsto (fun k => ∫ z, v k z ∂(R.flow.kernel t σ htσ.le y)) atTop
        (𝓝 (∫ z, F z ∂(R.flow.kernel t σ htσ.le y))) := by
    intro σ htσ hσ0 y
    have hl := hconv σ htσ hσ0 y
    have hm : AEStronglyMeasurable F (R.flow.kernel t σ htσ.le y) :=
      aestronglyMeasurable_of_tendsto_ae atTop (fun k => (hvm k).aestronglyMeasurable) hl
    have hFB : ∀ᵐ z ∂(R.flow.kernel t σ htσ.le y), ‖F z‖ ≤ B := by
      filter_upwards [hl] with z hz
      rw [Real.norm_eq_abs]
      exact le_of_tendsto' hz.abs (fun k => hvB k z)
    refine ⟨(integrable_const B).mono' hm hFB, hFB, ?_⟩
    exact tendsto_integral_of_dominated_convergence (fun _ => B)
      (fun k => (hvm k).aestronglyMeasurable) (integrable_const B)
      (fun k => Eventually.of_forall fun z => by rw [Real.norm_eq_abs]; exact hvB k z) hl
  -- an admissible time `σ ∈ (t, s)`
  have hts' : (t : ℝ) < s := hts
  have hae' := ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_right hs0.le) hae
  have hne : volume (Ioo (t : ℝ) s) ≠ 0 := by
    rw [Real.volume_Ioo]
    exact (ENNReal.ofReal_pos.2 (sub_pos.2 hts')).ne'
  obtain ⟨σ, hσmem, hσP⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hne hae'
  have hσR : σ ∈ R.times := hI.out t.2 s.2 ⟨hσmem.1.le, hσmem.2.le⟩
  set r : R.times := ⟨σ, hσR⟩ with hrdef
  have htr : t < r := hσmem.1
  have hrs : r ≤ s := hσmem.2.le
  have hr0 : (r : ℝ) < 0 := hσmem.2.trans hs0
  have hP := hσP hσR htr
  -- the heat flow `g` of `ū` at time `σ` is bounded and `1`-Lipschitz
  let g : R.flow.Slice r → ℝ := fun z => ∫ w, F w ∂(R.flow.kernel t r htr.le z)
  have hkey : ∀ z₁ z₂ : R.flow.Slice r, g z₁ - g z₂ ≤ dist z₁ z₂ := by
    intro z₁ z₂
    obtain ⟨c, hc1, hck⟩ := hP z₁ z₂
    exact sub_le_of_tendsto_mul_bound (hint r htr hr0 z₁).2.2 (hint r htr hr0 z₂).2.2 hc1 hck
  have hgL : LipschitzWith 1 g := by
    refine LipschitzWith.of_dist_le_mul fun z₁ z₂ => ?_
    rw [Real.dist_eq, NNReal.coe_one, one_mul, abs_le]
    constructor
    · have := hkey z₂ z₁
      rw [dist_comm] at this
      linarith
    · exact hkey z₁ z₂
  have hgB : ∀ z, ‖g z‖ ≤ B := by
    intro z
    have h := norm_integral_le_of_norm_le_const (hint r htr hr0 z).2.1
    simpa using h
  have hgi : ∀ x : R.flow.Slice s, Integrable g (R.flow.kernel r s hrs x) :=
    fun x => (integrable_const B).mono' hgL.continuous.aestronglyMeasurable
      (Eventually.of_forall hgB)
  have hheat := R.flow.lipschitzWith_heat r s hrs g hgL hgi
  -- reproduction: `∫ ū dν_{x;t} = ∫ g dν_{x;σ}` for `x ∈ X_s`
  have hrep : ∀ x : R.flow.Slice s, ∫ z, F z ∂(R.flow.kernel t s (htr.le.trans hrs) x) =
      ∫ w, g w ∂(R.flow.kernel r s hrs x) := by
    intro x
    have hFi := (hint s hts hs0 x).1
    rw [← R.flow.kernel_comp t r s htr.le hrs] at hFi ⊢
    exact Kernel.integral_comp hFi
  have h := hheat.dist_le_mul y' y''
  rw [NNReal.coe_one, one_mul, Real.dist_eq, ← hrep y', ← hrep y''] at h
  exact (le_abs_self _).trans h

end RicciFlow.Bamler.Structure
