/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Thm1528NullConsequences
import RicciFlow.Bamler.Structure.Thm1528NullSliceEveryProof
import DifferentialGeometry.Geometry.Comparison.Busemann.Support.SmoothDistanceLaplacian

/-! # Theorem 15.28(d): the heat-flow identification, split into leaves (J776)

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, Theorem 15.28(d)
(`Thm_SS_dimension_bound_limit_d`, statement l.4998–5000; proof l.5088–5213).

The frozen node is `Thm1528HeatFlowStatement` (`Thm1528DimensionBound.lean`). Its existing
two-child split (`thm1528HeatFlowOfNull_of_children`, `Thm1528NullConsequences.lean`) needs
(b) at every time, which is Lane C's proved `thm1528NullSliceEvery`; so
`thm1528HeatFlow_of_children` closes (d) over the two existing children alone.

## Over-strength check

* Static `ℝⁿ` (`ℛ = 𝒳`, natural topology = product topology): a bounded solution of the heat
  equation on `ℝⁿ × (t', 0)`, continuous up to `t'`, is the Gaussian convolution of its initial
  value (uniqueness of bounded solutions). True.
* Static flat cone `ℝ⁴/Γ × (-∞, 0]` (`Δ = 4`): `𝒮` is the vertex worldline, of parabolic dimension
  `2 < 4`, removable for bounded caloric functions; the lift to `ℝ⁴` is bounded, continuous up to
  `t'` off one point, hence the heat flow of its initial value, and `ν_{x;t'}` does not charge
  the vertex. True.
* The continuity hypothesis is in the natural topology (`naturalTopology`, parabolic balls), so a
  time jump at `t'` is excluded. No defect found.

## Split (this file)

* `thm1528RegularHeatSolution_sub` (proved): differences of regular heat solutions are regular
  heat solutions (`laplacian_sub_of_contMDiffAt` on chart slices).
* `thm1528KernelHeatFlow_bounded` (proved): the heat flow of `u χ_{ℛ_{t'}}` is bounded.
* The frozen child `Thm1528KernelHeatFlowRegularStatement` splits into
  `Thm1528KernelHeatFlowContinuousStatement` and `Thm1528KernelHeatFlowChartStatement`.
* The frozen child `Thm1528HeatUniquenessOfNullStatement` follows from
  `Thm1528HeatZeroUniquenessStatement` (zero initial values), which splits into
  `Thm1528HeatWeightedZeroStatement` (the integration by parts, l.5095–5213) and
  `Thm1528WeightedZeroVanishStatement` (positivity of `ν`, l.5098–5100).
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open RicciFlow.Analysis.Heat.Evolving DifferentialGeometry.PDE.RicciFlow
open MeasureTheory.ProbabilityMeasure
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## Proved pieces -/

/-- Chart values are additive in the function. -/
theorem thm1528_chartValue_sub {I : Set ℝ} {F : MetricFlow.{u} I} (c : F.RegularChart)
    (u₁ u₂ : F.SpaceTime → ℝ) (s : ℝ) :
    c.chartValue (fun x => u₁ x - u₂ x) s = fun p => c.chartValue u₁ s p - c.chartValue u₂ s p := by
  funext p
  by_cases h : s ∈ c.times
  · rw [c.chartValue_of_mem (fun x => u₁ x - u₂ x) h p, c.chartValue_of_mem u₁ h p,
      c.chartValue_of_mem u₂ h p]
  · simp only [RegularChart.chartValue, h, ↓reduceDIte, sub_zero]

/-- **Differences of regular heat solutions are regular heat solutions** (linearity of `□`). -/
theorem thm1528RegularHeatSolution_sub {I : Set ℝ} {F : MetricFlow.{u} I} {t' : ℝ}
    {u₁ u₂ : F.SpaceTime → ℝ} (h₁ : Thm1528RegularHeatSolution F t' u₁)
    (h₂ : Thm1528RegularHeatSolution F t' u₂) :
    Thm1528RegularHeatSolution F t' (fun x => u₁ x - u₂ x) := by
  obtain ⟨⟨B₁, hB₁⟩, hc₁, hs₁⟩ := h₁
  obtain ⟨⟨B₂, hB₂⟩, hc₂, hs₂⟩ := h₂
  refine ⟨⟨B₁ + B₂, fun x hx h1 h2 => ?_⟩, hc₁.sub hc₂, fun c => ?_⟩
  · calc |u₁ x - u₂ x| ≤ |u₁ x| + |u₂ x| := abs_sub _ _
      _ ≤ B₁ + B₂ := add_le_add (hB₁ x hx h1 h2) (hB₂ x hx h1 h2)
  obtain ⟨hd₁, he₁⟩ := hs₁ c
  obtain ⟨hd₂, he₂⟩ := hs₂ c
  have hfun : (fun q : ℝ × c.Carrier => c.chartValue (fun x => u₁ x - u₂ x) q.1 q.2) =
      fun q => c.chartValue u₁ q.1 q.2 - c.chartValue u₂ q.1 q.2 :=
    funext fun q => congrFun (thm1528_chartValue_sub c u₁ u₂ q.1) q.2
  refine ⟨hfun ▸ hd₁.sub hd₂, fun s hs hts hs0 p => ?_⟩
  have hopen : IsOpen {q : ℝ × c.Carrier | q.1 ∈ interior c.times ∧ t' < q.1 ∧ q.1 < 0} :=
    (isOpen_interior.inter (isOpen_Ioi.inter isOpen_Iio)).preimage continuous_fst
  have hmem : ((s, p) : ℝ × c.Carrier) ∈
      {q : ℝ × c.Carrier | q.1 ∈ interior c.times ∧ t' < q.1 ∧ q.1 < 0} := ⟨hs, hts, hs0⟩
  have hslice : ∀ v : F.SpaceTime → ℝ,
      ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 c.dim)) 𝓘(ℝ, ℝ) ∞
        (fun q : ℝ × c.Carrier => c.chartValue v q.1 q.2)
        {q | q.1 ∈ interior c.times ∧ t' < q.1 ∧ q.1 < 0} →
      ContMDiffAt (𝓡 c.dim) 𝓘(ℝ, ℝ) ∞ (c.chartValue v s) p := fun v hv =>
    (hv.contMDiffAt (hopen.mem_nhds hmem)).comp p (contMDiffAt_const.prodMk contMDiffAt_id)
  have hσ : (fun σ => c.chartValue (fun x => u₁ x - u₂ x) σ p) =
      fun σ => c.chartValue u₁ σ p - c.chartValue u₂ σ p :=
    funext fun σ => congrFun (thm1528_chartValue_sub c u₁ u₂ σ) p
  rw [hσ, thm1528_chartValue_sub c u₁ u₂ s, sliceLaplacian,
    DifferentialGeometry.Geometry.Topology.laplacian_sub_of_contMDiffAt _ _ (hslice u₁ hd₁)
      (hslice u₂ hd₂)]
  exact (he₁ s hs hts hs0 p).sub (he₂ s hs hts hs0 p)

/-- **The heat flow of `u χ_{ℛ_{t'}}` is bounded** (`ν` are probability measures). -/
theorem thm1528KernelHeatFlow_bounded {I : Set ℝ} (F : MetricFlow.{u} I) (t' : I)
    (u : F.SpaceTime → ℝ)
    (hb : ∃ B : ℝ, ∀ x ∈ F.regularPart, (t' : ℝ) ≤ (x.time : ℝ) → (x.time : ℝ) < 0 → |u x| ≤ B) :
    ∃ B : ℝ, ∀ x ∈ F.regularPart, (t' : ℝ) ≤ (x.time : ℝ) → (x.time : ℝ) < 0 →
      |thm1528KernelHeatFlow F t' (thm1528RegularInitial F t' u) x| ≤ B := by
  obtain ⟨B, hB⟩ := hb
  refine ⟨max B 0, fun x _ htx hx0 => ?_⟩
  have hf : ∀ y : F.Slice t', ‖thm1528RegularInitial F t' u y‖ ≤ max B 0 := by
    intro y
    rw [Real.norm_eq_abs]
    by_cases hy : (⟨t', y⟩ : F.SpaceTime) ∈ F.regularPart
    · have hy' : y ∈ {y : F.Slice t' | (⟨t', y⟩ : F.SpaceTime) ∈ F.regularPart} := hy
      rw [thm1528RegularInitial, Set.indicator_of_mem hy']
      exact (hB _ hy le_rfl (lt_of_le_of_lt htx hx0)).trans (le_max_left _ _)
    · have hy' : y ∉ {y : F.Slice t' | (⟨t', y⟩ : F.SpaceTime) ∈ F.regularPart} := hy
      rw [thm1528RegularInitial, Set.indicator_of_notMem hy', abs_zero]
      exact le_max_right _ _
  unfold thm1528KernelHeatFlow
  split_ifs with h
  · have := norm_integral_le_of_norm_le_const (μ := F.kernel t' x.time h x.point)
      (Filter.Eventually.of_forall hf)
    simpa [Real.norm_eq_abs] using this
  · simp

/-! ## Children of the heat-flow regularity child -/

variable (E) in
/-- **Child (continuity of the heat flow on `ℛ_{[t',0)}`).** In the setting of Theorem 15.28,
the metric-flow heat flow of `u χ_{ℛ_{t'}}` (for a regular heat solution `u`) is continuous on
`ℛ_{[t',0)}` in the natural topology. *Why true:* at interior times by the smoothness of the
next child (`ℛ` is open and regular charts are open embeddings, Bamler II Thm 9.12(a),(c));
at `y ∈ ℛ_{t'}`, `ν_{z;t'} → δ_y` as `z → y` within `ℛ` (in a regular chart `ν_{z;t'} = K(z;·) dg`
near `y`, Thm 9.12(f), `Var(ν_{z;t'}) ≤ H_n(𝔱 z - t')`), and `u χ_{ℛ_{t'}}` is bounded and
continuous near `y` on the open set `ℛ_{t'}`; at points of `ℛ_{t'}` itself the value is `u`
(`kernel_refl`). A component of the frozen `Thm1528KernelHeatFlowRegularStatement`, so no
stronger. Est. 120–200 lines over the regular-part heat-kernel API. -/
def Thm1528KernelHeatFlowContinuousStatement (n Δ : ℕ) : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], Module.finrank ℝ E = n →
  CanonicalSplittingRegularity.{u} n Δ → 3 ≤ Δ →
  ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y), Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      IsLimitRowSlabLimit Z φ R C → ∀ (a : ℝ) (M : ℕ),
      (∀ j, (Z (φ (j + M))).shiftStart < a) →
      Setting (limitRowWindow Z φ R M a) (limitRowWindowCorrespondence Z φ R C M a)
        (∅ ∩ Ioo a 0) (bamlerHn (Module.finrank ℝ E)) →
      ∀ (t' : R.times) (u : R.flow.SpaceTime → ℝ), Thm1528RegularHeatSolution R.flow t' u →
        ContinuousOn (thm1528KernelHeatFlow R.flow t' (thm1528RegularInitial R.flow t' u))
          {x | x ∈ R.flow.regularPart ∧ (t' : ℝ) ≤ (x.time : ℝ) ∧ (x.time : ℝ) < 0}

variable (E) in
/-- **Child (the heat flow is smooth with `□ = 0` on `ℛ_{(t',0)}`).** Bamler II, Theorem 9.12(c)
(`Thm_regular_part_XX`(c)): for bounded initial data, the metric-flow heat flow is smooth on the
regular part at times in the open interval `(t', 0)` and solves the heat equation there, read in
every regular chart. *Why true:* in a regular chart the heat flow is
`(s, p) ↦ ∫ f dν_{ψ(p,s);t'}`; splitting `ν_{·;t'} = ν_{·;σ} ∘ ν_{σ;t'}` (reproduction) for an
intermediate chart time `σ` reduces it to the smooth heat kernel of the chart flow
(`regularPartHeatKernel`, smooth and conjugate-heat in the second slot) integrated against a
bounded function. A component of the frozen `Thm1528KernelHeatFlowRegularStatement`, so no
stronger. Est. 200–350 lines; split by time-local reproduction first. -/
def Thm1528KernelHeatFlowChartStatement (n Δ : ℕ) : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], Module.finrank ℝ E = n →
  CanonicalSplittingRegularity.{u} n Δ → 3 ≤ Δ →
  ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y), Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      IsLimitRowSlabLimit Z φ R C → ∀ (a : ℝ) (M : ℕ),
      (∀ j, (Z (φ (j + M))).shiftStart < a) →
      Setting (limitRowWindow Z φ R M a) (limitRowWindowCorrespondence Z φ R C M a)
        (∅ ∩ Ioo a 0) (bamlerHn (Module.finrank ℝ E)) →
      ∀ (t' : R.times) (u : R.flow.SpaceTime → ℝ), Thm1528RegularHeatSolution R.flow t' u →
        ∀ c : R.flow.RegularChart,
          ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 c.dim)) 𝓘(ℝ, ℝ) ∞
            (fun q : ℝ × c.Carrier => c.chartValue
              (thm1528KernelHeatFlow R.flow t' (thm1528RegularInitial R.flow t' u)) q.1 q.2)
            {q | q.1 ∈ interior c.times ∧ (t' : ℝ) < q.1 ∧ q.1 < 0} ∧
          ∀ s ∈ interior c.times, (t' : ℝ) < s → s < 0 → ∀ p : c.Carrier,
            HasDerivAt (fun σ => c.chartValue
                (thm1528KernelHeatFlow R.flow t' (thm1528RegularInitial R.flow t' u)) σ p)
              (sliceLaplacian c.metric s (c.chartValue
                (thm1528KernelHeatFlow R.flow t' (thm1528RegularInitial R.flow t' u)) s) p) s

/-- **The heat-flow regularity child over its two children** and the proved bound. -/
theorem thm1528KernelHeatFlowRegular_of_children {n Δ : ℕ}
    (hcont : Thm1528KernelHeatFlowContinuousStatement.{u} E n Δ)
    (hchart : Thm1528KernelHeatFlowChartStatement.{u} E n Δ) :
    Thm1528KernelHeatFlowRegularStatement.{u} E n Δ := by
  intro _ hn hΔ h3 Y Z hlim φ R C hZ a M hlt hS t' u hu
  exact ⟨thm1528KernelHeatFlow_bounded R.flow t' u hu.1,
    hcont hn hΔ h3 Y Z hlim φ R C hZ a M hlt hS t' u hu,
    hchart hn hΔ h3 Y Z hlim φ R C hZ a M hlt hS t' u hu⟩

/-! ## Children of the uniqueness child -/

variable (E) in
/-- **Child (uniqueness with zero initial values, l.5090–5100).** In the setting of
Theorem 15.28 with `Δ ≥ 3`: a regular heat solution from `t'` that vanishes on `ℛ_{t'}`
vanishes on `ℛ_{(t',0)}`. The frozen (d) applied to `u` gives this directly. -/
def Thm1528HeatZeroUniquenessStatement (n Δ : ℕ) : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], Module.finrank ℝ E = n →
  CanonicalSplittingRegularity.{u} n Δ → 3 ≤ Δ →
  ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y), Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      IsLimitRowSlabLimit Z φ R C → ∀ (a : ℝ) (M : ℕ),
      (∀ j, (Z (φ (j + M))).shiftStart < a) →
      Setting (limitRowWindow Z φ R M a) (limitRowWindowCorrespondence Z φ R C M a)
        (∅ ∩ Ioo a 0) (bamlerHn (Module.finrank ℝ E)) →
      ∀ (t' : R.times) (u : R.flow.SpaceTime → ℝ), Thm1528RegularHeatSolution R.flow t' u →
        (∀ y : R.flow.Slice t', (⟨t', y⟩ : R.flow.SpaceTime) ∈ R.flow.regularPart →
          u ⟨t', y⟩ = 0) →
        ∀ x ∈ R.flow.regularPart, (t' : ℝ) < x.time → (x.time : ℝ) < 0 → u x = 0

variable (E) in
/-- **Child (the weighted `L²` identity (`eq_int_uv_tpp`), l.5095–5213).** In the setting of
Theorem 15.28 with `Δ ≥ 3`, for a regular heat solution `u` from `t'` vanishing on `ℛ_{t'}`, a
regular base point `x* ∈ ℛ_τ`, `τ < 0`, and `t' < s < τ`:
`∫_{ℛ_s} u² dν_{x*;s} = 0` (the source's `∫_{ℛ*_{t''}} u² v dg_{t''} = 0`, `v = K(x*;·)`).
*Why true:* Claim `Cl_int_parts_v_star` (l.5118–5160: cutoffs `η_r` of `Lem_eta_r_on_RR`,
boundary terms `≤ C r^{-2} |{r̃ ≤ 2r} ∩ P*| ≤ C r^{Δ-2-ε} → 0` for `Δ ≥ 3`, `□u² ≤ 0`) applied to
`v* = v φ_L`, `φ_L = η ∘ w_L` with `w_L` the heat flow of a `10 L⁻¹`-Lipschitz cutoff
(l.5162–5210: `|∇w_L| ≤ 10 L⁻¹`, `∫∫ |∇²w_L|² v ≤ 100 L⁻²`, `φ_L` supported in `P*(x_∞; A, t')`)
gives `∫ u² v φ_L ≤ C L⁻¹`; let `L → ∞`. Implied by (d) itself (then `u ≡ 0` on `ℛ_s`), so no
stronger than the frozen claim. Est. > 400 lines; split next along the source: (i) the bounds
(`eq_v_bounds_as_limit`, `eq_u_bounds_loc_der`), (ii) the Claim, (iii) the `w_L` cutoff. -/
def Thm1528HeatWeightedZeroStatement (n Δ : ℕ) : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], Module.finrank ℝ E = n →
  CanonicalSplittingRegularity.{u} n Δ → 3 ≤ Δ →
  ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y), Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      IsLimitRowSlabLimit Z φ R C → ∀ (a : ℝ) (M : ℕ),
      (∀ j, (Z (φ (j + M))).shiftStart < a) →
      Setting (limitRowWindow Z φ R M a) (limitRowWindowCorrespondence Z φ R C M a)
        (∅ ∩ Ioo a 0) (bamlerHn (Module.finrank ℝ E)) →
      ∀ (t' : R.times) (u : R.flow.SpaceTime → ℝ), Thm1528RegularHeatSolution R.flow t' u →
        (∀ y : R.flow.Slice t', (⟨t', y⟩ : R.flow.SpaceTime) ∈ R.flow.regularPart →
          u ⟨t', y⟩ = 0) →
        ∀ (s τ : R.times) (hsτ : s < τ) (z : R.flow.Slice τ),
          (⟨τ, z⟩ : R.flow.SpaceTime) ∈ R.flow.regularPart → (τ : ℝ) < 0 → t' < s →
          ∫ y, Set.indicator
              {y : R.flow.Slice s | (⟨s, y⟩ : R.flow.SpaceTime) ∈ R.flow.regularPart}
              (fun y => u ⟨s, y⟩ ^ 2) y ∂(R.flow.kernel s τ hsτ.le z) = 0

variable (E) in
/-- **Child (from the weighted identity to `u(x) = 0`, l.5098–5100: "since `u` was assumed to be
uniformly bounded, we obtain `u_{t''} ≡ 0`").** In the setting of Theorem 15.28 with `Δ ≥ 3`:
if `x ∈ ℛ` at a time in `(t', 0)` and `∫_{ℛ_{𝔱x}} u² dν_{z;𝔱x} = 0` for every regular `z` at a
later negative time, then `u(x) = 0`. *Why true:* pick `τ ∈ (𝔱x, 0)`; `ℛ_τ ≠ ∅` since
`ν(𝒮_τ) = 0` (`limitRow_kernel_singularSlice_null`) for a probability measure; `ν_{z;𝔱x}` has
full support on `𝒳_{𝔱x}` (Bamler II, the limit has full support); `ℛ_{𝔱x}` is open in the
slice and `u` is continuous there (`d_t`-balls lie in parabolic balls, monotonicity of `W₁`) and
bounded; so `u² > 0` near `x` would give a positive integral. Est. 80–150 lines. -/
def Thm1528WeightedZeroVanishStatement (n Δ : ℕ) : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], Module.finrank ℝ E = n →
  CanonicalSplittingRegularity.{u} n Δ → 3 ≤ Δ →
  ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y), Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      IsLimitRowSlabLimit Z φ R C → ∀ (a : ℝ) (M : ℕ),
      (∀ j, (Z (φ (j + M))).shiftStart < a) →
      Setting (limitRowWindow Z φ R M a) (limitRowWindowCorrespondence Z φ R C M a)
        (∅ ∩ Ioo a 0) (bamlerHn (Module.finrank ℝ E)) →
      ∀ (t' : R.times) (u : R.flow.SpaceTime → ℝ), Thm1528RegularHeatSolution R.flow t' u →
        ∀ x ∈ R.flow.regularPart, (t' : ℝ) < x.time → (x.time : ℝ) < 0 →
        (∀ (τ : R.times) (hτ : x.time < τ) (z : R.flow.Slice τ),
          (⟨τ, z⟩ : R.flow.SpaceTime) ∈ R.flow.regularPart → (τ : ℝ) < 0 →
          ∫ y, Set.indicator
              {y : R.flow.Slice x.time | (⟨x.time, y⟩ : R.flow.SpaceTime) ∈ R.flow.regularPart}
              (fun y => u ⟨x.time, y⟩ ^ 2) y ∂(R.flow.kernel x.time τ hτ.le z) = 0) →
        u x = 0

/-- **Zero-initial uniqueness over the weighted identity and the vanishing step.** -/
theorem thm1528HeatZeroUniqueness_of_children {n Δ : ℕ}
    (hA : Thm1528HeatWeightedZeroStatement.{u} E n Δ)
    (hB : Thm1528WeightedZeroVanishStatement.{u} E n Δ) :
    Thm1528HeatZeroUniquenessStatement.{u} E n Δ := by
  intro _ hn hΔ h3 Y Z hlim φ R C hZ a M hlt hS t' u hu hu0 x hx htx hx0
  exact hB hn hΔ h3 Y Z hlim φ R C hZ a M hlt hS t' u hu x hx htx hx0
    (fun τ hτ z hz hτ0 => hA hn hΔ h3 Y Z hlim φ R C hZ a M hlt hS t' u hu hu0 x.time τ hτ z hz
      hτ0 (Subtype.coe_lt_coe.mp htx))

/-- **The frozen uniqueness child from zero-initial uniqueness**: apply it to `u₁ - u₂`
(`thm1528RegularHeatSolution_sub`). Theorem 15.28(b) is not needed here. -/
theorem thm1528HeatUniquenessOfNull_of_zero {n Δ : ℕ}
    (h0 : Thm1528HeatZeroUniquenessStatement.{u} E n Δ) :
    Thm1528HeatUniquenessOfNullStatement.{u} E n Δ := by
  intro _ _ hn hΔ h3 Y Z hlim φ R C hZ a M hlt hS t' u₁ u₂ hu₁ hu₂ heq x hx htx hx0
  have h := h0 hn hΔ h3 Y Z hlim φ R C hZ a M hlt hS t' (fun z => u₁ z - u₂ z)
    (thm1528RegularHeatSolution_sub hu₁ hu₂) (fun y hy => sub_eq_zero.mpr (heq y hy)) x hx htx hx0
  exact sub_eq_zero.mp h

/-! ## Theorem 15.28(d) -/

/-- **Theorem 15.28(d) over the two existing children**, with (b) at every time the proved
`thm1528NullSliceEvery`. -/
theorem thm1528HeatFlow_of_children {n Δ : ℕ}
    (hreg : Thm1528KernelHeatFlowRegularStatement.{u} E n Δ)
    (huniq : Thm1528HeatUniquenessOfNullStatement.{u} E n Δ) :
    Thm1528HeatFlowStatement.{u} E n Δ :=
  thm1528HeatFlowOfNull_of_children hreg huniq thm1528NullSliceEvery

/-- **Theorem 15.28(d) over the four leaves of this file.** -/
theorem thm1528HeatFlow_of_leaves {n Δ : ℕ}
    (hcont : Thm1528KernelHeatFlowContinuousStatement.{u} E n Δ)
    (hchart : Thm1528KernelHeatFlowChartStatement.{u} E n Δ)
    (hA : Thm1528HeatWeightedZeroStatement.{u} E n Δ)
    (hB : Thm1528WeightedZeroVanishStatement.{u} E n Δ) :
    Thm1528HeatFlowStatement.{u} E n Δ :=
  thm1528HeatFlow_of_children (thm1528KernelHeatFlowRegular_of_children hcont hchart)
    (thm1528HeatUniquenessOfNull_of_zero (thm1528HeatZeroUniqueness_of_children hA hB))

end RicciFlow.Bamler.Structure
