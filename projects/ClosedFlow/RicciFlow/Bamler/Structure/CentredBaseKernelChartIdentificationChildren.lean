/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CentredBaseKernelLimitConvergenceChildren
import RicciFlow.Bamler.Structure.CentredLimitBaseKernelPositive

/-! # The chart identification (β-i), split

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Lem_improve_rrm_10`, lines
7123–7125; Bamler II, arXiv:2008.09298v2, Theorem 9.31 (`Thm_smooth_convergence`: (a) limits
of points with `r_Rm ≥ r` lie in `ℛ`, (b) `ψ_k^* ∂_t → ∂_t`, (c) convergence within `C` of
regular points), Theorem 9.12(f) (`dν_{x;s} = K(x;·) dg_s` on `ℛ_s`).

The open child `CentredBaseKernelChartIdentificationStatement`
(`CentredBaseKernelLimitConvergenceChildren.lean`) is closed here by
`centredBaseKernelChartIdentification_of_children`, over two named open children; the density
part is proved.

## Split

* (β-i-a) **Slice identification** (`CentredBaseKernelChartSliceIdentificationStatement`,
  open). Along a subsequence `κ₁`, for every `x ∈ K` there is a regular chart point
  `ι(x) = c₁(y₁, s)` such that `Lc.chart x'ₙ → ι(x)` within `C` at time `s` whenever `x'ₙ → x`
  in `K`, along every further subsequence. This is "`Lc.chart → ι` locally uniformly" at the
  fixed time `s`. Its pointwise half (capture of one sequence by a regular chart point along a
  further subsequence) is proved in `CentredBaseKernelChartIdentificationCapture.lean`
  (`centredBaseKernelChartSeqCapture`).
* (β-i-b) **Time shift** (`CentredBaseKernelChartTimeShiftStatement`, open). Given (β-i-a)'s
  conclusion along `κ₁`: after dropping finitely many indices (`κ₂`) and for some
  `0 < η < -(s + 1/2)`, the same row points at the shifted time `s + σ`, `|σ| ≤ η`, converge
  within `C` to regular chart points.
* (β-i-c) **Density, proved** (`exists_isBaseKernelChartDensity`). At every chart time
  `t < 𝔱(x)` of a regular chart of the limit, `ν_{x;t}` has a continuous chart density: the
  kernel density `RegularChart.kernelDensity` of Definition 9.11 (5), available because `t` is
  relatively open in the chart times (`limitRowChartTimesNhd`).

No `hBoot`, Box210 nullity, `Thm214Nash`, `NoncollapsedRFLimit*`, all-`φ` or all-`Δ` input.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Tensor0SBundle
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open RicciFlow.Analysis.Heat.SmoothKernel
open RicciFlow.Analysis.Manifold.Coarea RicciFlow.Geometry.Operator
open Bamler Bamler.MetricFlowPair
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected
attribute [local instance] borelOf

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## (β-i-c) The chart density, proved -/

/-- **(β-i-c) A continuous chart density of `ν_{x;t}` exists at every chart time `t < 𝔱(x)`**
(Bamler II Definition 9.11 (5), Theorem 9.12(f)), along an `𝔽`-limit of limit rows. The density
is `RegularChart.kernelDensity`; `t` is relatively open in the chart times by
`limitRowChartTimesNhd` (for an empty carrier both measures vanish). -/
theorem exists_isBaseKernelChartDensity [NeZero (Module.finrank ℝ E)] {Y : ℝ}
    {Z : ℕ → LimitRow.{u} E Y} (htol : Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0))
    {φ : ℕ → ℕ} {R : MetricFlowPair.{u} (Iic (0 : ℝ))}
    {C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
      (Iic (0 : ℝ))} (hZ : IsLimitRowSlabLimit Z φ R C) (x : R.flow.SpaceTime)
    (c' : R.flow.RegularChart) (t : ℝ) (ht : t ∈ c'.times) (hle : t ≤ (x.time : ℝ))
    (htx : t < x.time) : ∃ v : c'.Carrier → ℝ, IsBaseKernelChartDensity R.flow x c' t ht hle v := by
  have hR : R.times = Iic 0 := hZ.2.1
  have hI : R.times.OrdConnected := by rw [hR]; exact ordConnected_Iic
  have hx0 : (x.time : ℝ) ≤ 0 := by
    have h1 : (x.time : ℝ) ∈ R.times := x.time.2
    exact (Set.ext_iff.1 hR _).1 h1
  rcases isEmpty_or_nonempty c'.Carrier with hE | hne
  · refine ⟨fun _ => 0, continuous_const, ?_⟩
    rw [Measure.eq_zero_of_isEmpty (Measure.comap _ _),
      Measure.eq_zero_of_isEmpty (Measure.withDensity _ _)]
  · have hnhd : c'.times ∈ 𝓝[R.times] t :=
      limitRowChartTimesNhd (E := E) Y Z htol φ R C hZ c' t ht (by linarith) hne
    have hK : t ∈ c'.kernelTimes x.time :=
      c'.mem_kernelTimes_of_mem_nhdsWithin hI hnhd (c'.times_subset ht) x.time.2 htx
    exact ⟨c'.kernelDensity x t, c'.continuous_kernelDensity x hK,
      c'.comap_kernel_eq_withDensity_kernelDensity x hK⟩

/-! ## (β-i-a) Identification at the slice time -/

/-- **(β-i-a) Child: the chart points converge to regular points at the slice time `s`.**
Binders of `CentredBaseKernelChartIdentificationStatement` without the pole data. Along a
subsequence `κ₁`: for every `x ∈ K` there are a regular chart `c₁` with `s ∈ c₁.times` and a
point `y₁` such that, along every further subsequence `ψ` and for every sequence `x'ₙ → x` in
`K`, the row points `Lc.chart x'ₙ` at time `s` converge within `C` to `c₁(y₁, s)`.

*Why true (route).* Bamler II Theorem 9.31. (1) *Pointwise capture, proved*
(`centredBaseKernelChartSeqCapture`, `CentredBaseKernelChartIdentificationCapture.lean`): the
fields `Lc.radius_lower` and `Lc.density_lower` give the regular-scale floors `r_Rm ≥ ρ`,
`f ≤ ρ⁻¹` at `(Lc.chart x, T + s)` on `K`, eventually; `limitRowRegularScaleSubconverge'` and
`limitRowRegularScaleLimitSlice'` give a further subsequence converging within `C` to a point of
`ℛ_s`, i.e. a regular chart point. (2) *Equicontinuity*: `Lc.metric_converges` makes the charts
asymptotically `1`-Lipschitz from `(K, d_{g_s})` to the row slices, and convergence within `C`
at one time is in a common metric space, so two sequences with the same limit `x` and limits
along the same subsequence have the same limit, and the limit map is `1`-Lipschitz on what is
captured. (3) *Diagonal*: capture a countable dense subset of `K` along one diagonal subsequence
`κ₁`; by (2) and completeness of `R_s` the limit map extends to `K`, and (1)–(2) give
convergence for every `x'ₙ → x` along every `ψ` (sub-subsequence argument). Producers for (2):
`limitRowSpacetimeWholeSequence'`, `limitRowConvergeImageClose`,
`PointConvergesWithin.of_tendsto_edist`. Size: 250–400.

*Refute verdict.* Not false on junk: `Lc.chart i` is junk off `Lc.domain i`, but
`K ⊆ Lc.domain i` eventually and `κ₁` may drop finitely many indices; likewise the row points
at time `s` exist for every index once `s` lies in all used slabs (`δᵢ → 0`), again after
dropping finitely many indices. Empty `K`: trivial (`κ₁ = id`). Not vacuous: static flat rows,
`Lc.chart` a convergent family of isometric embeddings, `ι` their limit. The time `s < -1/2` is
strictly before the top slice. `c₁`, `y₁` may depend on `x` (not on `ψ` or the sequence). -/
def CentredBaseKernelChartSliceIdentificationStatement (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], Module.finrank ℝ E = 4 →
  ∀ (A : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E)
    (e : ℕ → E ≃L[ℝ] EuclideanSpace ℝ (Fin 4))
    (y : ∀ i, Fin 2 → ℝ → (X i).data.M → ℝ) (w : ∀ i, ℝ → (X i).data.M → ℝ≥0∞)
    (T₀ : ℕ → ℝ) (L : ℕ → ℝ≥0∞)
    (z : ∀ i, RegularTimeTwoScalarFiber (n := 2)
      (fun t => ((X i).data.S.base.metric t).transContinuousLinearEquiv (e i))
      (y i 0) (y i 1) (w i) (T₀ i) (L i))
    (p : ∀ i, (X i).data.M) (B : ℕ → Matrix (Fin 2) (Fin 2) ℝ) (δ D : ℕ → ℝ)
    (h : CentredPastRows A X e y w T₀ L z p B δ D) (Y : ℝ) (hent : h.PoleEntropy Y)
    (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
    (C : MetricFlow.Correspondence.{u, u}
      (fun o => (limitRowFamily (h.limitRow Y hent) φ R o).flow) (Iic (0 : ℝ))),
    IsLimitRowSlabLimit (h.limitRow Y hent) φ R C →
    ∀ κ : ℕ → ℕ, StrictMono κ →
    ∀ (c : R.flow.RegularChart) (s : ℝ), s ∈ c.times → s < -1 / 2 →
    ∀ Lc : SliceConvergence (h.limitRow Y hent) φ s (c.metric s),
    ∀ K : Set c.Carrier, IsCompact K →
    ∃ κ₁ : ℕ → ℕ, StrictMono κ₁ ∧
      ∀ x ∈ K, ∃ (c₁ : R.flow.RegularChart) (hs₁ : s ∈ c₁.times) (y₁ : c₁.Carrier),
        ∀ ψ : ℕ → ℕ, StrictMono ψ → ∀ xs : ℕ → c.Carrier, (∀ n, xs n ∈ K) →
          Tendsto xs atTop (𝓝 x) →
          CentredLimitPointsConverge C (κ ∘ (κ₁ ∘ ψ)) (fun _ => s)
            (fun n => Lc.chart (κ (κ₁ (ψ n))) (xs n)) (c₁.toSpaceTime (y₁, ⟨s, hs₁⟩))

/-! ## (β-i-b) Time shift -/

/-- **(β-i-b) Child: the identification moves along the worldlines for small time shifts.**
Binders of (β-i-a), and its conclusion along a given `κ₁` as a hypothesis. After dropping
finitely many indices (`κ₂`) and for some `0 < η < -(s + 1/2)`: for every `x ∈ K` and
`σ ∈ [-η, η]` there are a regular chart `c'`, a chart time `t = s + σ` and a point `y'` such
that, along every further subsequence `ψ` and for every `x'ₙ → x` in `K`, the row points
`Lc.chart x'ₙ` at the shifted time `t` converge within `C` to `c'(y', t)`.

*Why true (route).* Bamler II Theorem 9.31(b),(c). The limit map `ι(x) = c₁(y₁, s)` of the
hypothesis is continuous on `K` (a diagonal sequence `x_m → x` with row indices chosen late
converges to `ι(x)` by the hypothesis; convergence within `C` at one time is in a common metric
space), so `ι(K)` is a compact subset of `ℛ_s`. `ℛ` is open in space-time and `s < 0`, so
finitely many regular charts, whose time intervals contain `[s - η, s + η]` in their interior,
cover `ι(K)` (`limitRowChartTimesNhd`). On their images the time vector fields of the rows
converge to `∂_t` (`ψ_k^* ∂_t → ∂_t`), so the static row worldlines follow the chart
worldlines in both time directions: backwards this is the proved-route
`LimitRowWorldlineTransportStatement` (child 8, over `LimitRowImageWorldlineCloseStatement`,
with `limitRowWorldlineChartCapture`); forwards the same argument with
`iws_worldline_of_small_field` run forwards. `κ₂` drops the finitely many rows whose slab does
not contain `s - η` (`shiftStart → -∞`). Size: 200–350.

*Refute verdict.* Not false on junk (only eventual behaviour, after `κ₂`; `K ⊆ Lc.domain i`
eventually). Empty `K`: trivial. Not vacuous: static flat rows, where the worldlines are
constant. Times: `t = s + σ ≤ s + η < -1/2 < 0`, so `t` is interior to `Iic 0` and the shift is
two-sided inside `ℛ`. Uniformity of `η` in `x ∈ K` comes from compactness of `ι(K)`. -/
def CentredBaseKernelChartTimeShiftStatement (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], Module.finrank ℝ E = 4 →
  ∀ (A : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E)
    (e : ℕ → E ≃L[ℝ] EuclideanSpace ℝ (Fin 4))
    (y : ∀ i, Fin 2 → ℝ → (X i).data.M → ℝ) (w : ∀ i, ℝ → (X i).data.M → ℝ≥0∞)
    (T₀ : ℕ → ℝ) (L : ℕ → ℝ≥0∞)
    (z : ∀ i, RegularTimeTwoScalarFiber (n := 2)
      (fun t => ((X i).data.S.base.metric t).transContinuousLinearEquiv (e i))
      (y i 0) (y i 1) (w i) (T₀ i) (L i))
    (p : ∀ i, (X i).data.M) (B : ℕ → Matrix (Fin 2) (Fin 2) ℝ) (δ D : ℕ → ℝ)
    (h : CentredPastRows A X e y w T₀ L z p B δ D) (Y : ℝ) (hent : h.PoleEntropy Y)
    (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
    (C : MetricFlow.Correspondence.{u, u}
      (fun o => (limitRowFamily (h.limitRow Y hent) φ R o).flow) (Iic (0 : ℝ))),
    IsLimitRowSlabLimit (h.limitRow Y hent) φ R C →
    ∀ κ : ℕ → ℕ, StrictMono κ →
    ∀ (c : R.flow.RegularChart) (s : ℝ), s ∈ c.times → s < -1 / 2 →
    ∀ Lc : SliceConvergence (h.limitRow Y hent) φ s (c.metric s),
    ∀ K : Set c.Carrier, IsCompact K →
    ∀ κ₁ : ℕ → ℕ, StrictMono κ₁ →
    (∀ x ∈ K, ∃ (c₁ : R.flow.RegularChart) (hs₁ : s ∈ c₁.times) (y₁ : c₁.Carrier),
        ∀ ψ : ℕ → ℕ, StrictMono ψ → ∀ xs : ℕ → c.Carrier, (∀ n, xs n ∈ K) →
          Tendsto xs atTop (𝓝 x) →
          CentredLimitPointsConverge C (κ ∘ (κ₁ ∘ ψ)) (fun _ => s)
            (fun n => Lc.chart (κ (κ₁ (ψ n))) (xs n)) (c₁.toSpaceTime (y₁, ⟨s, hs₁⟩))) →
    ∃ κ₂ : ℕ → ℕ, StrictMono κ₂ ∧ ∃ η : ℝ, 0 < η ∧ η < -(s + 1 / 2) ∧
      ∀ x ∈ K, ∀ σ ∈ Icc (-η) η, ∃ (c' : R.flow.RegularChart) (t : ℝ) (ht : t ∈ c'.times)
        (y' : c'.Carrier), t = s + σ ∧
        ∀ ψ : ℕ → ℕ, StrictMono ψ → ∀ xs : ℕ → c.Carrier, (∀ n, xs n ∈ K) →
          Tendsto xs atTop (𝓝 x) →
          CentredLimitPointsConverge C (κ ∘ ((κ₁ ∘ κ₂) ∘ ψ)) (fun _ => t)
            (fun n => Lc.chart (κ (κ₁ (κ₂ (ψ n)))) (xs n)) (c'.toSpaceTime (y', ⟨t, ht⟩))

/-! ## Closing -/

/-- **(β-i) over its children.** `CentredBaseKernelChartIdentificationStatement` from (β-i-a)
and (β-i-b), with the density from the proved (β-i-c). Conditional on the two open children. -/
theorem centredBaseKernelChartIdentification_of_children
    (ha : CentredBaseKernelChartSliceIdentificationStatement.{u} E)
    (hb : CentredBaseKernelChartTimeShiftStatement.{u} E) :
    CentredBaseKernelChartIdentificationStatement.{u} E := by
  intro _ hdim A X e y w T₀ L z p B δ D h Y hent φ R C hlim κ hκ c₀ q₀ hq₀ _ _ _
    c s hs hs' Lc K hK
  obtain ⟨κ₁, hκ₁, hid⟩ :=
    ha hdim A X e y w T₀ L z p B δ D h Y hent φ R C hlim κ hκ c s hs hs' Lc K hK
  obtain ⟨κ₂, hκ₂, η, hη, hηs, hsh⟩ :=
    hb hdim A X e y w T₀ L z p B δ D h Y hent φ R C hlim κ hκ c s hs hs' Lc K hK κ₁ hκ₁ hid
  refine ⟨κ₁ ∘ κ₂, hκ₁.comp hκ₂, η, hη, hηs, ?_⟩
  intro x hx σ hσ
  obtain ⟨c', t, ht', y', htσ, hcv⟩ := hsh x hx σ hσ
  have htlt : t < ((c₀.toSpaceTime (q₀, ⟨-1 / 2, hq₀⟩)).time : ℝ) := by
    change t < -1 / 2
    rw [htσ]
    linarith [hσ.2]
  obtain ⟨v, hv⟩ := exists_isBaseKernelChartDensity (E := E)
    (h.limitRow_tolerance_tendsto Y hent) hlim _ c' t ht' htlt.le htlt
  exact ⟨c', t, ht', htlt.le, y', v, htσ, hv, hcv⟩

end RicciFlow.Bamler.Structure
