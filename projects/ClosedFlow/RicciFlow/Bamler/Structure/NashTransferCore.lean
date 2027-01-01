/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.LimitPointedNash

/-! # The setting-free Nash-entropy transfer core

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, Theorem `Thm_NN_in_limit` (l.5245),
assertions (a) and (c), with Corollary `Cor_RRstar_RR` (l.5264) and Theorem
`Thm_SS_dimension_bound_limit` (l.4988).

The core is stated for an arbitrary family of metric-flow pairs `P o`, `o ∈ ℕ ∪ {∞}`, in the
standing assumptions `Setting` of Bamler II, Section 9.4, whose rows are support pairs of
noncollapsed closed Ricci flows (`NashSupportRow`), either whole or restricted to a subset of
the time domain. This covers the `𝔽`-limits `NoncollapsedFLimit` (whole rows) and the slab
windows of limit rows (rows restricted to `Ioo a 0`).

* `NashSupportRow E τ₀ Y₀ P`: the row data of a pair `P` (a closed connected Ricci flow with its
  full heat kernel, a pole at the greatest time with `𝒩_{p,t₀}(τ₀) ≥ -Y₀`, and the point map).
* `NashTransferCoreStatement E` (**frozen core**): at a regular limit point below a later limit
  time, for every `ε > 0` there is `r > 0` such that for large `k`, `[t_k - r², t_k]` lies in the
  row domain and `𝒩_{x_k, t_k}(r²) ≥ -ε`.
* `NashTransferEntropyConvergenceStatement E` (**child**, `Thm_NN_in_limit` (a)).
* `NashTransferSmallScaleStatement E` (**child**, `Thm_NN_in_limit` (c) with
  `Thm_SS_dimension_bound_limit` (b)).
* `nashTransferCore_of_children`: the core over the two children.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair Bamler.MetricFlow
open Bamler.MetricFlow.SmoothConvergence
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open scoped Topology Manifold ContDiff
universe u uE
namespace RicciFlow.Bamler.Structure

variable (E : Type uE) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]

/-- **A noncollapsed support row.** The pair `P` over the ambient times `I` is the support pair
of the conjugate heat kernel based at the pole `p` (at the greatest time `t₀`) of a Ricci flow
`(M, (g_t)_{t ∈ D})` on a closed connected manifold modelled on `E`, with its full heat kernel
`K`; either the whole pair (`I = D`) or its restriction to `I ⊆ D`. The pole satisfies the
noncollapsing bound `𝒩_{p,t₀}(τ₀) ≥ -Y₀` (Bamler III, l.479 and l.4476). `point` is the map of
space-time points of `P` to `M`, specified through the two shapes. -/
structure NashSupportRow (τ₀ Y₀ : ℝ) {I : Set ℝ} (P : MetricFlowPair.{u} I) where
  /-- The closed manifold. -/
  M : Type u
  [topology : TopologicalSpace M]
  [charted : ChartedSpace E M]
  [smooth : IsManifold 𝓘(ℝ, E) ∞ M]
  [t2 : T2Space M]
  [compact : CompactSpace M]
  [connected : ConnectedSpace M]
  /-- The time domain. -/
  D : Set ℝ
  ordConnected : D.OrdConnected
  /-- The metrics. -/
  metric : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) M
  isRicciFlowOn : RicciFlow.Geometry.Flow.IsRicciFlowOn metric D
  /-- The full heat kernel. -/
  kernel : KernelFunction M
  isKernel : IsEvolvingHeatKernelOn metric D kernel
  /-- The pole time, the greatest time of the domain. -/
  top : ℝ
  isGreatest : IsGreatest D top
  /-- The pole. -/
  pole : M
  /-- The ambient times of `P` are times of the flow. -/
  ambient_subset : I ⊆ D
  /-- The noncollapsing time is a time of the flow. -/
  noncollapsed_mem : top - τ₀ ∈ D
  /-- The noncollapsing bound at the pole. -/
  noncollapsed : -Y₀ ≤ pointedNashEntropy metric kernel (top - τ₀) top pole
  /-- The point map. -/
  point : P.flow.SpaceTime → M
  /-- `P` is the support pair, or its restriction to `I`, and `point` is the inclusion. -/
  realize :
    (HEq P (MetricFlowPair.ofConjugateHeatFlowSupport
        ((metricFlowOfRicciFlowOn ordConnected isRicciFlowOn isKernel).conjugateHeatKernelOfGreatest
          isGreatest pole)) ∧
      ∀ (z : P.flow.SpaceTime) (z' : (MetricFlowPair.ofConjugateHeatFlowSupport
        ((metricFlowOfRicciFlowOn ordConnected isRicciFlowOn isKernel).conjugateHeatKernelOfGreatest
          isGreatest pole)).flow.SpaceTime), HEq z z' → point z = z'.point.val) ∨
    (P = (MetricFlowPair.ofConjugateHeatFlowSupport
        ((metricFlowOfRicciFlowOn ordConnected isRicciFlowOn isKernel).conjugateHeatKernelOfGreatest
          isGreatest pole)).restrict ambient_subset ∧
      ∀ (z : P.flow.SpaceTime) (z' : ((MetricFlowPair.ofConjugateHeatFlowSupport
        ((metricFlowOfRicciFlowOn ordConnected isRicciFlowOn isKernel).conjugateHeatKernelOfGreatest
          isGreatest pole)).restrict ambient_subset).flow.SpaceTime),
        HEq z z' → point z = z'.point.val)

attribute [instance] NashSupportRow.topology NashSupportRow.charted NashSupportRow.smooth
  NashSupportRow.t2 NashSupportRow.compact NashSupportRow.connected

/-- **The setting-free Nash-entropy transfer core, frozen** (Bamler III `Thm_NN_in_limit` (a),
(c), l.5245, with `Cor_RRstar_RR`, l.5264). In the standing assumptions of Bamler II,
Section 9.4, with `H_n`-concentration, let the rows be noncollapsed support rows. If `x_∞` is a
regular point of the limit strictly below some limit time and `x_k → x_∞` within the
correspondence, then for every `ε > 0` there is `r > 0` such that for large `k` the backward
window `[t_k - r², t_k]` lies in the row domain and `𝒩_{x_k, t_k}(r²) ≥ -ε`. -/
def NashTransferCoreStatement : Prop :=
  ∀ {I : Option ℕ → Set ℝ} (P : ∀ o, MetricFlowPair.{u} (I o)) {A : Set ℝ}
    (C : MetricFlow.Correspondence.{u, u} (fun o => (P o).flow) A) (W : Set ℝ),
    Setting P C W (bamlerHn (Module.finrank ℝ E)) →
    ∀ (τ₀ Y₀ : ℝ), 0 < τ₀ → ∀ ρ : ∀ k, NashSupportRow.{u} E τ₀ Y₀ (P (some k)),
    ∀ X : ∀ o, (P o).flow.SpaceTime, X none ∈ (P none).flow.regularPart →
      (∃ s ∈ I none, ((X none).time : ℝ) < s) →
      C.PointConvergesWithin (fun o => (X o).time) (fun o => (X o).point) W →
      ∀ ε : ℝ, 0 < ε → ∃ r : ℝ, 0 < r ∧ ∀ᶠ k in atTop,
        Icc (((X (some k)).time : ℝ) - r ^ 2) (X (some k)).time ⊆ (ρ k).D ∧
        -ε ≤ pointedNashEntropy (ρ k).metric (ρ k).kernel
          (((X (some k)).time : ℝ) - r ^ 2) (X (some k)).time ((ρ k).point (X (some k)))

/-- **Child (a): convergence of the pointed Nash entropies** (Bamler III `Thm_NN_in_limit` (a),
l.5251, proof l.5276–5302, along the whole sequence by `Cor_RRstar_RR`). In the core's setting,
if `t_∞ - r²` is a limit time with `ν_{x_∞; t_∞ - r²}(𝒮*) = 0` (eq. `eq_dnu_SS_0_condition`,
`𝒮*` the complement of `R*`, `smoothSet`) and `x_k → x_∞` within the correspondence, then the
rows' smooth entropies `𝒩_{x_k, t_k}(r²)` converge to the intrinsic `𝒩_{x_∞}(r²)`
(`limitPointedNash`).

*Why true.* This is the source proof: the noncollapsing at the poles and the convergence give a
uniform bound `𝒩_{x_k,t_k}(r²) ≥ -C` (`Lem_conv_P_star`, `Prop_NN_variation_bound`), hence
`f ≥ -C` and `∫ e^{-f/2} ≤ C` (`Prop_L_infty_HK_bound`, `Prop_int_ealphaf`); the smooth
convergence on `R*` (Bamler II, Theorem 9.21) and `ν(𝒮*) = 0` control the integrals. Only times
in `[t_∞ - r², t_k]` enter, so the restriction of the rows to a window is harmless; eventually
`t_k - r²` is a row time (left-openness and convergence on compact intervals). -/
def NashTransferEntropyConvergenceStatement : Prop :=
  ∀ {I : Option ℕ → Set ℝ} (P : ∀ o, MetricFlowPair.{u} (I o)) {A : Set ℝ}
    (C : MetricFlow.Correspondence.{u, u} (fun o => (P o).flow) A) (W : Set ℝ)
    (hS : Setting P C W (bamlerHn (Module.finrank ℝ E))) (hIn : ∀ o, (P o).times.Nontrivial),
    ∀ (τ₀ Y₀ : ℝ), 0 < τ₀ → ∀ ρ : ∀ k, NashSupportRow.{u} E τ₀ Y₀ (P (some k)),
    ∀ (X : ∀ o, (P o).flow.SpaceTime) (r : ℝ), 0 < r →
      ∀ hbase : ((X none).time : ℝ) - r ^ 2 ∈ (P none).times,
      C.PointConvergesWithin (fun o => (X o).time) (fun o => (X o).point) W →
      (P none).flow.kernel ⟨_, hbase⟩ (X none).time
          (show ((X none).time : ℝ) - r ^ 2 ≤ (X none).time from sub_le_self _ (sq_nonneg r))
          (X none).point
          {y | (⟨⟨_, hbase⟩, y⟩ : (P none).flow.SpaceTime) ∉
            smoothSet C W hS.ordConnected_times hIn hS.regularPartsCompatible'} = 0 →
      Tendsto (fun k => pointedNashEntropy (ρ k).metric (ρ k).kernel
          (((X (some k)).time : ℝ) - r ^ 2) (X (some k)).time ((ρ k).point (X (some k))))
        atTop (𝓝 (limitPointedNash (P none).flow (Module.finrank ℝ E) (X none) (r ^ 2)))

/-- **Child (c): small entropy at small good scales at regular points** (Bamler III
`Thm_NN_in_limit` (c), l.5256, with `Thm_SS_dimension_bound_limit` (b), l.4988, for which
`eq_dnu_SS_0_condition` holds for a.e. `r`). In the core's setting, at a regular limit point `z`
below a later limit time, for every `ε > 0` there is `r > 0` with `t(z) - r²` a limit time,
`ν_{z; t(z) - r²}(𝒮*) = 0`, and `𝒩_z(r²) ≥ -ε`.

*Why true.* By (c), `𝒩_z(r²) → 0` as `r ↘ 0` along the scales satisfying the null condition, and
these scales have full measure near `0`; `t(z) - r²` is a limit time for small `r` because the
limit time domain is a left-open interval. -/
def NashTransferSmallScaleStatement : Prop :=
  ∀ {I : Option ℕ → Set ℝ} (P : ∀ o, MetricFlowPair.{u} (I o)) {A : Set ℝ}
    (C : MetricFlow.Correspondence.{u, u} (fun o => (P o).flow) A) (W : Set ℝ)
    (hS : Setting P C W (bamlerHn (Module.finrank ℝ E))) (hIn : ∀ o, (P o).times.Nontrivial),
    ∀ (τ₀ Y₀ : ℝ), 0 < τ₀ → ∀ (_ : ∀ k, NashSupportRow.{u} E τ₀ Y₀ (P (some k))),
    ∀ z : (P none).flow.SpaceTime, z ∈ (P none).flow.regularPart →
      (∃ s ∈ I none, (z.time : ℝ) < s) →
      ∀ ε : ℝ, 0 < ε → ∃ r : ℝ, 0 < r ∧ ∃ hbase : (z.time : ℝ) - r ^ 2 ∈ (P none).times,
        (P none).flow.kernel ⟨_, hbase⟩ z.time
            (show (z.time : ℝ) - r ^ 2 ≤ z.time from sub_le_self _ (sq_nonneg r)) z.point
            {y | (⟨⟨_, hbase⟩, y⟩ : (P none).flow.SpaceTime) ∉
              smoothSet C W hS.ordConnected_times hIn hS.regularPartsCompatible'} = 0 ∧
        -ε ≤ limitPointedNash (P none).flow (Module.finrank ℝ E) z (r ^ 2)

variable {E}

/-- **The backward windows eventually lie in the row domains.** If `t_∞ - r²` is a limit time
and `x_k → x_∞` within the correspondence, then eventually `[t_k - r², t_k] ⊆ D_k`. -/
theorem NashSupportRow.eventually_Icc_subset {I : Option ℕ → Set ℝ}
    {P : ∀ o, MetricFlowPair.{u} (I o)} {A : Set ℝ}
    {C : MetricFlow.Correspondence.{u, u} (fun o => (P o).flow) A} {W : Set ℝ}
    (hS : Setting P C W (bamlerHn (Module.finrank ℝ E))) {τ₀ Y₀ : ℝ}
    (ρ : ∀ k, NashSupportRow.{u} E τ₀ Y₀ (P (some k))) (X : ∀ o, (P o).flow.SpaceTime)
    {r : ℝ} (hbase : ((X none).time : ℝ) - r ^ 2 ∈ (P none).times)
    (hconv : C.PointConvergesWithin (fun o => (X o).time) (fun o => (X o).point) W) :
    ∀ᶠ k in atTop, Icc (((X (some k)).time : ℝ) - r ^ 2) (X (some k)).time ⊆ (ρ k).D := by
  have hTt : Tendsto (fun k => ((X (some k)).time : ℝ)) atTop (𝓝 ((X none).time : ℝ)) :=
    ((Correspondence.pointConvergesWithin_iff _ _ _ _).1 hconv).1
  obtain ⟨s, hs, hslt⟩ := hS.leftOpen none _ ((P none).subset hbase)
  have hss : Icc s s ⊆ I none := by
    intro y hy
    rw [le_antisymm hy.2 hy.1]
    exact hs
  have hev1 : ∀ᶠ k in atTop, s ∈ I (some k) :=
    (hS.converges s s hss).2.1.mono fun k hk => hk.1 (left_mem_Icc.2 le_rfl)
  have hev2 : ∀ᶠ k in atTop, s < ((X (some k)).time : ℝ) - r ^ 2 :=
    (hTt.sub_const (r ^ 2)).eventually (lt_mem_nhds hslt)
  filter_upwards [hev1, hev2] with k hk hk2
  have hb : ((X (some k)).time : ℝ) ∈ (ρ k).D :=
    (ρ k).ambient_subset ((P (some k)).subset (X (some k)).time.2)
  have ha : ((X (some k)).time : ℝ) - r ^ 2 ∈ (ρ k).D :=
    (ρ k).ordConnected.out ((ρ k).ambient_subset hk) hb
      ⟨hk2.le, sub_le_self _ (sq_nonneg r)⟩
  exact (ρ k).ordConnected.out ha hb

/-- **The core, closed over children (a) and (c).** Child (c) at `ε/2` gives a good scale `r`;
child (a) at `r` makes the row entropies eventually `> -ε`. -/
theorem nashTransferCore_of_children
    (ha : NashTransferEntropyConvergenceStatement.{u} E)
    (hc : NashTransferSmallScaleStatement.{u} E) :
    NashTransferCoreStatement.{u} E := by
  intro I P A C W hS τ₀ Y₀ hτ₀ ρ X hreg htop hconv ε hε
  have hIn : ∀ o, (P o).times.Nontrivial := fun o =>
    hS.nontrivial_times o ⟨_, (X o).time.2⟩
  obtain ⟨r, hr, hbase, hnull, hN⟩ :=
    hc P C W hS hIn τ₀ Y₀ hτ₀ ρ (X none) hreg htop (ε / 2) (half_pos hε)
  refine ⟨r, hr, ?_⟩
  have hlim := ha P C W hS hIn τ₀ Y₀ hτ₀ ρ X r hr hbase hconv hnull
  have hlt : -ε < limitPointedNash (P none).flow (Module.finrank ℝ E) (X none) (r ^ 2) := by
    linarith
  filter_upwards [NashSupportRow.eventually_Icc_subset hS ρ X hbase hconv,
    hlim.eventually (lt_mem_nhds hlt)] with k hk hk2
  exact ⟨hk, hk2.le⟩

end RicciFlow.Bamler.Structure
