/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.RowSliceGenChartBallsKids
import RicciFlow.Bamler.Structure.LimitRowGlueFloorsCurvatureJet
import RicciFlow.Bamler.Structure.ConeLimitChartScalar
import RicciFlow.Bamler.Structure.LimitFromStrongSplittingChartMetricChildren
import RicciFlow.Bamler.Structure.ClosedPastThreeSplitRegularityNoExtension

/-! # The curvature-radius floor at the chart images of a dimension-`n` core

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, l.4552–4561 (`ψ_i^* g^i → g` in
`C^∞_loc`); Bamler II, arXiv v2 `synthflow31-arxiv-2.tex`, `Thm_smooth_convergence`
(Theorem 9.31, order `2`).

`rowSliceCoreChartRadiusGen'_proved` proves `RowSliceCoreChartRadiusStatementGen'`
(`RowSliceGenChartBallsKids.lean`) for every `n`, `k` and `Δ`, using only the fields of the core
and the regularity of the kernel slabs of split static rows; with
`rowSliceCoreChartBallsStatementGen'_of_radius` this proves `RowSliceCoreChartBallsStatementGen'`
(`rowSliceCoreChartBallsGen'_proved`).

*Proof.* Take the atlas chart `c` at `z` and `s > 0` with `B̄(c z, 2s) ⊆ c.target`.

* `mapCInfConvergence_gram_of_unitReads_genA`: the order-`p` metric convergence of the core on
  `[-η, η] × B̄(c z, 2s) × B̄(0,1)²` gives `C^∞` convergence of the Gram matrices
  `(τ, x) ↦ g_i(t_i + τ)(d(ψ_i ∘ c⁻¹) e_a, d(ψ_i ∘ c⁻¹) e_b)` on compacta of
  `(-η', η') × B(c z, 2s)`: affine slices through the unit vectors `e_a / L`, then the
  bilinear scaling by `L²` (`mapCPConvergenceOn_const_smul_genA`).
* `RowSliceCoreGen.exists_eventually_normSq_rm04_le_genA`: the limit two-jets are non-degenerate,
  so the row two-jets eventually have `rmNormJet ≤ B` (`eventually_rmNormJet_le`), and
  `|Rm_{g_i(t_i + τ)}|²(ψ_i(c⁻¹ x)) = rmNormJet` of the row two-jet
  (`normSq_rm04_eq_rmNormJet_of_det`, `dim = n`). The row Gram reads are jointly smooth because
  `[t_i - 1, t_i + 1]` is regular (`ClosedUnitRicciSource.rowMetricCoord_contDiffAt_genA`).
* `RowSliceCoreGen.exists_curvatureRadius_floor_genA`: the ball capture
  `RowSliceCoreGen.eventually_ball_subset_image` puts every row point within `r` of
  `ψ_i z` at time `t_i` in `ψ_i(c⁻¹ B̄(c z, s))`; so `ρ' = min r (min √θ A^{-1/2})`,
  `A = √(max B 0) + 1`, is an admissible parabolic radius.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry
open DifferentialGeometry.Integral.Measure DifferentialGeometry.CheegerGromovCompactness
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open scoped Manifold ContDiff Topology ENNReal
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected

/-! ## Generic helpers -/

/-- **Constant multiples preserve `C^p` convergence** on a set inside an open set on which the
maps are `C^p`. -/
theorem mapCPConvergenceOn_const_smul_genA {V W : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W] {U D : Set V} (hU : IsOpen U)
    (hDU : D ⊆ U) {p : ℕ} {f : ℕ → V → W} {f₀ : V → W}
    (hf : ∀ k, ContDiffOn ℝ p (f k) U) (hf₀ : ContDiffOn ℝ p f₀ U)
    (h : MapCPConvergenceOn D p f f₀) (a : ℝ) :
    MapCPConvergenceOn D p (fun k x => a • f k x) (fun x => a • f₀ x) := by
  intro ε hε
  have hpos : 0 < ‖a‖ + 1 := by positivity
  obtain ⟨k0, hk0⟩ := h (ε / (‖a‖ + 1)) (div_pos hε hpos)
  refine ⟨k0, fun k hk r hr x hx => ?_⟩
  have hcd : ContDiffAt ℝ r (fun y => f k y - f₀ y) x :=
    (((hf k).sub hf₀).contDiffAt (hU.mem_nhds (hDU hx))).of_le (by exact_mod_cast hr)
  have heq : (fun y => a • f k y - a • f₀ y) = fun y => a • (f k y - f₀ y) := by
    funext y
    rw [smul_sub]
  have h1 := hk0 k hk r hr x hx
  simp only [mapDerivNorm] at h1 ⊢
  rw [heq, iteratedFDeriv_const_smul_apply' hcd, norm_smul]
  have hne : ‖a‖ + 1 ≠ 0 := hpos.ne'
  calc ‖a‖ * ‖iteratedFDeriv ℝ r (fun y => f k y - f₀ y) x‖
      ≤ (‖a‖ + 1) * (ε / (‖a‖ + 1)) :=
        mul_le_mul (by linarith) h1 (norm_nonneg _) hpos.le
    _ = ε := by field_simp

/-- A bilinear form is quadratic under scaling of both arguments. -/
theorem bilin_smul_smul_genA {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (H : V →L[ℝ] V →L[ℝ] ℝ) (L : ℝ) (v w : V) : H (L • v) (L • w) = L ^ 2 • H v w := by
  simp only [map_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
  ring

open DifferentialGeometry.Analysis DifferentialGeometry.Tensor.Coordinates in
/-- **`C^∞` convergence of Gram matrices from convergence of the bilinear reads on unit
vectors.** If `F_n → F₀` at every order on a set `S` containing `(t, z, v, w)` for
`(t, z) ∈ U₀` and `‖v‖, ‖w‖ ≤ 1`, and the reads are quadratic under scaling of `(v, w)`, then
the Gram matrices `(t, z) ↦ F_n (t, z, eᵢ, eⱼ)` converge in `C^∞` on compacta of `U₀`. -/
theorem mapCInfConvergence_gram_of_unitReads_genA {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {U₀ : Set (ℝ × V)} (hU₀o : IsOpen U₀)
    {F : ℕ → ℝ × V × V × V → ℝ} {F₀ : ℝ × V × V × V → ℝ}
    (hFO : ∀ n, ContDiffOn ℝ ∞ (F n) ((fun x : ℝ × V × V × V => (x.1, x.2.1)) ⁻¹' U₀))
    (hF₀O : ContDiffOn ℝ ∞ F₀ ((fun x : ℝ × V × V × V => (x.1, x.2.1)) ⁻¹' U₀))
    {S : Set (ℝ × V × V × V)}
    (hS : ∀ q ∈ U₀, ∀ v w : V, ‖v‖ ≤ 1 → ‖w‖ ≤ 1 → (q.1, q.2, v, w) ∈ S)
    (hconv : ∀ p, MapCPConvergenceOn S p F F₀)
    (hhom : ∀ n (q : ℝ × V) (L : ℝ) (v w : V),
      F n (q.1, q.2, L • v, L • w) = L ^ 2 • F n (q.1, q.2, v, w))
    (hhom₀ : ∀ (q : ℝ × V) (L : ℝ) (v w : V),
      F₀ (q.1, q.2, L • v, L • w) = L ^ 2 • F₀ (q.1, q.2, v, w)) :
    MapCInfConvergenceOnCompacts U₀
      (fun n q (i j : Fin (Module.finrank ℝ V)) =>
        F n (q.1, q.2, chartModelBasis V i, chartModelBasis V j))
      (fun q (i j : Fin (Module.finrank ℝ V)) =>
        F₀ (q.1, q.2, chartModelBasis V i, chartModelBasis V j)) := by
  obtain ⟨L, hL⟩ : ∃ L : ℝ, L = ∑ i, ‖chartModelBasis V i‖ + 1 := ⟨_, rfl⟩
  have hL0 : 0 < L := by
    rw [hL]
    exact add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun i _ => norm_nonneg _) one_pos
  obtain ⟨e, he⟩ : ∃ e : Fin (Module.finrank ℝ V) → V,
      e = fun i => L⁻¹ • chartModelBasis V i := ⟨_, rfl⟩
  have hbe (i : Fin (Module.finrank ℝ V)) : chartModelBasis V i = L • e i := by
    rw [he]
    dsimp only
    rw [smul_smul, mul_inv_cancel₀ hL0.ne', one_smul]
  have hen (i : Fin (Module.finrank ℝ V)) : ‖e i‖ ≤ 1 := by
    rw [he]
    dsimp only
    rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hL0, inv_mul_le_iff₀ hL0, mul_one]
    have h1 := Finset.single_le_sum (f := fun j => ‖chartModelBasis V j‖)
      (fun j _ => norm_nonneg _) (Finset.mem_univ i)
    rw [hL]
    linarith
  obtain ⟨O, hO⟩ : ∃ O : Set (ℝ × V × V × V), O = (fun x => (x.1, x.2.1)) ⁻¹' U₀ := ⟨_, rfl⟩
  rw [← hO] at hFO hF₀O
  have hOo : IsOpen O := by
    rw [hO]
    exact hU₀o.preimage (continuous_fst.prodMk (continuous_fst.comp continuous_snd))
  have hmem (q : ℝ × V) (v w : V) (hq : q ∈ U₀) : (q.1, q.2, v, w) ∈ O := by
    rw [hO]
    exact hq
  have hent (n : ℕ) (v w : V) : ContDiffOn ℝ ∞ (fun q : ℝ × V => F n (q.1, q.2, v, w)) U₀ :=
    (hFO n).comp (contDiff_fst.prodMk (contDiff_snd.prodMk contDiff_const)).contDiffOn
      fun q hq => hmem q _ _ hq
  have hent₀ (v w : V) : ContDiffOn ℝ ∞ (fun q : ℝ × V => F₀ (q.1, q.2, v, w)) U₀ :=
    hF₀O.comp (contDiff_fst.prodMk (contDiff_snd.prodMk contDiff_const)).contDiffOn
      fun q hq => hmem q _ _ hq
  intro Q hQ hQU p
  let Λ : ℝ × V →L[ℝ] ℝ × V × V × V :=
    (ContinuousLinearMap.fst ℝ ℝ V).prod ((ContinuousLinearMap.snd ℝ ℝ V).prod 0)
  have hΛ : ‖Λ‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by
      simp [Λ, Prod.norm_def]
  have hentry (i j : Fin (Module.finrank ℝ V)) : MapCPConvergenceOn Q p
      (fun n (q : ℝ × V) => F n (q.1, q.2, chartModelBasis V i, chartModelBasis V j))
      (fun q => F₀ (q.1, q.2, chartModelBasis V i, chartModelBasis V j)) := by
    let a₀ : ℝ × V × V × V := (0, 0, e i, e j)
    have hΛa (q : ℝ × V) : Λ q + a₀ = (q.1, q.2, e i, e j) := by
      simp [Λ, a₀]
    have hD : ∀ y ∈ Q, Λ y + a₀ ∈ S ∩ O := fun y hy => by
      rw [hΛa]
      exact ⟨hS y (hQU hy) _ _ (hen i) (hen j), hmem y _ _ (hQU hy)⟩
    have hsl := ChartScalar.mapCPConvergenceOn_affine_slice hOo
      (fun n => ((hFO n).of_le ENat.LEInfty.out)) (hF₀O.of_le ENat.LEInfty.out) Λ hΛ a₀ hD
      (hconv p)
    simp only [hΛa] at hsl
    have hsm := mapCPConvergenceOn_const_smul_genA hU₀o hQU
      (fun n => (hent n (e i) (e j)).of_le ENat.LEInfty.out)
      ((hent₀ (e i) (e j)).of_le ENat.LEInfty.out) hsl (L ^ 2)
    have h1 : (fun n (q : ℝ × V) => F n (q.1, q.2, chartModelBasis V i, chartModelBasis V j)) =
        fun n q => L ^ 2 • F n (q.1, q.2, e i, e j) := by
      funext n q
      rw [hbe i, hbe j]
      exact hhom n q L (e i) (e j)
    have h2 : (fun q : ℝ × V => F₀ (q.1, q.2, chartModelBasis V i, chartModelBasis V j)) =
        fun q => L ^ 2 • F₀ (q.1, q.2, e i, e j) := by
      funext q
      rw [hbe i, hbe j]
      exact hhom₀ q L (e i) (e j)
    rw [h1, h2]
    exact hsm
  refine ChartScalar.mapCPConvergenceOn_pi hU₀o hQU
    (fun i => ChartScalar.mapCPConvergenceOn_pi hU₀o hQU
    (fun j => hentry i j) (fun j n => ?_) (fun j => ?_)) (fun i n => ?_) (fun i => ?_)
  · exact (hent n _ _).of_le ENat.LEInfty.out
  · exact (hent₀ _ _).of_le ENat.LEInfty.out
  · exact (contDiffOn_pi.2 fun j => hent n (chartModelBasis V i)
      (chartModelBasis V j)).of_le ENat.LEInfty.out
  · exact (contDiffOn_pi.2 fun j => hent₀ (chartModelBasis V i)
      (chartModelBasis V j)).of_le ENat.LEInfty.out

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The coordinate expression of a row metric is smooth at `(σ, z, v, w)` when `|σ| < 1`,
`[s - 1, s + 1]` is regular and `φ ∘ c.symm` is smooth at `z`; any chart dimension `n` (the
dimension-`n` copy of `ClosedUnitRicciSource.rowMetricCoord_contDiffAt`). -/
theorem ClosedUnitRicciSource.rowMetricCoord_contDiffAt_genA {n : ℕ}
    (X : ClosedUnitRicciSource.{u} E) {s : ℝ} (hreg : Icc (s - 1) (s + 1) ⊆ X.domain.regular)
    {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
    (φ : N → X.data.M) (c : OpenPartialHomeomorph N (EuclideanSpace ℝ (Fin n)))
    {y : ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)}
    (hy : y.1 ∈ Ioo (-1 : ℝ) 1)
    (hΦ : ContMDiffAt (𝓡 n) 𝓘(ℝ, E) ∞ (φ ∘ c.symm) y.2.1) :
    ContDiffAt ℝ ∞ (rowMetricCoord X.data.S.base.metric s φ c) y := by
  have hflow := isRicciFlowOn_of_isOpen_subset_regular X.data.isSolution
    (isOpen_Ioo (a := s - 1) (b := s + 1)) (Ioo_subset_Icc_self.trans hreg)
  have hJ : Ioo (s - 1) (s + 1) ×ˢ (univ : Set X.data.M) ∈
      𝓝 (s + y.1, (φ ∘ c.symm) y.2.1) :=
    prod_mem_nhds (Ioo_mem_nhds (by linarith [hy.1]) (by linarith [hy.2])) univ_mem
  have hH := chartMetricTensorFamily_contDiffAt X.data.S.base.metric s (φ ∘ c.symm)
    (y.1, y.2.1) (hflow.metric_local_extension.contMDiffOn.contMDiffAt hJ) hΦ
  have hpr : ContDiffAt ℝ ∞ (fun y : ℝ × EuclideanSpace ℝ (Fin n) ×
      EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) => (y.1, y.2.1)) y :=
    (contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd)).contDiffAt
  have hR := ((hH.comp y hpr).clm_apply
    (contDiff_fst.comp (contDiff_snd.comp contDiff_snd)).contDiffAt).clm_apply
    (contDiff_snd.comp (contDiff_snd.comp contDiff_snd)).contDiffAt
  exact hR

/-! ## The curvature bound on a chart ball -/

open DifferentialGeometry.Analysis DifferentialGeometry.Tensor.Coordinates in
/-- **`|Rm|²` of the rows is eventually bounded on a chart ball** (Theorem 9.31 at order `2`).
For a dimension-`n` core `P`, an atlas chart `c` and `B̄(y₀, 2s) ⊆ c.target`, there are
`θ > 0` and `B` with `|Rm_{g_i(t_i + τ)}|²(ψ_i(c⁻¹ x)) ≤ B` for `|τ| ≤ θ`, `x ∈ B̄(y₀, s)` and
large `i`, when the rows are regular on `[t_i - 1, t_i + 1]`. -/
theorem RowSliceCoreGen.exists_eventually_normSq_rm04_le_genA {n : ℕ}
    [NeZero (Module.finrank ℝ E)] (hdim : Module.finrank ℝ E = n)
    {X : ℕ → ClosedUnitRicciSource.{u} E} {h : ∀ i, (X i).HasRegularKernelSlab} {φ : ℕ → ℕ}
    {R : MetricFlowPair.{u} (Iic (0 : ℝ))}
    {C : MetricFlow.Correspondence.{u, u} (fun o => (rowSlabFamily X h φ R o).flow)
      (Iic (0 : ℝ))} {t : ℕ → ℝ} {a : ℝ} (P : RowSliceCoreGen n X h φ R C t a)
    (hreg : ∀ i, Icc (t i - 1) (t i + 1) ⊆ (X i).domain.regular)
    (c : OpenPartialHomeomorph P.Limit (EuclideanSpace ℝ (Fin n)))
    (hc : c ∈ atlas (EuclideanSpace ℝ (Fin n)) P.Limit) {y₀ : EuclideanSpace ℝ (Fin n)}
    {s : ℝ} (hs : 0 < s) (hsub : Metric.closedBall y₀ (2 * s) ⊆ c.target) :
    ∃ θ : ℝ, 0 < θ ∧ ∃ B : ℝ, ∀ᶠ i in atTop, ∀ τ ∈ Icc (-θ) θ,
      ∀ x ∈ Metric.closedBall y₀ s,
        normSq0S ((X (φ (P.κ i))).data.S.base.metric (t (φ (P.κ i)) + τ))
          (P.chart i (c.symm x)) 4
          (metricRm04At ((X (φ (P.κ i))).data.S.base.metric (t (φ (P.κ i)) + τ))
            (P.chart i (c.symm x))) ≤ B := by
  have hcs : ContMDiffOn (𝓡 n) (𝓡 n) ∞ c.symm c.target :=
    contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas hc)
  have hmd : c.MDifferentiable (𝓡 n) (𝓡 n) := mdifferentiable_of_mem_atlas hc
  have hdimV : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = Module.finrank ℝ E := by
    rw [finrank_euclideanSpace_fin, hdim]
  -- the metric convergence on `B̄(y₀, 2s)`
  obtain ⟨η, hη, hconv⟩ := P.metric_converges c hc _ hsub (isCompact_closedBall _ _)
  obtain ⟨η', hη'⟩ : ∃ η' : ℝ, η' = min η (1 / 2) := ⟨_, rfl⟩
  have hη'0 : 0 < η' := by
    rw [hη']
    exact lt_min hη (by norm_num)
  have hη'η : η' ≤ η := by
    rw [hη']
    exact min_le_left _ _
  have hη'1 : η' ≤ 1 / 2 := by
    rw [hη']
    exact min_le_right _ _
  -- the exhaustion index
  have hK2 : IsCompact (c.symm '' Metric.closedBall y₀ (2 * s)) :=
    (isCompact_closedBall _ _).image_of_continuousOn (hcs.continuousOn.mono hsub)
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 (P.exhausts _ hK2)
  have hdom : ∀ i, N₀ ≤ i → ∀ y ∈ Metric.closedBall y₀ (2 * s), c.symm y ∈ P.domain i :=
    fun i hi y hy => hN₀ i hi ⟨y, hy, rfl⟩
  -- the open set `U₀` and the compact set `K'`
  obtain ⟨U₀, hU₀⟩ : ∃ U₀ : Set (ℝ × EuclideanSpace ℝ (Fin n)),
      U₀ = Ioo (-η') η' ×ˢ Metric.ball y₀ (2 * s) := ⟨_, rfl⟩
  have hU₀o : IsOpen U₀ := by
    rw [hU₀]
    exact isOpen_Ioo.prod Metric.isOpen_ball
  obtain ⟨K', hK'⟩ : ∃ K' : Set (ℝ × EuclideanSpace ℝ (Fin n)),
      K' = Icc (-(η' / 2)) (η' / 2) ×ˢ Metric.closedBall y₀ s := ⟨_, rfl⟩
  have hK'c : IsCompact K' := by
    rw [hK']
    exact isCompact_Icc.prod (isCompact_closedBall _ _)
  have hK'U₀ : K' ⊆ U₀ := by
    rw [hK', hU₀]
    rintro q ⟨hq1, hq2⟩
    exact ⟨⟨by linarith [hq1.1], by linarith [hq1.2]⟩,
      Metric.closedBall_subset_ball (by linarith) hq2⟩
  have hOsub : ∀ x : ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ×
      EuclideanSpace ℝ (Fin n), (x.1, x.2.1) ∈ U₀ →
      x.1 ∈ Ioo (-1 : ℝ) 1 ∧ x.2.1 ∈ Metric.closedBall y₀ (2 * s) := by
    intro x hx
    rw [hU₀] at hx
    obtain ⟨hx1, hx2⟩ := hx
    have h1 : x.1 ∈ Ioo (-η') η' := hx1
    have h2 : x.2.1 ∈ Metric.ball y₀ (2 * s) := hx2
    exact ⟨⟨by linarith [h1.1], by linarith [h1.2]⟩, Metric.ball_subset_closedBall h2⟩
  -- the row and limit reads
  obtain ⟨F, hF⟩ : ∃ F : ℕ → ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ×
      EuclideanSpace ℝ (Fin n) → ℝ, F = fun m =>
        rowMetricCoord (X (φ (P.κ (m + N₀)))).data.S.base.metric (t (φ (P.κ (m + N₀))))
          (P.chart (m + N₀)) c := ⟨_, rfl⟩
  obtain ⟨F₀, hF₀⟩ : ∃ F₀ : ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ×
      EuclideanSpace ℝ (Fin n) → ℝ, F₀ = limitMetricCoord P.metric c := ⟨_, rfl⟩
  have hFs : ∀ m, ContDiffOn ℝ ∞ (F m) ((fun x : ℝ × EuclideanSpace ℝ (Fin n) ×
      EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) => (x.1, x.2.1)) ⁻¹' U₀) := by
    intro m x hx
    obtain ⟨hx1, hx2⟩ := hOsub x hx
    have hT : x.2.1 ∈ c.target := hsub hx2
    have hD := hdom (m + N₀) (Nat.le_add_left _ _) _ hx2
    have hΦ : ContMDiffAt (𝓡 n) 𝓘(ℝ, E) ∞ (P.chart (m + N₀) ∘ c.symm) x.2.1 :=
      ((P.chart_smooth (m + N₀)).contMDiffAt ((P.domain_open (m + N₀)).mem_nhds hD)).comp
        x.2.1 ((hcs x.2.1 hT).contMDiffAt (c.open_target.mem_nhds hT))
    rw [hF]
    exact ((X (φ (P.κ (m + N₀)))).rowMetricCoord_contDiffAt_genA (hreg _) _ c hx1
      hΦ).contDiffWithinAt
  have hB₀ : ContDiffOn ℝ ∞ (pullbackMetricCoefficients P.metric c.symm) c.target :=
    contDiffOn_pullback_metric_coefficients _ c.open_target hcs
  have hF₀s : ContDiffOn ℝ ∞ F₀ ((fun x : ℝ × EuclideanSpace ℝ (Fin n) ×
      EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) => (x.1, x.2.1)) ⁻¹' U₀) := by
    rw [hF₀]
    have h1 := (hB₀.comp (contDiff_fst.comp contDiff_snd).contDiffOn
      (s := (fun x : ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ×
        EuclideanSpace ℝ (Fin n) => (x.1, x.2.1)) ⁻¹' U₀)
      fun x hx => hsub (hOsub x hx).2).clm_apply
      ((contDiff_fst.comp (contDiff_snd.comp contDiff_snd)).contDiffOn)
    exact h1.clm_apply ((contDiff_snd.comp (contDiff_snd.comp contDiff_snd)).contDiffOn)
  have hhom : ∀ m (q : ℝ × EuclideanSpace ℝ (Fin n)) (L : ℝ) (v w : EuclideanSpace ℝ (Fin n)),
      F m (q.1, q.2, L • v, L • w) = L ^ 2 • F m (q.1, q.2, v, w) := by
    intro m q L v w
    rw [hF]
    exact bilin_smul_smul_genA (pullbackMetricCoefficients
      ((X (φ (P.κ (m + N₀)))).data.S.base.metric (t (φ (P.κ (m + N₀))) + q.1))
      (P.chart (m + N₀) ∘ c.symm) q.2) L v w
  have hhom₀ : ∀ (q : ℝ × EuclideanSpace ℝ (Fin n)) (L : ℝ) (v w : EuclideanSpace ℝ (Fin n)),
      F₀ (q.1, q.2, L • v, L • w) = L ^ 2 • F₀ (q.1, q.2, v, w) := by
    intro q L v w
    rw [hF₀]
    exact bilin_smul_smul_genA (pullbackMetricCoefficients P.metric c.symm q.2) L v w
  have hS : ∀ q ∈ U₀, ∀ v w : EuclideanSpace ℝ (Fin n), ‖v‖ ≤ 1 → ‖w‖ ≤ 1 →
      (q.1, q.2, v, w) ∈ Icc (-η) η ×ˢ (Metric.closedBall y₀ (2 * s) ×ˢ
        (Metric.closedBall 0 1 ×ˢ Metric.closedBall 0 1)) := by
    intro q hq v w hv hw
    rw [hU₀] at hq
    obtain ⟨hq1, hq2⟩ := hq
    refine ⟨?_, ?_, ?_, ?_⟩
    · change q.1 ∈ Icc (-η) η
      exact ⟨by linarith [hq1.1], by linarith [hq1.2]⟩
    · change q.2 ∈ Metric.closedBall y₀ (2 * s)
      exact Metric.ball_subset_closedBall hq2
    · change v ∈ Metric.closedBall 0 1
      exact mem_closedBall_zero_iff.2 hv
    · change w ∈ Metric.closedBall 0 1
      exact mem_closedBall_zero_iff.2 hw
  have hconvF : ∀ p, MapCPConvergenceOn (Icc (-η) η ×ˢ (Metric.closedBall y₀ (2 * s) ×ˢ
      (Metric.closedBall 0 1 ×ˢ Metric.closedBall 0 1))) p F F₀ := by
    intro p
    rw [hF, hF₀]
    exact (hconv p).comp_subseq (φ := fun m => m + N₀) fun a b hab => Nat.add_lt_add_right hab N₀
  have hGconv := mapCInfConvergence_gram_of_unitReads_genA hU₀o hFs hF₀s hS hconvF hhom hhom₀
  -- smoothness of the Gram matrices on `U₀`
  have hmemO : ∀ (q : ℝ × EuclideanSpace ℝ (Fin n)) (v w : EuclideanSpace ℝ (Fin n)),
      q ∈ U₀ → (q.1, q.2, v, w) ∈ (fun x : ℝ × EuclideanSpace ℝ (Fin n) ×
        EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) => (x.1, x.2.1)) ⁻¹' U₀ :=
    fun q _ _ hq => hq
  have hGs : ∀ m, ContDiffOn ℝ ∞ (fun (q : ℝ × EuclideanSpace ℝ (Fin n))
      (i j : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)))) =>
      F m (q.1, q.2, chartModelBasis (EuclideanSpace ℝ (Fin n)) i,
        chartModelBasis (EuclideanSpace ℝ (Fin n)) j)) U₀ := fun m =>
    contDiffOn_pi.2 fun i => contDiffOn_pi.2 fun j =>
      (hFs m).comp (contDiff_fst.prodMk (contDiff_snd.prodMk contDiff_const)).contDiffOn
        fun q hq => hmemO q _ _ hq
  have hG₀s : ContDiffOn ℝ ∞ (fun (q : ℝ × EuclideanSpace ℝ (Fin n))
      (i j : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)))) =>
      F₀ (q.1, q.2, chartModelBasis (EuclideanSpace ℝ (Fin n)) i,
        chartModelBasis (EuclideanSpace ℝ (Fin n)) j)) U₀ :=
    contDiffOn_pi.2 fun i => contDiffOn_pi.2 fun j =>
      hF₀s.comp (contDiff_fst.prodMk (contDiff_snd.prodMk contDiff_const)).contDiffOn
        fun q hq => hmemO q _ _ hq
  -- non-degeneracy of the limit jets
  have hd₀ : ∀ q ∈ K', (Matrix.of (jet2 (fun y (i j : Fin (Module.finrank ℝ
      (EuclideanSpace ℝ (Fin n)))) => F₀ ((q.1, y).1, (q.1, y).2,
        chartModelBasis (EuclideanSpace ℝ (Fin n)) i,
        chartModelBasis (EuclideanSpace ℝ (Fin n)) j)) q.2).1).det ≠ 0 := by
    intro q hq
    rw [hK'] at hq
    obtain ⟨-, hq2⟩ := hq
    have hq2' : q.2 ∈ c.target := hsub (Metric.closedBall_subset_closedBall (by linarith) hq2)
    have hG : (fun y (i j : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)))) =>
        F₀ ((q.1, y).1, (q.1, y).2, chartModelBasis (EuclideanSpace ℝ (Fin n)) i,
          chartModelBasis (EuclideanSpace ℝ (Fin n)) j)) =
        coefficientGram (pullbackMetricCoefficients P.metric c.symm) := by
      funext y i j
      rw [hF₀]
      rfl
    rw [hG]
    exact ChartScalar.det_coefficientGram_ne_zero' fun v hv =>
      pullbackMetricCoefficients_pos P.metric (hmd.symm.mfderiv_injective hq2') hv
  obtain ⟨B, n₀, hn₀⟩ := eventually_rmNormJet_le hU₀o hK'c hK'U₀ hGs hG₀s hGconv hd₀
  refine ⟨η' / 2, half_pos hη'0, B, eventually_atTop.2 ⟨n₀ + N₀, fun i hi τ hτ x hx => ?_⟩⟩
  obtain ⟨m, rfl⟩ : ∃ m, i = m + N₀ := ⟨i - N₀, by omega⟩
  have hqK : (τ, x) ∈ K' := by
    rw [hK']
    exact ⟨hτ, hx⟩
  obtain ⟨hdet, hle⟩ := hn₀ m (by omega) (τ, x) hqK
  have hsl : ∀ y ∈ Metric.ball y₀ (2 * s), (τ, y) ∈ U₀ := fun y hy => by
    rw [hU₀]
    exact ⟨show τ ∈ Ioo (-η') η' from ⟨by linarith [hτ.1], by linarith [hτ.2]⟩, hy⟩
  have hxb : x ∈ Metric.ball y₀ (2 * s) := Metric.closedBall_subset_ball (by linarith) hx
  have hGψ : coefficientGram (pullbackMetricCoefficients
      ((X (φ (P.κ (m + N₀)))).data.S.base.metric (t (φ (P.κ (m + N₀))) + τ))
      (P.chart (m + N₀) ∘ c.symm)) =
      fun y (i j : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)))) =>
        F m (τ, y, chartModelBasis (EuclideanSpace ℝ (Fin n)) i,
          chartModelBasis (EuclideanSpace ℝ (Fin n)) j) := by
    funext y i j
    rw [hF]
    rfl
  have hGc : ContinuousOn (fun y (i j : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)))) =>
      F m (τ, y, chartModelBasis (EuclideanSpace ℝ (Fin n)) i,
        chartModelBasis (EuclideanSpace ℝ (Fin n)) j)) (Metric.ball y₀ (2 * s)) :=
    (hGs m).continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
      fun y hy => hsl y hy
  have hψs : ContMDiffOn (𝓡 n) 𝓘(ℝ, E) ∞ (P.chart (m + N₀) ∘ c.symm)
      (Metric.ball y₀ (2 * s)) :=
    (P.chart_smooth (m + N₀)).comp (hcs.mono fun y hy => hsub (Metric.ball_subset_closedBall hy))
      fun y hy => hdom _ (Nat.le_add_left _ _) y (Metric.ball_subset_closedBall hy)
  have hrow := normSq_rm04_eq_rmNormJet_of_det _ Metric.isOpen_ball hGψ hGc hψs hdimV hxb hdet
  exact hrow.trans_le hle

/-! ## The curvature-radius floor -/

open DifferentialGeometry.Analysis.Parabolic in
/-- **The curvature-radius floor at the chart images of a core.** For a dimension-`n` core `P`
whose rows are regular on `[t_i - 1, t_i + 1]`, every `z` has `ρ' > 0` with
`r_Rm(ψ_i z, t_i) ≥ ρ'` for large `i`. -/
theorem RowSliceCoreGen.exists_curvatureRadius_floor_genA {n : ℕ}
    [NeZero (Module.finrank ℝ E)] (hdim : Module.finrank ℝ E = n)
    {X : ℕ → ClosedUnitRicciSource.{u} E} {h : ∀ i, (X i).HasRegularKernelSlab} {φ : ℕ → ℕ}
    {R : MetricFlowPair.{u} (Iic (0 : ℝ))}
    {C : MetricFlow.Correspondence.{u, u} (fun o => (rowSlabFamily X h φ R o).flow)
      (Iic (0 : ℝ))} {t : ℕ → ℝ} {a : ℝ} (P : RowSliceCoreGen n X h φ R C t a)
    (hreg : ∀ i, Icc (t i - 1) (t i + 1) ⊆ (X i).domain.regular) (z : P.Limit) :
    ∃ ρ' : ℝ, 0 < ρ' ∧ ∀ᶠ i in atTop,
      ENNReal.ofReal ρ' ≤
        curvatureRadius (X (φ (P.κ i))).data.S (P.chart i z) (t (φ (P.κ i))) := by
  set c := chartAt (EuclideanSpace ℝ (Fin n)) z
  have hc : c ∈ atlas (EuclideanSpace ℝ (Fin n)) P.Limit := chart_mem_atlas _ z
  have hzs : z ∈ c.source := mem_chart_source _ z
  obtain ⟨ε, hε, hεT⟩ := Metric.isOpen_iff.mp c.open_target _ (c.map_source hzs)
  have hs : 0 < ε / 4 := by linarith
  have hsub : Metric.closedBall (c z) (2 * (ε / 4)) ⊆ c.target :=
    (Metric.closedBall_subset_ball (by linarith)).trans hεT
  obtain ⟨θ, hθ, B, hB⟩ := P.exists_eventually_normSq_rm04_le_genA hdim hreg c hc hs hsub
  -- the ball capture inside `c⁻¹ B̄(c z, ε/4)`
  have hN : c.source ∩ c ⁻¹' Metric.closedBall (c z) (ε / 4) ∈ 𝓝 z :=
    Filter.inter_mem (c.open_source.mem_nhds hzs)
      ((c.continuousAt hzs).preimage_mem_nhds (Metric.closedBall_mem_nhds _ hs))
  obtain ⟨r, hr, hcap⟩ := P.eventually_ball_subset_image hdim z hN
  -- the radius
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = Real.sqrt (max B 0) + 1 := ⟨_, rfl⟩
  have hA0 : 0 < A := by
    rw [hA]
    positivity
  obtain ⟨ρ', hρ'⟩ : ∃ ρ' : ℝ, ρ' = min r (min (Real.sqrt θ) (Real.sqrt A)⁻¹) := ⟨_, rfl⟩
  have hρ'0 : 0 < ρ' := by
    rw [hρ']
    exact lt_min hr (lt_min (Real.sqrt_pos.2 hθ) (inv_pos.2 (Real.sqrt_pos.2 hA0)))
  have hρr : ρ' ≤ r := by
    rw [hρ']
    exact min_le_left _ _
  have hρθ : ρ' ^ 2 ≤ θ := by
    have h1 : ρ' ≤ Real.sqrt θ := by
      rw [hρ']
      exact (min_le_right _ _).trans (min_le_left _ _)
    calc ρ' ^ 2 ≤ Real.sqrt θ ^ 2 := pow_le_pow_left₀ hρ'0.le h1 2
      _ = θ := Real.sq_sqrt hθ.le
  have hρA : A ≤ ρ'⁻¹ ^ 2 := by
    have h1 : ρ' ≤ (Real.sqrt A)⁻¹ := by
      rw [hρ']
      exact (min_le_right _ _).trans (min_le_right _ _)
    have h2 : Real.sqrt A ≤ ρ'⁻¹ := by
      rw [le_inv_comm₀ (Real.sqrt_pos.2 hA0) hρ'0]
      exact h1
    calc A = Real.sqrt A ^ 2 := (Real.sq_sqrt hA0.le).symm
      _ ≤ ρ'⁻¹ ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h2 2
  refine ⟨ρ', hρ'0, ?_⟩
  filter_upwards [hB, hcap] with i hiB hicap
  apply IsParabolicBoundRadius.le_radius
  refine And.intro hρ'0 ?_
  intro s' _ hst y hy
  obtain ⟨w, hwN, -, rfl⟩ := hicap y (hy.trans_le (ENNReal.ofReal_le_ofReal hρr))
  obtain ⟨hws, hwb⟩ := hwN
  have hτ : s' - t (φ (P.κ i)) ∈ Icc (-θ) θ := by
    have h1 := abs_le.1 (hst.trans hρθ)
    exact ⟨by linarith [h1.1], by linarith [h1.2]⟩
  have hb := hiB _ hτ (c w) hwb
  have hs' : t (φ (P.κ i)) + (s' - t (φ (P.κ i))) = s' := by ring
  rw [hs', c.left_inv hws] at hb
  change Real.sqrt (normSq0S ((X (φ (P.κ i))).data.S.base.metric s') (P.chart i w) 4
    (metricRm04 ((X (φ (P.κ i))).data.S.base.metric s') (P.chart i w))) ≤ ρ'⁻¹ ^ 2
  rw [metricRm04_apply]
  have hsq : Real.sqrt (normSq0S ((X (φ (P.κ i))).data.S.base.metric s') (P.chart i w) 4
      (metricRm04At ((X (φ (P.κ i))).data.S.base.metric s') (P.chart i w))) ≤
      Real.sqrt (max B 0) := Real.sqrt_le_sqrt (hb.trans (le_max_left _ _))
  linarith

/-! ## The statements -/

/-- **`RowSliceCoreChartRadiusStatementGen'`, proved**, for every `n`, `k` and `Δ`: the rows of
split static rows with pole time `0` are regular on `[t_i - 1, t_i + 1] ⊆ [-3, 0]`
(`kernelStart ≤ -δ⁻¹ ≤ -4`), and `RowSliceCoreGen.exists_curvatureRadius_floor_genA`
applies. -/
theorem rowSliceCoreChartRadiusGen'_proved {n k Δ : ℕ} :
    RowSliceCoreChartRadiusStatementGen'.{u} E n k Δ := by
  intro hdim hn _ _ _ δ _ hrows htime _ _ _ _ _ _ _ _ _ _ _ _ _ hage _ _ _ P z
  let _ : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  refine P.exists_curvatureRadius_floor_genA hdim (fun i => ?_) z
  have hreg := hrows.regular i
  have hks := hrows.kernel_start i
  have hδ := hrows.tolerance_le i
  have hδ0 := hrows.tolerance_pos i
  have hti := hage i
  rw [htime i] at hreg hks hti
  simp only [splittingStart, one_pow, mul_one] at hks
  have h4 : (4 : ℝ) ≤ (δ i)⁻¹ := by
    rw [le_inv_comm₀ (by norm_num) hδ0]
    linarith [show (4 : ℝ)⁻¹ = 1 / 4 by norm_num]
  have hti1 := hti.1
  have hti2 := hti.2
  refine (Icc_subset_Icc ?_ ?_).trans hreg
  · linarith
  · linarith

/-- **`RowSliceCoreChartBallsStatementGen'`, proved**, for every `n`, `k` and `Δ`. -/
theorem rowSliceCoreChartBallsGen'_proved {n k Δ : ℕ} :
    RowSliceCoreChartBallsStatementGen'.{u} E n k Δ :=
  rowSliceCoreChartBallsStatementGen'_of_radius rowSliceCoreChartRadiusGen'_proved

end RicciFlow.Bamler.Structure
