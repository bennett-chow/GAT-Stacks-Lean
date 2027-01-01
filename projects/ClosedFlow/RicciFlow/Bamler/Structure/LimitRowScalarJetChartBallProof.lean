/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.WeakBckwdsDevWAFrontier

/-! # The scalar-curvature jet on a coordinate ball of `ℛ*` (R-ball, job J324)

Bamler II, arXiv v2 `synthflow31-arxiv-2.tex`, Theorem 9.31 (`Thm_smooth_convergence`);
Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, `eq_q_infty_idenitities` (l.5753).

The port of `LimitRowKernelJetChartBallProof` with the scalar curvature `R` for the kernel and
no density step. On a coordinate ball `B̄(w, ε)` with `B(w, 2ε)` in the chart region of `ℛ*`,
with `Ψ_k = lrstRead (D.map k) p_k c c'` and `Φ_k(q) = R_k(Ψ_k q, T + q.1)`:

* `LimitRow.fderiv_scalarRead` (proved): the chain rule
  `DΦ_k(τ, u) = τ ∂_u R + d_xR(dΨ_k(τ, u))`, from the joint smoothness of `R` on the row slab
  (`LimitRow.scalar_contMDiffOn`);
* `LimitRowScalarChartReadC1Statement` (child, **open**): `|Φ_k| ≤ C₀` and `‖DΦ_k‖ ≤ C₁`
  eventually on `B̄(w, ε)`; this replaces `density_joint` of the kernel proof;
* the transfer (proved, step 4 of the kernel proof): `chartLower` bounds `d_xR` in the norm of
  `g(T + σ)` and `chartField` with `δ = 1` gives `∂_u R = DΦ_k(1, X)`.

Corollaries: (R-space), (R-time) and hDevWA over the child in place of R-ball.

No WC1, WC2, PW-*, K′, D, D-K, K1, `LemWeakBckwdsPseudo`, SC or FX statement, no `hstar`, B1 or
`NashRowOriginalRadius*` is an input of the child or of the R-ball proof.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Manifold DifferentialGeometry
open DifferentialGeometry.Geometry DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.Curvature
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open RicciFlow.Geometry
open scoped Manifold ContDiff Topology

universe u uE

namespace RicciFlow.Bamler.Structure

attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected
attribute [-instance] DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedAddCommGroup

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## The chain rule for the scalar curvature along a space-time map -/

/-- **The chain rule for the scalar curvature along a space-time map.** For `Ψ : ℝ × ℝ^d → M`
into a row, differentiable at `q` with `q.1 ∈ (shiftStart, 0)`, the read
`q' ↦ R(Ψ q', T + q'.1)` is differentiable at `q` with derivative
`(τ, v) ↦ τ · ∂_u R(Ψ q, T + u) + d_xR(dΨ_q(τ, v))`. -/
theorem LimitRow.fderiv_scalarRead {Y : ℝ} (Z₀ : LimitRow.{u} E Y) {d : ℕ}
    {Ψ : ℝ × EuclideanSpace ℝ (Fin d) → Z₀.M} {q : ℝ × EuclideanSpace ℝ (Fin d)}
    (hΨ : MDifferentiableAt 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin d)) 𝓘(ℝ, E) Ψ q)
    (hlo : Z₀.shiftStart < q.1) (hhi : q.1 < 0) :
    DifferentiableAt ℝ (fun q' : ℝ × EuclideanSpace ℝ (Fin d) =>
        metricScalarAt (Z₀.S.base.metric (Z₀.T + q'.1)) (Ψ q')) q ∧
      ∀ (τ : ℝ) (v : EuclideanSpace ℝ (Fin d)),
        fderiv ℝ (fun q' : ℝ × EuclideanSpace ℝ (Fin d) =>
            metricScalarAt (Z₀.S.base.metric (Z₀.T + q'.1)) (Ψ q')) q (τ, v) =
          τ * deriv (fun u => metricScalarAt (Z₀.S.base.metric (Z₀.T + u)) (Ψ q)) q.1 +
            mvfderiv 𝓘(ℝ, E) (fun x' => metricScalarAt (Z₀.S.base.metric (Z₀.T + q.1)) x')
              (Ψ q) (mfderiv 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin d)) 𝓘(ℝ, E) Ψ q (τ, v)) := by
  have hlo' : splittingStart Z₀.T Z₀.tolerance 1 < Z₀.T + q.1 := by
    have := Z₀.shiftStart_eq
    linarith
  have hRs : ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞
      (fun s : ℝ × Z₀.M => metricScalarAt (Z₀.S.base.metric s.1) s.2) (Z₀.T + q.1, Ψ q) :=
    Z₀.scalar_contMDiffOn.contMDiffAt
      (prod_mem_nhds (Icc_mem_nhds hlo' (by linarith)) univ_mem)
  have hRd := hRs.mdifferentiableAt (by simp)
  have h1 : HasMFDerivAt 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin d)) 𝓘(ℝ, ℝ)
      (fun q' : ℝ × EuclideanSpace ℝ (Fin d) => Z₀.T + q'.1) q
      (ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin d))) :=
    hasMFDerivAt_iff_hasFDerivAt.2 (hasFDerivAt_fst.const_add Z₀.T)
  have hcomp := hRd.hasMFDerivAt.comp q (h1.prodMk hΨ.hasMFDerivAt)
  have hF : HasFDerivAt (fun q' : ℝ × EuclideanSpace ℝ (Fin d) =>
      metricScalarAt (Z₀.S.base.metric (Z₀.T + q'.1)) (Ψ q')) _ q :=
    hasMFDerivAt_iff_hasFDerivAt.1 hcomp
  refine ⟨hF.differentiableAt, fun τ v => ?_⟩
  have hpair : ContMDiffAt 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) ∞
      (fun s : ℝ => ((s, Ψ q) : ℝ × Z₀.M)) (Z₀.T + q.1) :=
    (contDiff_id.contMDiff.prodMk contMDiff_const).contMDiffAt
  have hfs : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞
      ((fun s : ℝ × Z₀.M => metricScalarAt (Z₀.S.base.metric s.1) s.2) ∘
        (fun s : ℝ => ((s, Ψ q) : ℝ × Z₀.M))) (Z₀.T + q.1) :=
    ContMDiffAt.comp (Z₀.T + q.1) hRs hpair
  have hfd : DifferentiableAt ℝ (fun s => metricScalarAt (Z₀.S.base.metric s) (Ψ q))
      (Z₀.T + q.1) :=
    (contMDiffAt_iff_contDiffAt.1 hfs).differentiableAt (by simp)
  have hd : HasDerivAt (fun s => metricScalarAt (Z₀.S.base.metric s) (Ψ q))
      (deriv (fun u => metricScalarAt (Z₀.S.base.metric (Z₀.T + u)) (Ψ q)) q.1)
      (Z₀.T + q.1) := by
    rw [deriv_comp_const_add (fun s => metricScalarAt (Z₀.S.base.metric s) (Ψ q))]
    exact hfd.hasDerivAt
  have h2 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun s => metricScalarAt (Z₀.S.base.metric s) (Ψ q))
      (Z₀.T + q.1) τ =
      τ * deriv (fun u => metricScalarAt (Z₀.S.base.metric (Z₀.T + u)) (Ψ q)) q.1 := by
    rw [(hasMFDerivAt_iff_hasFDerivAt.2 hd.hasFDerivAt).mfderiv]
    exact rfl
  have hm : mfderiv 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin d)) 𝓘(ℝ, ℝ)
      (fun q' : ℝ × EuclideanSpace ℝ (Fin d) =>
        metricScalarAt (Z₀.S.base.metric (Z₀.T + q'.1)) (Ψ q')) q = _ :=
    hcomp.mfderiv
  have hfm : fderiv ℝ (fun q' : ℝ × EuclideanSpace ℝ (Fin d) =>
        metricScalarAt (Z₀.S.base.metric (Z₀.T + q'.1)) (Ψ q')) q (τ, v) =
      mfderiv 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin d)) 𝓘(ℝ, ℝ)
        (fun q' : ℝ × EuclideanSpace ℝ (Fin d) =>
          metricScalarAt (Z₀.S.base.metric (Z₀.T + q'.1)) (Ψ q')) q (τ, v) := by
    rw [mfderiv_eq_fderiv]
    rfl
  rw [hfm, hm]
  change mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ)
      (fun s : ℝ × Z₀.M => metricScalarAt (Z₀.S.base.metric s.1) s.2) (Z₀.T + q.1, Ψ q)
      ((τ : ℝ), mfderiv 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin d)) 𝓘(ℝ, E) Ψ q (τ, v)) = _
  refine (mfderiv_prod_eq_add_apply hRd).trans ?_
  exact congrArg₂ (· + ·) h2 rfl

/-! ## The child: the scalar read is eventually bounded in `C¹` on a coordinate ball -/

variable (E) in
/-- **Child (R-read-C¹): the chart read of the scalar curvature is eventually bounded in `C¹` on
a coordinate ball.** For glued maps `D` along the whole sequence, a regular chart `c`, an atlas
chart `c'` and a ball `B(w, 2ε)` in the chart region of `ℛ*`, with
`Φ_k(q) = R_k(Ψ_k q, T + q.1)`, `Ψ_k = lrstRead (D.map k) p_k c c'`, there are `C₀`, `C₁` with,
eventually in `k`, `|Φ_k| ≤ C₀` and `‖DΦ_k‖ ≤ C₁` on `B̄(w, ε)`.

*Why true (route).* This is `density_joint` of the kernel proof with `R` for the kernel. On
`B̄(w, 3ε/2) ⊆ lrstChartRegion₀` the maps `Ψ_k` are eventually smooth (`joint_smooth`,
`exhausts`) with injective slice differential (`chartLower`), between spaces of equal dimension
(`dim_eq`), so each slice `Ψ_k(σ, ·)` is a local diffeomorphism and, by naturality,
`Φ_k(σ, z) = S(J²_z G_k(σ, ·))` where `G_k = lrstRowMetricCoord …` are the coefficients of
`Ψ_k(σ, ·)^* g_k(T + σ)` and `S` is the (smooth on non-degenerate jets) scalar-curvature jet
function (`metricScalarAt_eq_scalarJet`). By `joint_metric` (with `p = 3`, on the compact
`B̄(w, 3ε/2) × B̄(0,1) × B̄(0,1)` of `lrstChartRegion`) `G_k → lrstChartMetricCoord c c'` in
`C³`, so `J²_z G_k` converges in `C¹` jointly in `(σ, z)` to the two-jet of the smooth limit
chart coefficients, which stay in a compact set of non-degenerate jets (`chartLower`). The chain
rule for `S ∘ J²_z G_k` bounds `|Φ_k|` and `‖DΦ_k‖` uniformly. Size 300-450 (the naturality
identity in charts as in `SliceConvergence.tendsto_metricScalarAt`, plus the `C¹` version of its
jet convergence).

*Refute check.* Static flat rows, `D` the identity: `Φ_k = 0`. Shrinking round spheres
`R = n/(2(-t))` at times `≤ -δ < 0`: `Φ_k` and `DΦ_k = (n/(2σ²), 0)` are bounded. -/
def LimitRowScalarChartReadC1Statement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)] {Y : ℝ} (Z : ℕ → LimitRow.{u} E Y),
    Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
  ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
    (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
      (Iic (0 : ℝ))),
    IsLimitRowSlabLimit Z φ R C → ∀ (M : ℕ) (a : ℝ),
    (∀ k, (Z (φ (k + M))).shiftStart < a) →
    Setting (limitRowWindow Z φ R M a) (limitRowWindowCorrespondence Z φ R C M a)
      (∅ ∩ Ioo a 0) (bamlerHn (Module.finrank ℝ E)) →
  ∀ (hI : ∀ o, (limitRowWindow Z φ R M a o).times.OrdConnected)
    (hIn : ∀ o, (limitRowWindow Z φ R M a o).times.Nontrivial)
    (hcompat : RegularPartsCompatible (limitRowWindow Z φ R M a))
    (D : LimitRowSpacetimeMapsAlong' Z φ R C M a hI hIn hcompat id) (c : R.flow.RegularChart)
    (c' : OpenPartialHomeomorph c.Carrier (EuclideanSpace ℝ (Fin c.dim))),
    c' ∈ atlas (EuclideanSpace ℝ (Fin c.dim)) c.Carrier →
    ∀ (w : ℝ × EuclideanSpace ℝ (Fin c.dim)) (ε : ℝ), 0 < ε →
    Metric.ball w (2 * ε) ⊆ lrstChartRegion₀ c c' (limitRowStar Z φ R C M a hI hIn hcompat) →
    ∃ C₀ C₁ : ℝ, ∀ᶠ k in atTop, ∀ q ∈ Metric.closedBall w ε,
      |metricScalarAt ((Z (φ k)).S.base.metric ((Z (φ k)).T + q.1))
          (lrstRead (D.map k) (Z (φ k)).p c c' q)| ≤ C₀ ∧
      ‖fderiv ℝ (fun q' : ℝ × EuclideanSpace ℝ (Fin c.dim) =>
          metricScalarAt ((Z (φ k)).S.base.metric ((Z (φ k)).T + q'.1))
            (lrstRead (D.map k) (Z (φ k)).p c c' q')) q‖ ≤ C₁

/-! ## The scalar jet on a coordinate ball over the child -/

section Glued

variable [NeZero (Module.finrank ℝ E)] {Y : ℝ} {Z : ℕ → LimitRow.{u} E Y} {φ : ℕ → ℕ}
  {R : MetricFlowPair.{u} (Iic (0 : ℝ))}
  {C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow) (Iic (0 : ℝ))}
  {M : ℕ} {a : ℝ} {hI : ∀ o, (limitRowWindow Z φ R M a o).times.OrdConnected}
  {hIn : ∀ o, (limitRowWindow Z φ R M a o).times.Nontrivial}
  {hcompat : RegularPartsCompatible (limitRowWindow Z φ R M a)}

/-- **The scalar jet on a coordinate ball from a `C¹` bound on the chart read.** Step 4 of
`limitRowKernelJet_chartBall` with `R` for the kernel: `chartLower` bounds `d_xR` in the norm of
`g(T + σ)`, and the chart field of `chartField` (`δ = 1`) gives `∂_u R = DΦ_k(1, X)`. -/
theorem limitRowScalarJet_chartBall_of_bound (hlt : ∀ k, (Z (φ (k + M))).shiftStart < a)
    (D : LimitRowSpacetimeMapsAlong' Z φ R C M a hI hIn hcompat id) (c : R.flow.RegularChart)
    {c' : OpenPartialHomeomorph c.Carrier (EuclideanSpace ℝ (Fin c.dim))}
    (hc' : c' ∈ atlas (EuclideanSpace ℝ (Fin c.dim)) c.Carrier)
    (w : ℝ × EuclideanSpace ℝ (Fin c.dim)) {ε : ℝ} (hε : 0 < ε)
    (hball : Metric.ball w (2 * ε) ⊆
      lrstChartRegion₀ c c' (limitRowStar Z φ R C M a hI hIn hcompat))
    (hC1 : ∃ C₀ C₁ : ℝ, ∀ᶠ k in atTop, ∀ q ∈ Metric.closedBall w ε,
      |metricScalarAt ((Z (φ k)).S.base.metric ((Z (φ k)).T + q.1))
          (lrstRead (D.map k) (Z (φ k)).p c c' q)| ≤ C₀ ∧
      ‖fderiv ℝ (fun q' : ℝ × EuclideanSpace ℝ (Fin c.dim) =>
          metricScalarAt ((Z (φ k)).S.base.metric ((Z (φ k)).T + q'.1))
            (lrstRead (D.map k) (Z (φ k)).p c c' q')) q‖ ≤ C₁) :
    ∃ B : ℝ, ∀ᶠ k in atTop, ∀ q ∈ Metric.closedBall w ε, ∀ hq : q.1 ∈ c.times,
      LimitRowScalarJetAt D k (c.toSpaceTime (c'.symm q.2, ⟨q.1, hq⟩)) B := by
  classical
  set Star := limitRowStar Z φ R C M a hI hIn hcompat with hStar
  obtain ⟨C₀, C₁, hC⟩ := hC1
  -- the times of `B(w, 2ε)`
  have htw : ∀ s : ℝ, |s - w.1| < 2 * ε → s ∈ Ioo a 0 := by
    intro s hs
    have hb : (s, w.2) ∈ Metric.ball w (2 * ε) := by
      rw [Metric.mem_ball, Prod.dist_eq, dist_self, Real.dist_eq]
      exact max_lt hs (by linarith)
    have hr := hball hb
    obtain ⟨hsw, -⟩ := hr.2.2 (interior_subset hr.1)
    exact hsw
  have hw : w ∈ lrstChartRegion₀ c c' Star := hball (Metric.mem_ball_self (by linarith))
  have hwt : w.1 ∈ c.times := interior_subset hw.1
  have hd : c.dim = Module.finrank ℝ E := D.dim_eq c (c'.symm w.2, ⟨w.1, hwt⟩) (hw.2.2 hwt)
  -- coercivity and the chart field
  obtain ⟨lam, hlam, k₀, hlower⟩ := D.chartLower c hc' w hε hball
  have hfield := D.chartField c hc' w hε hball one_pos
  refine ⟨max C₀ (max C₁ (C₁ / Real.sqrt lam)), ?_⟩
  filter_upwards [eventually_ge_atTop k₀, eventually_ge_atTop M, hfield, hC] with
    k hk0 hkM hX hCk
  obtain ⟨X, -, -, hXq⟩ := hX
  rintro ⟨σ, z⟩ hq hσ
  change σ ∈ c.times at hσ
  set Ψ : ℝ × EuclideanSpace ℝ (Fin c.dim) → (Z (φ k)).M :=
    lrstRead (D.map k) (Z (φ k)).p c c' with hΨdef
  have hXn : ‖X (σ, z)‖ ≤ 1 := (hXq (σ, z) hq).1
  have hΨd : MDifferentiableAt 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin c.dim)) 𝓘(ℝ, E) Ψ (σ, z) :=
    (hXq (σ, z) hq).2.1
  have hX0 : mfderiv 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin c.dim)) 𝓘(ℝ, E) Ψ (σ, z)
      ((1 : ℝ), X (σ, z)) = 0 := (hXq (σ, z) hq).2.2
  -- the base point
  set x₀ : (Z (φ k)).M := D.map k (c.toSpaceTime (c'.symm z, ⟨σ, hσ⟩)) with hx₀
  have hθ : Ψ (σ, z) = x₀ := by
    simp only [hΨdef, hx₀, lrstRead, hσ, ↓reduceDIte]
    rfl
  -- the time window
  have hσw : |σ - w.1| < 2 * ε := by
    have h1 := Metric.mem_closedBall.1 hq
    rw [Prod.dist_eq] at h1
    have h2 := (le_max_left _ _).trans h1
    rw [Real.dist_eq] at h2
    exact h2.trans_lt (by linarith)
  have hσa := htw σ hσw
  have hss : (Z (φ k)).shiftStart < σ := by
    have h := hlt (k - M)
    rw [Nat.sub_add_cancel hkM] at h
    exact h.trans hσa.1
  obtain ⟨-, hGf⟩ := (Z (φ k)).fderiv_scalarRead hΨd hss hσa.2
  obtain ⟨hb0, hDG⟩ := hCk (σ, z) hq
  have hDG' : ‖fderiv ℝ (fun q' : ℝ × EuclideanSpace ℝ (Fin c.dim) =>
      metricScalarAt ((Z (φ k)).S.base.metric ((Z (φ k)).T + q'.1)) (Ψ q')) (σ, z)‖ ≤ C₁ :=
    hDG
  have hC₁0 : 0 ≤ C₁ := (norm_nonneg _).trans hDG'
  have hB1 : C₁ ≤ max C₀ (max C₁ (C₁ / Real.sqrt lam)) :=
    (le_max_left _ _).trans (le_max_right _ _)
  have hB2 : C₁ / Real.sqrt lam ≤ max C₀ (max C₁ (C₁ / Real.sqrt lam)) :=
    (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨?_, ?_, ?_⟩
  · -- the value
    rw [hθ] at hb0
    exact hb0.trans (le_max_left _ _)
  · -- the time rate
    have h1 := hGf 1 (X (σ, z))
    rw [hX0, map_zero, one_mul, add_zero] at h1
    have hn : ‖((1 : ℝ), X (σ, z))‖ ≤ 1 := by
      rw [Prod.norm_def]
      exact max_le (by simp) hXn
    have h2 := (fderiv ℝ (fun q' : ℝ × EuclideanSpace ℝ (Fin c.dim) =>
      metricScalarAt ((Z (φ k)).S.base.metric ((Z (φ k)).T + q'.1)) (Ψ q')) (σ, z)).le_opNorm
        ((1 : ℝ), X (σ, z))
    rw [h1, Real.norm_eq_abs] at h2
    have h3 : |deriv (fun u => metricScalarAt ((Z (φ k)).S.base.metric ((Z (φ k)).T + u)) x₀)
        σ| ≤ C₁ := by
      rw [← hθ]
      refine h2.trans ?_
      calc _ ≤ C₁ * 1 := mul_le_mul hDG' hn (norm_nonneg _) hC₁0
        _ = C₁ := mul_one _
    exact h3.trans hB1
  · -- the spatial differential
    set L : EuclideanSpace ℝ (Fin c.dim) →L[ℝ] E :=
      mfderiv (𝓡 c.dim) 𝓘(ℝ, E) (lrstSliceRead (D.map k) c c' σ hσ) z with hLdef
    have hsl : lrstSliceRead (D.map k) c c' σ hσ =ᶠ[𝓝 z] Ψ ∘ fun z' => (σ, z') :=
      Filter.Eventually.of_forall fun z' => by
        simp only [Function.comp, hΨdef, lrstRead, hσ, ↓reduceDIte]
    have hincl : HasMFDerivAt (𝓡 c.dim) 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin c.dim))
        (fun z' : EuclideanSpace ℝ (Fin c.dim) => (σ, z')) z
        (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin c.dim))) :=
      hasMFDerivAt_iff_hasFDerivAt.2 (hasFDerivAt_prodMk_right σ z)
    have hLm := (hΨd.hasMFDerivAt.comp z hincl).congr_of_eventuallyEq_abuse hsl
    have hLu : ∀ u, L u = mfderiv 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin c.dim)) 𝓘(ℝ, E) Ψ (σ, z)
        ((0 : ℝ), u) := fun u => congrArg (fun T => T u) hLm.mfderiv
    have hlow : ∀ u, lam * ‖u‖ ^ 2 ≤ ((Z (φ k)).S.base.metric ((Z (φ k)).T + σ)).inner
        x₀ (L u) (L u) := fun u =>
      hlower k hk0 (σ, z) (Metric.closedBall_subset_closedBall (by linarith) hq) hσ u
    have hinj : Function.Injective (L : EuclideanSpace ℝ (Fin c.dim) →ₗ[ℝ] E) := by
      rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      intro u hu
      have h1 := hlow u
      have h0 : @Eq (TangentSpace 𝓘(ℝ, E) x₀) (L u) 0 := hu
      have h3 : ((Z (φ k)).S.base.metric ((Z (φ k)).T + σ)).inner x₀ (L u) (L u) = 0 := by
        simp [h0]
      rw [h3] at h1
      have h2 : ‖u‖ ^ 2 ≤ 0 := by nlinarith
      exact norm_eq_zero.1 (pow_eq_zero_iff (n := 2) two_ne_zero |>.1
        (le_antisymm h2 (sq_nonneg _)))
    have hsurj : Function.Surjective (L : EuclideanSpace ℝ (Fin c.dim) →ₗ[ℝ] E) :=
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
        (by rw [finrank_euclideanSpace_fin, hd])).1 hinj
    have hkey : ∀ u, |mvfderiv 𝓘(ℝ, E) (fun x' => metricScalarAt
        ((Z (φ k)).S.base.metric ((Z (φ k)).T + σ)) x') x₀ (L u)| ≤
        max C₀ (max C₁ (C₁ / Real.sqrt lam)) *
          Real.sqrt (((Z (φ k)).S.base.metric ((Z (φ k)).T + σ)).inner x₀ (L u) (L u)) := by
      intro u
      have h1 := hGf 0 u
      rw [zero_mul, zero_add, ← hLu, hθ] at h1
      rw [← h1]
      have h2 := (fderiv ℝ (fun q' : ℝ × EuclideanSpace ℝ (Fin c.dim) =>
        metricScalarAt ((Z (φ k)).S.base.metric ((Z (φ k)).T + q'.1)) (Ψ q')) (σ, z)).le_opNorm
          ((0 : ℝ), u)
      rw [Real.norm_eq_abs] at h2
      have hn : ‖((0 : ℝ), u)‖ = ‖u‖ := by
        rw [Prod.norm_def, norm_zero, max_eq_right (norm_nonneg _)]
      rw [hn] at h2
      set g2 := ((Z (φ k)).S.base.metric ((Z (φ k)).T + σ)).inner x₀ (L u) (L u) with hg2
      have hsq : Real.sqrt lam * ‖u‖ ≤ Real.sqrt g2 := by
        rw [← Real.sqrt_sq (norm_nonneg u), ← Real.sqrt_mul hlam.le]
        exact Real.sqrt_le_sqrt (hlow u)
      have hsl0 : 0 < Real.sqrt lam := Real.sqrt_pos.2 hlam
      have hu : ‖u‖ ≤ Real.sqrt g2 / Real.sqrt lam := by
        rw [le_div_iff₀ hsl0]
        linarith
      calc _ ≤ _ := h2
        _ ≤ C₁ * (Real.sqrt g2 / Real.sqrt lam) :=
          mul_le_mul hDG' hu (norm_nonneg _) hC₁0
        _ = C₁ / Real.sqrt lam * Real.sqrt g2 := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hB2 (Real.sqrt_nonneg _)
    intro v
    obtain ⟨u, hu⟩ := hsurj v
    have h := hkey u
    have hu' : L u = v := hu
    rw [hu'] at h
    exact h

end Glued

/-! ## R-ball over the child, (R-space), (R-time) and hDevWA -/

/-- **R-ball over (R-read-C¹).** `LimitRowScalarJetChartBallStatement` from the `C¹` bound on the
chart read of the scalar curvature. -/
theorem limitRowScalarJetChartBall_of_readC1 (hC1 : LimitRowScalarChartReadC1Statement.{u} E) :
    LimitRowScalarJetChartBallStatement.{u} E := by
  intro _ Y Z hlim φ R C hZ M a hlt hS hI hIn hcompat D c c' hc' w ε hε hball
  exact limitRowScalarJet_chartBall_of_bound hlt D c hc' w hε hball
    (hC1 Z hlim φ R C hZ M a hlt hS hI hIn hcompat D c c' hc' w ε hε hball)

/-- **(R-space) and (R-time) over (R-read-C¹).** -/
theorem limitRowScalarJetOnCompact_of_readC1 (hC1 : LimitRowScalarChartReadC1Statement.{u} E) :
    LimitRowScalarSpaceJetOnCompactStatement.{u} E ∧
      LimitRowScalarTimeJetOnCompactStatement.{u} E :=
  limitRowScalarJetOnCompact_of_chartBall (limitRowScalarJetChartBall_of_readC1 hC1)

/-- **hDevWA over 17 open leaves**, with R-ball discharged over (R-read-C¹). -/
theorem weakBckwdsFlatDevelopmentWA_of_frontier_readC1
    (hB2 : WeakBckwdsDevSlabFlatRegionRowChartsStatement.{u} E)
    (hreg : WeakBckwdsDevSlabLimitChartRegularStatement.{u} E)
    (hsv : WeakBckwdsDevSlabLimitWorldlineSurvivalStatement.{u} E)
    (hb1 : WeakBckwdsDevSlabFarLimitRegularBallStatement.{u} E)
    (hb2 : WeakBckwdsDevSlabLimitRegularBallFlatStatement.{u} E)
    (hB3c : WeakBckwdsDevSlabFarPointCaptureStatement.{u} E)
    (hKPlo : WeakBckwdsDevStaticConeBaseMomentLowerStatement.{u} E)
    (hKPup : WeakBckwdsDevStaticConeFarMomentUpperStatement.{u} E)
    (hFCQ : WeakBckwdsDevStaticConeFarPoleSecondMomentStatement.{u} E)
    (hSC : WeakBckwdsDevNoExpansionCurvBallSliceChartStatement.{u} E)
    (hCapRow : WeakBckwdsDevNoExpansionCaptureSingularRowStatement.{u} E)
    (hFarCoord : WeakBckwdsDevNoExpansionFarCoordBoundStatement.{u} E)
    (hVol : LimitRowBackwardBallVolumeFloorStatement.{u} E)
    (hRC1 : LimitRowScalarChartReadC1Statement.{u} E)
    (hLap : WeakBckwdsDevRowSliceAtomJetStatement'.{u} E sliceJetLaplacianAtom)
    (hGrad : WeakBckwdsDevRowSliceAtomJetStatement'.{u} E sliceJetGradSqAtom)
    (hPot : WeakBckwdsDevRowSliceAtomJetStatement'.{u} E sliceJetPotentialAtom) :
    WeakBckwdsFlatDevelopmentWAStatement.{u} E :=
  weakBckwdsFlatDevelopmentWA_of_frontier' hB2 hreg hsv hb1 hb2 hB3c hKPlo hKPup hFCQ hSC
    hCapRow hFarCoord hVol (limitRowScalarJetChartBall_of_readC1 hRC1) hLap hGrad hPot

end RicciFlow.Bamler.Structure
