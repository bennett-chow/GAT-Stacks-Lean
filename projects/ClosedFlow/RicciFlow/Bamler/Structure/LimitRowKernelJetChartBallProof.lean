/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.LimitRowKernelJetOnCompactProof

/-! # The kernel jet on a coordinate ball of `ℛ*` (child J-ball-jet)

Bamler II, arXiv v2 `synthflow31-arxiv-2.tex`, Theorem 9.31 (`Thm_smooth_convergence`);
Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, Claim `eq_tdrrm_q_bound` (l.5827).

`limitRowKernelJetChartBall` proves `LimitRowKernelJetChartBallStatement`
(`LimitRowKernelJetOnCompactProof.lean`), and `limitRowKernelJetOnCompact` the
hypothesis-free `LimitRowKernelJetOnCompactStatement` through
`limitRowKernelJetOnCompact_of_children`.

*Proof.* On a coordinate ball `B̄(w, ε)` with `B(w, 2ε)` in the chart region of `ℛ*`:

* the chart reads `Φ_k(σ, z) = K(p, T; Ψ_k(σ, z), T + σ)` converge in `C¹` (`density_joint`) to
  the read of `v^∞`, which is smooth near `B̄(w, ε)`: on `ℛ*` it is the density of `ν^∞`
  (`densityLimit_eq_of_mem_star`), a classical conjugate heat solution in regular charts
  (`isConjugateHeatOn_regularPartConjugateDensity`); so `|Φ_k| ≤ C₀ + 1` and
  `‖DΦ_k‖ ≤ C₁ + 1` eventually;
* the chain rule (`LimitRow.fderiv_kernelRead`) gives `DΦ_k(τ, u) = τ ∂_u K + d_xK(dΨ_k(τ, u))`;
* the coercivity `chartLower` makes `d_zΨ_k` invertible with `λ |u|² ≤ |d_zΨ_k u|²`, which bounds
  `d_xK` in the norm of `g(T + σ)`, and the chart field of `chartField` (`dΨ_k(1, X) = 0`,
  `|X| ≤ 1`) gives `∂_u K = DΦ_k(1, X)`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.CheegerGromovCompactness
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.SmoothKernel RicciFlow.Bamler.Entropy
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected
attribute [-instance] DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedAddCommGroup
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## The chain rule for the pole kernel along a space-time map -/

/-- **The chain rule for the pole kernel along a space-time map.** For `Ψ : ℝ × ℝ^d → M` into a
row, differentiable at `q` with `q.1 ∈ (shiftStart, 0)`, the read
`q' ↦ K(p, T; Ψ q', T + q'.1)` is differentiable at `q` with derivative
`(τ, v) ↦ τ · kernelRate + d_xK(dΨ_q(τ, v))`. -/
theorem LimitRow.fderiv_kernelRead {Y : ℝ} (Z₀ : LimitRow.{u} E Y) {d : ℕ}
    {Ψ : ℝ × EuclideanSpace ℝ (Fin d) → Z₀.M} {q : ℝ × EuclideanSpace ℝ (Fin d)}
    (hΨ : MDifferentiableAt 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin d)) 𝓘(ℝ, E) Ψ q)
    (hlo : Z₀.shiftStart < q.1) (hhi : q.1 < 0) :
    DifferentiableAt ℝ (fun q' : ℝ × EuclideanSpace ℝ (Fin d) =>
        Z₀.K Z₀.p Z₀.T (Ψ q') (Z₀.T + q'.1)) q ∧
      ∀ (τ : ℝ) (v : EuclideanSpace ℝ (Fin d)),
        fderiv ℝ (fun q' : ℝ × EuclideanSpace ℝ (Fin d) =>
            Z₀.K Z₀.p Z₀.T (Ψ q') (Z₀.T + q'.1)) q (τ, v) =
          τ * Z₀.kernelRate (Ψ q) q.1 +
            mvfderiv 𝓘(ℝ, E) (fun x' => Z₀.K Z₀.p Z₀.T x' (Z₀.T + q.1)) (Ψ q)
              (mfderiv 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin d)) 𝓘(ℝ, E) Ψ q (τ, v)) := by
  have hlo' : splittingStart Z₀.T Z₀.tolerance 1 < Z₀.T + q.1 := by
    have := Z₀.shiftStart_eq
    linarith
  have hKs : ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞
      (fun s : ℝ × Z₀.M => Z₀.K Z₀.p Z₀.T s.2 s.1) (Z₀.T + q.1, Ψ q) :=
    (Z₀.heatKernel.smooth.contMDiffOn_fixed_pole le_rfl Z₀.p).contMDiffAt
      (prod_mem_nhds (Ico_mem_nhds hlo' (by linarith)) univ_mem)
  have hKd := hKs.mdifferentiableAt (by simp)
  have h1 : HasMFDerivAt 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin d)) 𝓘(ℝ, ℝ)
      (fun q' : ℝ × EuclideanSpace ℝ (Fin d) => Z₀.T + q'.1) q
      (ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin d))) :=
    hasMFDerivAt_iff_hasFDerivAt.2 (hasFDerivAt_fst.const_add Z₀.T)
  have hcomp := hKd.hasMFDerivAt.comp q (h1.prodMk hΨ.hasMFDerivAt)
  have hF : HasFDerivAt (fun q' : ℝ × EuclideanSpace ℝ (Fin d) =>
      Z₀.K Z₀.p Z₀.T (Ψ q') (Z₀.T + q'.1)) _ q :=
    hasMFDerivAt_iff_hasFDerivAt.1 hcomp
  refine ⟨hF.differentiableAt, fun τ v => ?_⟩
  have hd : HasDerivAt (fun s => Z₀.K Z₀.p Z₀.T (Ψ q) s) (Z₀.kernelRate (Ψ q) q.1)
      (Z₀.T + q.1) :=
    Z₀.heatKernel.adjoint_hasDerivAt ⟨hlo', by linarith⟩ le_rfl Z₀.p (Ψ q)
  have h2 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun s => Z₀.K Z₀.p Z₀.T (Ψ q) s) (Z₀.T + q.1) τ =
      τ * Z₀.kernelRate (Ψ q) q.1 := by
    rw [(hasMFDerivAt_iff_hasFDerivAt.2 hd.hasFDerivAt).mfderiv]
    exact rfl
  have hm : mfderiv 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin d)) 𝓘(ℝ, ℝ)
      (fun q' : ℝ × EuclideanSpace ℝ (Fin d) => Z₀.K Z₀.p Z₀.T (Ψ q') (Z₀.T + q'.1)) q = _ :=
    hcomp.mfderiv
  have hfm : fderiv ℝ (fun q' : ℝ × EuclideanSpace ℝ (Fin d) =>
        Z₀.K Z₀.p Z₀.T (Ψ q') (Z₀.T + q'.1)) q (τ, v) =
      mfderiv 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin d)) 𝓘(ℝ, ℝ)
        (fun q' : ℝ × EuclideanSpace ℝ (Fin d) => Z₀.K Z₀.p Z₀.T (Ψ q') (Z₀.T + q'.1)) q
        (τ, v) := by
    rw [mfderiv_eq_fderiv]
    rfl
  rw [hfm, hm]
  change mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ)
      (fun s : ℝ × Z₀.M => Z₀.K Z₀.p Z₀.T s.2 s.1) (Z₀.T + q.1, Ψ q)
      ((τ : ℝ), mfderiv 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin d)) 𝓘(ℝ, E) Ψ q (τ, v)) = _
  refine (mfderiv_prod_eq_add_apply hKd).trans ?_
  exact congrArg₂ (· + ·) h2 rfl

/-! ## The jet bound on a coordinate ball -/

section Glued

variable [NeZero (Module.finrank ℝ E)] {Y : ℝ} {Z : ℕ → LimitRow.{u} E Y} {φ : ℕ → ℕ}
  {R : MetricFlowPair.{u} (Iic (0 : ℝ))}
  {C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow) (Iic (0 : ℝ))}
  {M : ℕ} {a : ℝ} {hI : ∀ o, (limitRowWindow Z φ R M a o).times.OrdConnected}
  {hIn : ∀ o, (limitRowWindow Z φ R M a o).times.Nontrivial}
  {hcompat : RegularPartsCompatible (limitRowWindow Z φ R M a)}

/-- **The kernel jet on a coordinate ball.** For glued maps `D` along the sequence, a regular
chart `c`, an atlas chart `c'` and `B(w, 2ε)` in the chart region of `ℛ*`, the kernel jet is
eventually bounded at the chart points of `B̄(w, ε)`. -/
theorem limitRowKernelJet_chartBall (hlim : Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0))
    (hZ : IsLimitRowSlabLimit Z φ R C) (hlt : ∀ k, (Z (φ (k + M))).shiftStart < a)
    (hS : Setting (limitRowWindow Z φ R M a) (limitRowWindowCorrespondence Z φ R C M a)
      (∅ ∩ Ioo a 0) (bamlerHn (Module.finrank ℝ E)))
    (D : LimitRowSpacetimeMapsAlong' Z φ R C M a hI hIn hcompat id) (c : R.flow.RegularChart)
    {c' : OpenPartialHomeomorph c.Carrier (EuclideanSpace ℝ (Fin c.dim))}
    (hc' : c' ∈ atlas (EuclideanSpace ℝ (Fin c.dim)) c.Carrier)
    (w : ℝ × EuclideanSpace ℝ (Fin c.dim)) {ε : ℝ} (hε : 0 < ε)
    (hball : Metric.ball w (2 * ε) ⊆
      lrstChartRegion₀ c c' (limitRowStar Z φ R C M a hI hIn hcompat)) :
    ∃ B : ℝ, ∀ᶠ k in atTop, ∀ q ∈ Metric.closedBall w ε, ∀ hq : q.1 ∈ c.times,
      LimitRowKernelJetAt D k (c.toSpaceTime (c'.symm q.2, ⟨q.1, hq⟩)) B := by
  classical
  set Star := limitRowStar Z φ R C M a hI hIn hcompat with hStar
  have hR : R.times = Iic 0 := hZ.2.1
  set Kb : Set (ℝ × EuclideanSpace ℝ (Fin c.dim)) := Metric.closedBall w ε with hKb
  have hKbc : IsCompact Kb := isCompact_closedBall w ε
  set O : Set (ℝ × EuclideanSpace ℝ (Fin c.dim)) := Metric.ball w (3 * ε / 2) with hO
  have hKbO : Kb ⊆ O := Metric.closedBall_subset_ball (by linarith)
  have hO2 : O ⊆ Metric.ball w (2 * ε) := Metric.ball_subset_ball (by linarith)
  have hKbs : Kb ⊆ lrstChartRegion₀ c c' Star := (hKbO.trans hO2).trans hball
  -- the times of `B(w, 2ε)`
  have htw : ∀ s : ℝ, |s - w.1| < 2 * ε → s ∈ interior c.times ∧ s ∈ Ioo a 0 := by
    intro s hs
    have hb : (s, w.2) ∈ Metric.ball w (2 * ε) := by
      rw [Metric.mem_ball, Prod.dist_eq, dist_self, Real.dist_eq]
      exact max_lt hs (by linarith)
    have hr := hball hb
    refine ⟨hr.1, ?_⟩
    obtain ⟨hsw, -⟩ := hr.2.2 (interior_subset hr.1)
    exact hsw
  have hOt : ∀ q ∈ O, q.1 ∈ Ioo (w.1 - 3 * ε / 2) (w.1 + 3 * ε / 2) := by
    intro q hq
    have h1 := Metric.mem_ball.1 hq
    rw [Prod.dist_eq] at h1
    have h2 := (le_max_left _ _).trans_lt h1
    rw [Real.dist_eq, abs_lt] at h2
    exact ⟨by linarith [h2.1], by linarith [h2.2]⟩
  -- smoothness of the limit density read on `O`
  have hopen : ∀ s : ℝ, |s - w.1| < 2 * ε → s ∈ c.openTimes := fun s hs =>
    ⟨interior_subset (htw s hs).1,
      mem_nhdsWithin_of_mem_nhds (mem_interior_iff_mem_nhds.mp (htw s hs).1)⟩
  have hJr : ∀ s : ℝ, |s - w.1| < 2 * ε → s ∈ R.times ∩ Iio 0 := fun s hs =>
    ⟨by rw [hR]; exact (htw s hs).2.2.le, (htw s hs).2.2⟩
  have e1 : |(w.1 - 3 * ε / 2) - w.1| < 2 * ε := by
    rw [abs_lt]; constructor <;> linarith
  have e2 : |(w.1 + 3 * ε / 2) - w.1| < 2 * ε := by
    rw [abs_lt]; constructor <;> linarith
  have e3 : |(w.1 + 7 * ε / 4) - w.1| < 2 * ε := by
    rw [abs_lt]; constructor <;> linarith
  have hheat := isConjugateHeatOn_regularPartConjugateDensity (F := R.flow)
    (J := R.times ∩ Iio 0) inter_subset_left
    (by rw [hR]; exact ordConnected_Iic.inter ordConnected_Iio)
    (ConjugateHeatFlow.restrict R.flow R.conjugate inter_subset_left) c
    (w.1 - 3 * ε / 2) (w.1 + 3 * ε / 2) (hJr _ e1) (hopen _ e1) (hJr _ e2) (hopen _ e2)
    ⟨w.1 + 7 * ε / 4, hJr _ e3, hopen _ e3, by linarith⟩ (by linarith)
  have hsymm : ContMDiffOn (𝓡 c.dim) (𝓡 c.dim) ∞ c'.symm c'.target :=
    contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas hc')
  have hG₀ : ContDiffOn ℝ ∞ (fun q : ℝ × EuclideanSpace ℝ (Fin c.dim) =>
      lrstChartFun c (limitRowStarDensity R hR) q.1 (c'.symm q.2)) O := by
    have hk : ContMDiffOn 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin c.dim))
        (𝓘(ℝ, ℝ).prod (𝓡 c.dim)) ∞
        (fun q : ℝ × EuclideanSpace ℝ (Fin c.dim) => (q.1, c'.symm q.2)) O :=
      contDiff_fst.contMDiff.contMDiffOn.prodMk
        (hsymm.comp contDiff_snd.contMDiff.contMDiffOn fun q hq => (hball (hO2 hq)).2.1)
    have h2 := hheat.jointSmooth.comp hk fun q hq => ⟨hOt q hq, mem_univ _⟩
    exact contMDiffOn_iff_contDiffOn.1 h2
  set Φinf : ℝ × EuclideanSpace ℝ (Fin c.dim) → ℝ :=
    fun q => lrstChartFun c D.densityLimit q.1 (c'.symm q.2) with hΦinf
  have hid : ∀ q ∈ O, Φinf q = lrstChartFun c (limitRowStarDensity R hR) q.1 (c'.symm q.2) := by
    intro q hq
    have hreg := hball (hO2 hq)
    have h1 : q.1 ∈ c.times := interior_subset hreg.1
    simp only [hΦinf, lrstChartFun, h1, ↓reduceDIte]
    exact D.densityLimit_eq_of_mem_star hlim hZ hlt hS strictMono_id (hreg.2.2 h1)
  have hΦs : ContDiffOn ℝ ∞ Φinf O := hG₀.congr hid
  obtain ⟨C₀, hC₀⟩ := hKbc.exists_bound_of_continuousOn (hΦs.continuousOn.mono hKbO)
  obtain ⟨C₁, hC₁⟩ := hKbc.exists_bound_of_continuousOn
    ((hΦs.continuousOn_fderiv_of_isOpen Metric.isOpen_ball (by simp)).mono hKbO)
  have hC₁0 : 0 ≤ C₁ := (norm_nonneg _).trans (hC₁ w (Metric.mem_closedBall_self hε.le))
  -- `C¹` convergence of the kernel reads on `K_b`
  set Φ : ℕ → ℝ × EuclideanSpace ℝ (Fin c.dim) → ℝ := fun k q =>
    if h : q.1 ∈ c.times then
      (Z (φ k)).K (Z (φ k)).p (Z (φ k)).T (lrstSliceRead (D.map k) c c' q.1 h q.2)
        ((Z (φ k)).T + q.1)
    else 0 with hΦ
  have hcp : MapCPConvergenceOn Kb 1 Φ Φinf := D.density_joint c c' hc' Kb hKbc hKbs 1
  obtain ⟨k₁, hk₁⟩ := hcp 1 one_pos
  have hw : w ∈ lrstChartRegion₀ c c' Star := hball (Metric.mem_ball_self (by linarith))
  have hwt : w.1 ∈ c.times := interior_subset hw.1
  have hd : c.dim = Module.finrank ℝ E := D.dim_eq c (c'.symm w.2, ⟨w.1, hwt⟩) (hw.2.2 hwt)
  -- coercivity and the chart field
  obtain ⟨lam, hlam, k₀, hlower⟩ := D.chartLower c hc' w hε hball
  have hfield := D.chartField c hc' w hε hball one_pos
  refine ⟨max (C₀ + 1) (max (C₁ + 1) ((C₁ + 1) / Real.sqrt lam)), ?_⟩
  filter_upwards [eventually_ge_atTop k₀, eventually_ge_atTop k₁, eventually_ge_atTop M,
    hfield] with k hk0 hk1 hkM hX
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
  have hσa := (htw σ hσw).2
  have hss : (Z (φ k)).shiftStart < σ := by
    have h := hlt (k - M)
    rw [Nat.sub_add_cancel hkM] at h
    exact h.trans hσa.1
  obtain ⟨hGd, hGf⟩ := (Z (φ k)).fderiv_kernelRead hΨd hss hσa.2
  -- `Φ_k` agrees with the kernel read near `(σ, z)`
  have hev : Φ k =ᶠ[𝓝 (σ, z)] fun q' : ℝ × EuclideanSpace ℝ (Fin c.dim) =>
      (Z (φ k)).K (Z (φ k)).p (Z (φ k)).T (Ψ q') ((Z (φ k)).T + q'.1) := by
    filter_upwards [(isOpen_interior.preimage continuous_fst).mem_nhds (hKbs hq).1] with q' hq'
    have h1 : q'.1 ∈ c.times := interior_subset hq'
    simp only [hΦ, hΨdef, lrstRead, h1, ↓reduceDIte]
  have hΦd : DifferentiableAt ℝ (Φ k) (σ, z) := hGd.congr_of_eventuallyEq hev
  have hΦinfd : DifferentiableAt ℝ Φinf (σ, z) :=
    (hΦs.contDiffAt (Metric.isOpen_ball.mem_nhds (hKbO hq))).differentiableAt (by simp)
  have hfd := hev.fderiv_eq (𝕜 := ℝ)
  -- the bounds on `Φ_k` and `DΦ_k`
  have hb0 := hk₁ k hk1 0 (by norm_num) _ hq
  have hb1 := hk₁ k hk1 1 le_rfl _ hq
  simp only [mapDerivNorm, norm_iteratedFDeriv_zero, norm_iteratedFDeriv_one,
    Real.norm_eq_abs] at hb0 hb1
  rw [fderiv_fun_sub hΦd hΦinfd] at hb1
  have hDG : ‖fderiv ℝ (fun q' : ℝ × EuclideanSpace ℝ (Fin c.dim) =>
      (Z (φ k)).K (Z (φ k)).p (Z (φ k)).T (Ψ q') ((Z (φ k)).T + q'.1)) (σ, z)‖ ≤ C₁ + 1 := by
    rw [← hfd]
    have h1 := norm_sub_norm_le (fderiv ℝ (Φ k) (σ, z)) (fderiv ℝ Φinf (σ, z))
    have h2 := hC₁ _ hq
    linarith
  have hB1 : C₁ + 1 ≤ max (C₀ + 1) (max (C₁ + 1) ((C₁ + 1) / Real.sqrt lam)) :=
    (le_max_left _ _).trans (le_max_right _ _)
  have hB2 : (C₁ + 1) / Real.sqrt lam ≤
      max (C₀ + 1) (max (C₁ + 1) ((C₁ + 1) / Real.sqrt lam)) :=
    (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨?_, ?_, ?_⟩
  · -- the value
    have hval : Φ k (σ, z) = (Z (φ k)).K (Z (φ k)).p (Z (φ k)).T x₀ ((Z (φ k)).T + σ) := by
      simp only [hΦ, hσ, ↓reduceDIte]
      rfl
    have h1 := hC₀ _ hq
    rw [Real.norm_eq_abs] at h1
    have h2 := (abs_le.1 hb0).2
    have h3 := (abs_le.1 h1).2
    change (Z (φ k)).K (Z (φ k)).p (Z (φ k)).T x₀ ((Z (φ k)).T + σ) ≤ _
    rw [← hval]
    exact (by linarith : Φ k (σ, z) ≤ C₀ + 1).trans (le_max_left _ _)
  · -- the time rate
    have h1 := hGf 1 (X (σ, z))
    rw [hX0, map_zero, one_mul, add_zero] at h1
    have hn : ‖((1 : ℝ), X (σ, z))‖ ≤ 1 := by
      rw [Prod.norm_def]
      exact max_le (by simp) hXn
    have h2 := (fderiv ℝ (fun q' : ℝ × EuclideanSpace ℝ (Fin c.dim) =>
      (Z (φ k)).K (Z (φ k)).p (Z (φ k)).T (Ψ q') ((Z (φ k)).T + q'.1)) (σ, z)).le_opNorm
        ((1 : ℝ), X (σ, z))
    rw [h1, Real.norm_eq_abs] at h2
    have h3 : |(Z (φ k)).kernelRate x₀ σ| ≤ C₁ + 1 := by
      rw [← hθ]
      refine h2.trans ?_
      calc _ ≤ (C₁ + 1) * 1 := mul_le_mul hDG hn (norm_nonneg _) (by linarith)
        _ = C₁ + 1 := mul_one _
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
    have hkey : ∀ u, |mvfderiv 𝓘(ℝ, E) (fun x' => (Z (φ k)).K (Z (φ k)).p (Z (φ k)).T x'
        ((Z (φ k)).T + σ)) x₀ (L u)| ≤
        max (C₀ + 1) (max (C₁ + 1) ((C₁ + 1) / Real.sqrt lam)) *
          Real.sqrt (((Z (φ k)).S.base.metric ((Z (φ k)).T + σ)).inner x₀ (L u) (L u)) := by
      intro u
      have h1 := hGf 0 u
      rw [zero_mul, zero_add, ← hLu, hθ] at h1
      rw [← h1]
      have h2 := (fderiv ℝ (fun q' : ℝ × EuclideanSpace ℝ (Fin c.dim) =>
        (Z (φ k)).K (Z (φ k)).p (Z (φ k)).T (Ψ q') ((Z (φ k)).T + q'.1)) (σ, z)).le_opNorm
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
        _ ≤ (C₁ + 1) * (Real.sqrt g2 / Real.sqrt lam) :=
          mul_le_mul hDG hu (norm_nonneg _) (by linarith)
        _ = (C₁ + 1) / Real.sqrt lam * Real.sqrt g2 := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hB2 (Real.sqrt_nonneg _)
    intro v
    obtain ⟨u, hu⟩ := hsurj v
    have h := hkey u
    have hu' : L u = v := hu
    rw [hu'] at h
    exact h

end Glued

/-! ## The child and the hypothesis-free kernel jet on compacta -/

/-- **(J-ball-jet) proved.** `LimitRowKernelJetChartBallStatement` holds. -/
theorem limitRowKernelJetChartBall : LimitRowKernelJetChartBallStatement.{u} E := by
  intro _ Y Z hlim φ R C hZ M a hlt hS hI hIn hcompat D c c' hc' w ε hε hball
  exact limitRowKernelJet_chartBall hlim hZ hlt hS D c hc' w hε hball

/-- **(J-kernel) proved.** `LimitRowKernelJetOnCompactStatement` holds: the pole kernel, its
time rate and its spatial differential are eventually bounded on compacta of `ℛ*`. -/
theorem limitRowKernelJetOnCompact : LimitRowKernelJetOnCompactStatement.{u} E :=
  limitRowKernelJetOnCompact_of_children limitRowKernelJetChartBall

end RicciFlow.Bamler.Structure
