/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.LimitRowScalarJetChartBallProof
import RicciFlow.Bamler.Structure.ConeLimitChartScalar

/-! # The `C¹` bound of the scalar chart read over two children (job J335)

Bamler II, arXiv v2 `synthflow31-arxiv-2.tex`, Theorem 9.31 (`Thm_smooth_convergence`);
Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, `eq_q_infty_idenitities` (l.5753).

`LimitRowScalarChartReadC1Statement` (`LimitRowScalarJetChartBallProof.lean`) over two children.
With `Ψ_k = lrstRead (D.map k) p_k c c'`, `Φ_k(q) = R_k(Ψ_k q, T_k + q.1)` and the coordinate
two-jet `J_k(σ, z) = J²_z G_k(σ, ·)` of the coefficients `G_k(σ, ·)` of `Ψ_k(σ, ·)^* g_k(T_k + σ)`
(`lrsChartJet`):

* `LimitRowScalarChartJetNaturalityStatement` (R-nat, **proved**,
  `limitRowScalarChartJetNaturality`): eventually, on `B(w, 3ε/2)`,
  `Φ_k = S ∘ J_k` with `S` the scalar-curvature jet function (`ChartScalar.scalarJet`);
* `LimitRowScalarChartJetC1Statement` (child, **open**): a compact set `L` of non-degenerate
  jets and `B` with, eventually, `J_k ∈ L`, `J_k` differentiable and `‖DJ_k‖ ≤ B` on `B̄(w, ε)`;
* `scalarJet_bound_on_compact` (proved): `S` and `DS` are bounded on such an `L`
  (`S` is smooth where `det ≠ 0`, `ChartScalar.contDiffAt_scalarJet`);
* the glue `limitRowScalarChartReadC1_of_children` (proved): the chain rule
  `DΦ_k(q) = DS(J_k q) ∘ DJ_k(q)` on the open `B(w, 3ε/2) ⊇ B̄(w, ε)`.

Corollaries: (R-read-C¹), R-ball and hDevWA over (R-jet-C¹) alone.

No WC1, WC2, PW-*, K′, D, D-K, K1, `LemWeakBckwdsPseudo`, SC or FX statement, no `hstar`, B1 or
`NashRowOriginalRadius*` is an input; the draft `LimitRowSplittingCoordBoundProof` is not
imported.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Manifold DifferentialGeometry
open DifferentialGeometry.Geometry DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Analysis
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

/-! ## The coordinate two-jet of a moving slice and the bound of the scalar jet -/

/-- **The coordinate two-jet of the pulled-back metric along a space-time map.**
`J(σ, z) = J²_z G(σ, ·)` with `G(σ, ·)` the coefficients (in the basis `chartModelBasis`) of
`Ψ(σ, ·)^* g(T + σ)`. -/
def lrsChartJet {N : Type*} [TopologicalSpace N] [ChartedSpace E N]
    [IsManifold 𝓘(ℝ, E) ∞ N] {d : ℕ} (g : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) N) (T : ℝ)
    (Ψ : ℝ × EuclideanSpace ℝ (Fin d) → N) (q : ℝ × EuclideanSpace ℝ (Fin d)) :
    MatJet (EuclideanSpace ℝ (Fin d)) (Module.finrank ℝ (EuclideanSpace ℝ (Fin d))) :=
  jet2 (coefficientGram (pullbackMetricCoefficients (g (T + q.1)) (fun z => Ψ (q.1, z)))) q.2

/-- **The scalar jet and its differential are bounded on a compact set of non-degenerate
jets.** -/
theorem scalarJet_bound_on_compact {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] {L : Set (MatJet V (Module.finrank ℝ V))} (hL : IsCompact L)
    (hdet : ∀ J ∈ L, (Matrix.of J.1).det ≠ 0) :
    ∃ A₀ A₁ : ℝ, ∀ J ∈ L, |ChartScalar.scalarJet V J| ≤ A₀ ∧
      DifferentiableAt ℝ (ChartScalar.scalarJet V) J ∧
      ‖fderiv ℝ (ChartScalar.scalarJet V) J‖ ≤ A₁ := by
  have hc : ∀ J ∈ L, ContDiffAt ℝ ∞ (ChartScalar.scalarJet V) J := fun J hJ =>
    ChartScalar.contDiffAt_scalarJet (hdet J hJ)
  obtain ⟨A₀, hA₀⟩ := hL.exists_bound_of_continuousOn
    (fun J hJ => (hc J hJ).continuousAt.continuousWithinAt)
  obtain ⟨A₁, hA₁⟩ := hL.exists_bound_of_continuousOn
    (fun J hJ => ((hc J hJ).fderiv_right (m := ∞) (by simp)).continuousAt.continuousWithinAt)
  refine ⟨A₀, A₁, fun J hJ => ⟨?_, (hc J hJ).differentiableAt (by simp), hA₁ J hJ⟩⟩
  have h := hA₀ J hJ
  rwa [Real.norm_eq_abs] at h

/-! ## The two children -/

variable (E) in
/-- **Child (R-nat): naturality of the scalar chart read.** In the setting of
`LimitRowScalarChartReadC1Statement`, eventually in `k`, on `B(w, 3ε/2)`,
`R_k(Ψ_k q, T_k + q.1) = S(J_k q)` with `J_k = lrsChartJet g_k T_k Ψ_k` and `S = scalarJet`.

*Why true.* `B̄(w, 3ε/2)` is a compact subset of `lrstChartRegion₀ c c' ℛ*` (it lies in
`B(w, 2ε)`), so its chart image is eventually in `D.domain k` (`D.exhausts`, continuity of the
chart map on the region). For `q ∈ B(w, 3ε/2)` put `ψ = Ψ_k(q.1, ·)` and
`U = {z | (q.1, z) ∈ B(w, 3ε/2)} ∩ c'.target`, open. On `U`, `ψ` is smooth (`D.joint_smooth`
composed with `z ↦ (q.1, z)`) with injective differential (`D.chartLower`, which bounds
`ψ^* g_k ≥ λ g_eucl` on `B̄(w, 3ε/2)` for `k ≥ k₀`), and `dim V = dim E` (`D.dim_eq`). Then
`ChartScalar.metricScalarAt_eq_scalarJet` is the identity at `q.2`. Size 60-90 lines.

*Refute check.* Flat static rows, `D` the identity read: both sides are `0`. -/
def LimitRowScalarChartJetNaturalityStatement : Prop :=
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
    ∀ᶠ k in atTop, ∀ q ∈ Metric.ball w (3 * ε / 2),
      metricScalarAt ((Z (φ k)).S.base.metric ((Z (φ k)).T + q.1))
          (lrstRead (D.map k) (Z (φ k)).p c c' q) =
        ChartScalar.scalarJet (EuclideanSpace ℝ (Fin c.dim))
          (lrsChartJet (Z (φ k)).S.base.metric (Z (φ k)).T
            (lrstRead (D.map k) (Z (φ k)).p c c') q)

variable (E) in
/-- **Child (R-jet-C¹): the coordinate two-jets are eventually `C¹`-bounded in a compact set of
non-degenerate jets.** In the setting of `LimitRowScalarChartReadC1Statement` there are a compact
`L` of jets with invertible value matrix and `B` with, eventually in `k`, on `B̄(w, ε)`:
`J_k q ∈ L`, `J_k` differentiable at `q` and `‖DJ_k(q)‖ ≤ B`.

*Why true.* (C-a) `D.joint_metric` with `p = 3` on the compact
`B̄(w, 3ε/2) × B̄(0, 1) × B̄(0, 1) ⊆ lrstChartRegion c c' ℛ*` gives `C³` convergence of
`lrstRowMetricCoord g_k T_k (D.map k) c c'` to `lrstChartMetricCoord c c'`; the entries of
`J_k` are values and first and second `z`-derivatives of these coefficients at basis vectors
(bilinear in the two vector slots, so the unit balls suffice after scaling), so `J_k → J_∞`
and `DJ_k → DJ_∞` uniformly on `B̄(w, ε)`, and `J_k` is smooth there for large `k`
(`D.joint_smooth`, joint smoothness of `g_k`, as in `lrhcgD_metric_contDiffAt`). The limit
jets `J_∞(B̄(w, ε))` form a compact set of positive-definite value matrices (`J_∞` is
continuous, the chart metric is positive definite, cf. `lrhcgD_metricCompact`), so a closed
`δ`-thickening is the required `L` and `B = sup ‖DJ_∞‖ + 1`. Size 150-250 lines (the jet
conversion is the bulk; `lrhcgD_inputJetBound` gives the `C^r` bounds of the matrix entries
in the `(z, σ)` order).

*Refute check.* Flat static rows, `D` the identity read: `J_k` is the constant jet
`(I, 0, 0)`. -/
def LimitRowScalarChartJetC1Statement : Prop :=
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
    ∃ L : Set (MatJet (EuclideanSpace ℝ (Fin c.dim))
        (Module.finrank ℝ (EuclideanSpace ℝ (Fin c.dim)))),
      IsCompact L ∧ (∀ J ∈ L, (Matrix.of J.1).det ≠ 0) ∧ ∃ B : ℝ, ∀ᶠ k in atTop,
        ∀ q ∈ Metric.closedBall w ε,
          lrsChartJet (Z (φ k)).S.base.metric (Z (φ k)).T
              (lrstRead (D.map k) (Z (φ k)).p c c') q ∈ L ∧
            DifferentiableAt ℝ (lrsChartJet (Z (φ k)).S.base.metric (Z (φ k)).T
              (lrstRead (D.map k) (Z (φ k)).p c c')) q ∧
            ‖fderiv ℝ (lrsChartJet (Z (φ k)).S.base.metric (Z (φ k)).T
              (lrstRead (D.map k) (Z (φ k)).p c c')) q‖ ≤ B

/-! ## (R-nat) -/

/-- **(R-nat) holds.** Naturality of the scalar curvature (`metricScalarAt_eq_scalarJet`) for
the slice `Ψ_k(σ, ·)`, a local diffeomorphism on `{z | (σ, z) ∈ B(w, 3ε/2)}` for large `k`
(`D.exhausts`, `D.joint_smooth`, `D.chartLower`, `D.dim_eq`). -/
theorem limitRowScalarChartJetNaturality :
    LimitRowScalarChartJetNaturalityStatement.{u} E := by
  intro _ Y Z hlim φ R C hZ M a hlt hS hI hIn hcompat D c c' hc' w ε hε hball
  classical
  set Star := limitRowStar Z φ R C M a hI hIn hcompat with hStar
  set Kb : Set (ℝ × EuclideanSpace ℝ (Fin c.dim)) := Metric.closedBall w (3 * ε / 2) with hKb
  have hKbc : IsCompact Kb := isCompact_closedBall w _
  have hKbs : Kb ⊆ lrstChartRegion₀ c c' Star :=
    (Metric.closedBall_subset_ball (by linarith)).trans hball
  have hw : w ∈ lrstChartRegion₀ c c' Star := hball (Metric.mem_ball_self (by linarith))
  have hwt : w.1 ∈ c.times := interior_subset hw.1
  have hd : c.dim = Module.finrank ℝ E := D.dim_eq c (c'.symm w.2, ⟨w.1, hwt⟩) (hw.2.2 hwt)
  obtain ⟨lam, hlam, k₀, hlower⟩ := D.chartLower c hc' w hε hball
  set d₀ := c.toSpaceTime (c'.symm w.2, ⟨w.1, hwt⟩) with hd₀
  set Lr := lrstRead (fun x : R.flow.SpaceTime => x) d₀ c c' '' Kb with hLrdef
  have hrc : ContinuousOn (lrstRead (fun x : R.flow.SpaceTime => x) d₀ c c') Kb :=
    (continuousOn_lrstRead_id c c' d₀).mono fun q hq =>
      ⟨interior_subset (hKbs hq).1, (hKbs hq).2.1⟩
  have hLrc : IsCompact Lr := hKbc.image_of_continuousOn hrc
  have hLrs : Lr ⊆ Star := by
    rintro _ ⟨q, hq, rfl⟩
    exact ((mem_lrstChartRegion₀_iff c c' d₀ _ q).1 (hKbs hq)).2.2
  have hdimE : Module.finrank ℝ (EuclideanSpace ℝ (Fin c.dim)) = Module.finrank ℝ E := by
    rw [finrank_euclideanSpace_fin, hd]
  filter_upwards [eventually_ge_atTop k₀, D.exhausts Lr hLrc hLrs] with k hk0 hkdom
  rintro ⟨σ, z⟩ hq
  have hqK : ((σ, z) : ℝ × EuclideanSpace ℝ (Fin c.dim)) ∈ Kb := Metric.ball_subset_closedBall hq
  have hσ : σ ∈ c.times := interior_subset (hKbs hqK).1
  set Ψ := lrstRead (D.map k) (Z (φ k)).p c c' with hΨ
  have hreg : ∀ q ∈ Kb, q ∈ lrstChartRegion₀ c c' (D.domain k) := fun q hq =>
    (mem_lrstChartRegion₀_iff c c' d₀ _ q).2 ⟨(hKbs hq).1, (hKbs hq).2.1, hkdom ⟨q, hq, rfl⟩⟩
  have hO : IsOpen (lrstChartRegion₀ c c' (D.domain k)) :=
    isOpen_lrstChartRegion₀ c c' (D.domain_open k)
  set U : Set (EuclideanSpace ℝ (Fin c.dim)) :=
    (fun z' => ((σ, z') : ℝ × EuclideanSpace ℝ (Fin c.dim))) ⁻¹' Metric.ball w (3 * ε / 2)
    with hU
  have hUo : IsOpen U := Metric.isOpen_ball.preimage (by fun_prop)
  have hslice : (fun z' => Ψ (σ, z')) = lrstSliceRead (D.map k) c c' σ hσ := by
    funext z'
    simp only [hΨ, lrstRead, hσ, ↓reduceDIte]
  have hsm : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin c.dim)) 𝓘(ℝ, E) ∞
      (fun z' => Ψ (σ, z')) U := by
    intro z' hz'
    have hq' : ((σ, z') : ℝ × EuclideanSpace ℝ (Fin c.dim)) ∈ Kb :=
      Metric.ball_subset_closedBall hz'
    have h1 := (D.joint_smooth c k c' hc').contMDiffAt (hO.mem_nhds (hreg _ hq'))
    have h2 : ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin c.dim))
        𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin c.dim)) ∞
        (fun z'' => ((σ, z'') : ℝ × EuclideanSpace ℝ (Fin c.dim))) z' :=
      (contDiff_const.prodMk contDiff_id).contMDiff.contMDiffAt
    exact (ContMDiffAt.comp z' h1 h2).contMDiffWithinAt
  have hinj : ∀ y ∈ U, Function.Injective
      (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin c.dim)) 𝓘(ℝ, E) (fun z' => Ψ (σ, z')) y) := by
    intro y hy
    have hq' : ((σ, y) : ℝ × EuclideanSpace ℝ (Fin c.dim)) ∈ Kb :=
      Metric.ball_subset_closedBall hy
    have key : ∀ x : EuclideanSpace ℝ (Fin c.dim), mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin c.dim))
        𝓘(ℝ, E) (fun z' => Ψ (σ, z')) y x = 0 → x = 0 := by
      intro x hx
      have h := hlower k hk0 (σ, y) hq' hσ x
      simp only [id_eq] at h
      rw [← hslice] at h
      have h1 : pullbackMetricCoefficients ((Z (φ k)).S.base.metric ((Z (φ k)).T + σ))
          (fun z' => Ψ (σ, z')) y x x = 0 := by
        rw [pullbackMetricCoefficients_apply, hx]
        simp
      have h0 : lam * ‖x‖ ^ 2 ≤ 0 := h.trans h1.le
      have h2 : ‖x‖ ^ 2 ≤ 0 := by nlinarith
      exact norm_eq_zero.1 (pow_eq_zero_iff (n := 2) two_ne_zero |>.1
        (le_antisymm h2 (sq_nonneg _)))
    intro u v huv
    exact sub_eq_zero.1 (key (u - v) (by rw [map_sub, huv, sub_self]))
  exact ChartScalar.metricScalarAt_eq_scalarJet
    ((Z (φ k)).S.base.metric ((Z (φ k)).T + σ)) hUo hsm hinj hdimE (y₀ := z) hq

/-! ## The glue -/

/-- **(R-read-C¹) over (R-nat) and (R-jet-C¹).** -/
theorem limitRowScalarChartReadC1_of_children
    (hN : LimitRowScalarChartJetNaturalityStatement.{u} E)
    (hJ : LimitRowScalarChartJetC1Statement.{u} E) :
    LimitRowScalarChartReadC1Statement.{u} E := by
  intro _ Y Z hlim φ R C hZ M a hlt hS hI hIn hcompat D c c' hc' w ε hε hball
  obtain ⟨L, hLc, hLdet, B, hB⟩ :=
    hJ Z hlim φ R C hZ M a hlt hS hI hIn hcompat D c c' hc' w ε hε hball
  have hNk := hN Z hlim φ R C hZ M a hlt hS hI hIn hcompat D c c' hc' w ε hε hball
  obtain ⟨A₀, A₁, hA⟩ := scalarJet_bound_on_compact hLc hLdet
  refine ⟨A₀, A₁ * B, ?_⟩
  filter_upwards [hNk, hB] with k hNk hBk q hq
  obtain ⟨hmem, hdiff, hnorm⟩ := hBk q hq
  obtain ⟨hA0, hSd, hA1⟩ := hA _ hmem
  have hq' : q ∈ Metric.ball w (3 * ε / 2) :=
    Metric.closedBall_subset_ball (by linarith) hq
  have heq : (fun q' : ℝ × EuclideanSpace ℝ (Fin c.dim) =>
      metricScalarAt ((Z (φ k)).S.base.metric ((Z (φ k)).T + q'.1))
        (lrstRead (D.map k) (Z (φ k)).p c c' q')) =ᶠ[𝓝 q]
      (ChartScalar.scalarJet (EuclideanSpace ℝ (Fin c.dim)) ∘
        lrsChartJet (Z (φ k)).S.base.metric (Z (φ k)).T
          (lrstRead (D.map k) (Z (φ k)).p c c')) :=
    Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hq') hNk
  refine ⟨?_, ?_⟩
  · rw [hNk q hq']
    exact hA0
  · rw [heq.fderiv_eq, fderiv_comp q hSd hdiff]
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    exact mul_le_mul hA1 hnorm (norm_nonneg _) ((norm_nonneg _).trans hA1)

/-- **(R-read-C¹) over (R-jet-C¹) alone** ((R-nat) is proved). -/
theorem limitRowScalarChartReadC1_of_jetC1 (hJ : LimitRowScalarChartJetC1Statement.{u} E) :
    LimitRowScalarChartReadC1Statement.{u} E :=
  limitRowScalarChartReadC1_of_children limitRowScalarChartJetNaturality hJ

/-! ## R-ball and hDevWA over (R-jet-C¹) -/

/-- **R-ball over (R-jet-C¹).** -/
theorem limitRowScalarJetChartBall_of_jetC1 (hJ : LimitRowScalarChartJetC1Statement.{u} E) :
    LimitRowScalarJetChartBallStatement.{u} E :=
  limitRowScalarJetChartBall_of_readC1 (limitRowScalarChartReadC1_of_jetC1 hJ)

/-- **hDevWA over 17 open leaves**, with (R-read-C¹) discharged over (R-jet-C¹). -/
theorem weakBckwdsFlatDevelopmentWA_of_frontier_jetC1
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
    (hJ : LimitRowScalarChartJetC1Statement.{u} E)
    (hLap : WeakBckwdsDevRowSliceAtomJetStatement'.{u} E sliceJetLaplacianAtom)
    (hGrad : WeakBckwdsDevRowSliceAtomJetStatement'.{u} E sliceJetGradSqAtom)
    (hPot : WeakBckwdsDevRowSliceAtomJetStatement'.{u} E sliceJetPotentialAtom) :
    WeakBckwdsFlatDevelopmentWAStatement.{u} E :=
  weakBckwdsFlatDevelopmentWA_of_frontier_readC1 hB2 hreg hsv hb1 hb2 hB3c hKPlo hKPup hFCQ
    hSC hCapRow hFarCoord hVol (limitRowScalarChartReadC1_of_jetC1 hJ) hLap hGrad hPot

end RicciFlow.Bamler.Structure
