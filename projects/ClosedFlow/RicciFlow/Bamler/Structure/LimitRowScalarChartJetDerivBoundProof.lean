/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.LimitRowScalarChartJetUniformProof

/-! # (J1-b) the chart jets are eventually uniformly `C¹`, over one child (job J358)

Bamler II, arXiv v2 `synthflow31-arxiv-2.tex`, Theorem 9.31 (`Thm_smooth_convergence`);
Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, `eq_q_infty_idenitities` (l.5753).

`LimitRowScalarChartJetDerivBoundStatement` ((J1-b), `LimitRowScalarChartJetC1Proof.lean`)
over one child. With `G_k = lrsChartGram g_k T_k Ψ_k` the coefficient matrix
`(σ, z) ↦ (Ψ_k(σ, ·)^* g_k(T_k + σ))_{lm}(z)`, the jet is `J_k(σ, z) = J²_z G_k(σ, ·)`.

* `jet2_slice_hasFDerivAt_bound` (**proved**, generic): if `G : ℝ × V → F` is `C^∞` at `q`, then
  `p ↦ J²_{p.2} G(p.1, ·)` is differentiable at `q` with
  `‖D(J² G)(q)‖ ≤ ‖D G(q)‖ + ‖D² G(q)‖ + ‖D³ G(q)‖`. Near `q`, `J² G = (G, DG ∘ inr,
  D(DG ∘ inr) ∘ inr)` (`lrsj_fderiv_slice`), and precomposition with `inr` has norm `≤ 1`.
* `LimitRowScalarChartGramC3BoundStatement` (child, **open**): eventually `G_k` is `C^∞` at
  every point of `B̄(w, ε)`, with `C¹`–`C³` norms bounded uniformly in `k`.
* the glue `limitRowScalarChartJetDerivBound_of_gramC3` (**proved**), and R-ball and
  (R-space) ∧ (R-time) over the child alone ((J1-a) is J357's `limitRowScalarChartJetUniform`).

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

/-! ## The derivative of a slice two-jet -/

section Generic

variable {V F : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

variable (V F) in
/-- Precomposition with `inr : V → ℝ × V`, as a continuous linear map. -/
def precompInr : ((ℝ × V) →L[ℝ] F) →L[ℝ] (V →L[ℝ] F) :=
  (ContinuousLinearMap.compL ℝ V (ℝ × V) F).flip (ContinuousLinearMap.inr ℝ ℝ V)

theorem precompInr_apply (f : (ℝ × V) →L[ℝ] F) :
    precompInr V F f = f.comp (ContinuousLinearMap.inr ℝ ℝ V) := rfl

theorem norm_precompInr_le : ‖precompInr V F‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f => ?_
  rw [precompInr_apply, one_mul]
  refine (f.opNorm_comp_le _).trans (mul_le_of_le_one_right (norm_nonneg f) ?_)
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
  rw [ContinuousLinearMap.inr_apply, Prod.norm_mk, norm_zero, one_mul]
  exact max_le (norm_nonneg x) le_rfl

/-- **The `z`-two-jet of a function on `ℝ × V` that is `C^∞` at `q` is differentiable at `q`,
with derivative bounded by the first three derivatives.** -/
theorem jet2_slice_hasFDerivAt_bound {G : ℝ × V → F} {q : ℝ × V} (hG : ContDiffAt ℝ ∞ G q) :
    DifferentiableAt ℝ (fun p : ℝ × V => jet2 (fun z => G (p.1, z)) p.2) q ∧
      ‖fderiv ℝ (fun p : ℝ × V => jet2 (fun z => G (p.1, z)) p.2) q‖ ≤
        ‖iteratedFDeriv ℝ 1 G q‖ + ‖iteratedFDeriv ℝ 2 G q‖ + ‖iteratedFDeriv ℝ 3 G q‖ := by
  set L := precompInr V F with hLdef
  set L₂ := precompInr V (V →L[ℝ] F) with hL₂def
  set K : ((ℝ × V) →L[ℝ] ((ℝ × V) →L[ℝ] F)) →L[ℝ] ((ℝ × V) →L[ℝ] (V →L[ℝ] F)) :=
    ContinuousLinearMap.compL ℝ (ℝ × V) ((ℝ × V) →L[ℝ] F) (V →L[ℝ] F) L with hKdef
  have h4 : ContDiffAt ℝ 4 G q :=
    hG.of_le (by simp)
  have hev : ∀ᶠ p in 𝓝 q, ContDiffAt ℝ 4 G p := h4.eventually (by simp)
  have hd1 : ∀ {p}, ContDiffAt ℝ 4 G p → DifferentiableAt ℝ G p := fun h =>
    h.differentiableAt (by norm_num)
  have hG1 : ∀ {p}, ContDiffAt ℝ 4 G p → ContDiffAt ℝ 3 (fderiv ℝ G) p := fun h =>
    h.fderiv_right (by norm_num)
  have hG2 : ∀ {p}, ContDiffAt ℝ 4 G p → ContDiffAt ℝ 2 (fderiv ℝ (fderiv ℝ G)) p := fun h =>
    (hG1 h).fderiv_right (by norm_num)
  set H₁ : ℝ × V → (V →L[ℝ] F) := fun p => L (fderiv ℝ G p) with hH₁def
  have hH₁ : ∀ {p}, ContDiffAt ℝ 4 G p →
      HasFDerivAt H₁ (L.comp (fderiv ℝ (fderiv ℝ G) p)) p := fun {p} h =>
    L.hasFDerivAt.comp p ((hG1 h).differentiableAt (by norm_num)).hasFDerivAt
  set H₂ : ℝ × V → (V →L[ℝ] V →L[ℝ] F) := fun p => L₂ (fderiv ℝ H₁ p) with hH₂def
  have hH₁ev : fderiv ℝ H₁ =ᶠ[𝓝 q] fun p => K (fderiv ℝ (fderiv ℝ G) p) := by
    filter_upwards [hev] with p hp
    exact (hH₁ hp).fderiv
  have hH₂ : HasFDerivAt H₂
      (L₂.comp (K.comp (fderiv ℝ (fderiv ℝ (fderiv ℝ G)) q))) q := by
    have h : HasFDerivAt (fun p => L₂ (K (fderiv ℝ (fderiv ℝ G) p)))
        (L₂.comp (K.comp (fderiv ℝ (fderiv ℝ (fderiv ℝ G)) q))) q :=
      L₂.hasFDerivAt.comp q
        (K.hasFDerivAt.comp q ((hG2 h4).differentiableAt (by norm_num)).hasFDerivAt)
    exact h.congr_of_eventuallyEq (hH₁ev.mono fun p hp => by simp only [H₂, hp])
  have hJ : (fun p : ℝ × V => jet2 (fun z => G (p.1, z)) p.2) =ᶠ[𝓝 q]
      fun p => (G p, H₁ p, H₂ p) := by
    filter_upwards [eventually_eventually_nhds.2 hev] with p hp
    have hp0 : ContDiffAt ℝ 4 G p := hp.self_of_nhds
    have hc : Continuous (fun y : V => ((p.1, y) : ℝ × V)) := by fun_prop
    have hsl : (fun y => fderiv ℝ (fun z => G (p.1, z)) y) =ᶠ[𝓝 p.2]
        fun y => H₁ (p.1, y) := by
      filter_upwards [hc.continuousAt.preimage_mem_nhds hp] with y hy
      exact lrsj_fderiv_slice (p := (p.1, y)) (hd1 hy)
    have h1 := lrsj_fderiv_slice (hd1 hp0)
    have h2 := lrsj_fderiv_slice (hH₁ hp0).differentiableAt
    simp only [jet2]
    rw [h1, hsl.fderiv_eq, h2]
    rfl
  have hD : HasFDerivAt (fun p => (G p, H₁ p, H₂ p))
      ((fderiv ℝ G q).prod ((L.comp (fderiv ℝ (fderiv ℝ G) q)).prod
        (L₂.comp (K.comp (fderiv ℝ (fderiv ℝ (fderiv ℝ G)) q))))) q :=
    (hd1 h4).hasFDerivAt.prodMk ((hH₁ h4).prodMk hH₂)
  have hDJ := hD.congr_of_eventuallyEq hJ
  refine ⟨hDJ.differentiableAt, ?_⟩
  rw [hDJ.fderiv]
  have hL : ‖L‖ ≤ 1 := norm_precompInr_le
  have hL₂ : ‖L₂‖ ≤ 1 := norm_precompInr_le
  have hK : ‖K‖ ≤ 1 :=
    (ContinuousLinearMap.le_opNorm _ _).trans ((mul_le_mul
      (ContinuousLinearMap.norm_compL_le ℝ (ℝ × V) ((ℝ × V) →L[ℝ] F) (V →L[ℝ] F)) hL
      (norm_nonneg _) zero_le_one).trans (one_mul 1).le)
  have e1 : ‖fderiv ℝ G q‖ = ‖iteratedFDeriv ℝ 1 G q‖ := (norm_iteratedFDeriv_one G).symm
  have e2 : ‖fderiv ℝ (fderiv ℝ G) q‖ = ‖iteratedFDeriv ℝ 2 G q‖ := by
    rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]
  have e3 : ‖fderiv ℝ (fderiv ℝ (fderiv ℝ G)) q‖ = ‖iteratedFDeriv ℝ 3 G q‖ := by
    rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_fderiv]
  have b2 : ‖L.comp (fderiv ℝ (fderiv ℝ G) q)‖ ≤ ‖iteratedFDeriv ℝ 2 G q‖ :=
    (L.opNorm_comp_le _).trans ((mul_le_of_le_one_left (norm_nonneg _) hL).trans e2.le)
  have b3 : ‖L₂.comp (K.comp (fderiv ℝ (fderiv ℝ (fderiv ℝ G)) q))‖ ≤
      ‖iteratedFDeriv ℝ 3 G q‖ :=
    (L₂.opNorm_comp_le _).trans ((mul_le_of_le_one_left (norm_nonneg _) hL₂).trans
      ((K.opNorm_comp_le _).trans ((mul_le_of_le_one_left (norm_nonneg _) hK).trans e3.le)))
  rw [ContinuousLinearMap.opNorm_prod, Prod.norm_mk, ContinuousLinearMap.opNorm_prod,
    Prod.norm_mk]
  have n1 := norm_nonneg (iteratedFDeriv ℝ 1 G q)
  have n2 := norm_nonneg (iteratedFDeriv ℝ 2 G q)
  have n3 := norm_nonneg (iteratedFDeriv ℝ 3 G q)
  exact max_le (by linarith [e1.le]) (max_le (by linarith) (by linarith))

end Generic

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **The coefficient matrix of a moving pulled-back metric.** `G(σ, z)` is the coefficient
matrix (in `chartModelBasis`) of `Ψ(σ, ·)^* g(T + σ)` at `z`, so that
`lrsChartJet g T Ψ (σ, z) = J²_z G(σ, ·)`. -/
def lrsChartGram {N : Type*} [TopologicalSpace N] [ChartedSpace E N]
    [IsManifold 𝓘(ℝ, E) ∞ N] {d : ℕ} (g : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) N) (T : ℝ)
    (Ψ : ℝ × EuclideanSpace ℝ (Fin d) → N) (q : ℝ × EuclideanSpace ℝ (Fin d)) :
    Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin d))) →
      Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin d))) → ℝ :=
  coefficientGram (pullbackMetricCoefficients (g (T + q.1)) (fun z => Ψ (q.1, z))) q.2

variable (E) in
/-- **Child: the coefficient matrices are eventually `C^∞` with uniform `C³` bounds** on
`B̄(w, ε)`. Setting of `LimitRowScalarChartJetDerivBoundStatement`; `G_k = lrsChartGram g_k T_k
Ψ_k` with `Ψ_k = lrstRead (D.map k) p_k c c'`.

*Why true.* `B̄(w, 3ε/2) ⊆ B(w, 2ε)` is a compact subset of `lrstChartRegion₀ c c' ℛ*`; its
chart image is compact and lies in `ℛ*`, so by `D.exhausts` it lies in `D.domain k` for
`k ≥ k₀`, i.e. `B(w, 3ε/2) ⊆ lrstChartRegion₀ c c' (D.domain k)`. There (with `k ≥ M`, so the
row slab starts before `a`) the read `Ψ_k` is jointly smooth and `T_k + σ` is a regular row time
(`lrhcgD_region_setup` for `D.toPrimeOfId.toMaps`), so
`G_k(σ, z)_{lm} = lrstRowMetricCoord … (σ, z, e_l, e_m)` (`lrstRead_slice_eq`) is `C^∞` there
(`lrhcgD_rowMetric_contDiffAt` composed with the affine `Λ y + a₀`, `Λ y = (y.1, y.2, 0, 0)`,
`a₀ = (0, 0, e_l, e_m)`, `‖Λ‖ ≤ 1`). `ccb_slice_eventually_bound` with `S = lrstChartRegion c c'
ℛ*`, `O = lrstChartRegion c c' (D.domain k₀)`, `O' = interior c.times ×ˢ c'.target ×ˢ univ`,
`Φ₀ = lrstChartMetricCoord c c'` (`lrgt_contDiffAt_chartMetricCoord`) and `D.joint_metric`
bounds `‖D^r G_{k,lm}‖` (`r = 1, 2, 3`) on `B̄(w, ε)` uniformly in `k`; the matrix norm is at
most the sum of the entry norms (`ContinuousLinearMap.norm_iteratedFDeriv_comp_left` with the
entry projections, and the sup norm). Size 90-130 lines.

*Refute check.* Flat static rows, `D` the identity read: `G_k ≡ I`, all derivatives `0`. -/
def LimitRowScalarChartGramC3BoundStatement : Prop :=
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
    ∃ B : ℝ, ∀ᶠ k in atTop, ∀ q ∈ Metric.closedBall w ε,
      ContDiffAt ℝ ∞ (lrsChartGram (Z (φ k)).S.base.metric (Z (φ k)).T
          (lrstRead (D.map k) (Z (φ k)).p c c')) q ∧
        ‖iteratedFDeriv ℝ 1 (lrsChartGram (Z (φ k)).S.base.metric (Z (φ k)).T
            (lrstRead (D.map k) (Z (φ k)).p c c')) q‖ +
          ‖iteratedFDeriv ℝ 2 (lrsChartGram (Z (φ k)).S.base.metric (Z (φ k)).T
            (lrstRead (D.map k) (Z (φ k)).p c c')) q‖ +
          ‖iteratedFDeriv ℝ 3 (lrsChartGram (Z (φ k)).S.base.metric (Z (φ k)).T
            (lrstRead (D.map k) (Z (φ k)).p c c')) q‖ ≤ B

/-- **(J1-b) over the `C³` bound of the coefficient matrices.** -/
theorem limitRowScalarChartJetDerivBound_of_gramC3
    (h : LimitRowScalarChartGramC3BoundStatement.{u} E) :
    LimitRowScalarChartJetDerivBoundStatement.{u} E := by
  intro _ Y Z hlim φ R C hZ M a hlt hS hI hIn hcompat D c c' hc' w ε hε hball
  obtain ⟨B, hB⟩ := h Z hlim φ R C hZ M a hlt hS hI hIn hcompat D c c' hc' w ε hε hball
  refine ⟨B, hB.mono fun k hk q hq => ?_⟩
  obtain ⟨hsm, hbd⟩ := hk q hq
  obtain ⟨hdiff, hnorm⟩ := jet2_slice_hasFDerivAt_bound hsm
  exact ⟨hdiff, hnorm.trans hbd⟩

/-- **R-ball over the `C³` bound of the coefficient matrices alone.** -/
theorem limitRowScalarJetChartBall_of_gramC3
    (h : LimitRowScalarChartGramC3BoundStatement.{u} E) :
    LimitRowScalarJetChartBallStatement.{u} E :=
  limitRowScalarJetChartBall_of_jetDerivBound (limitRowScalarChartJetDerivBound_of_gramC3 h)

/-- **(R-space) and (R-time) over the `C³` bound of the coefficient matrices alone.** -/
theorem limitRowScalarJetOnCompact_of_gramC3
    (h : LimitRowScalarChartGramC3BoundStatement.{u} E) :
    LimitRowScalarSpaceJetOnCompactStatement.{u} E ∧
      LimitRowScalarTimeJetOnCompactStatement.{u} E :=
  limitRowScalarJetOnCompact_of_chartBall (limitRowScalarJetChartBall_of_gramC3 h)

end RicciFlow.Bamler.Structure
