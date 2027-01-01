/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.LimitRowScalarChartReadC1Split

/-! # (R-jet-C¹) over three children (job J348)

Bamler II, arXiv v2 `synthflow31-arxiv-2.tex`, Theorem 9.31 (`Thm_smooth_convergence`);
Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, `eq_q_infty_idenitities` (l.5753).

`LimitRowScalarChartJetC1Statement` (`LimitRowScalarChartReadC1Split.lean`) over two children.
With `J_k = lrsChartJet g_k T_k Ψ_k` the coordinate two-jet of `Ψ_k(σ, ·)^* g_k(T_k + σ)` and
`J_∞ = lrsChartLimitJet c c'` the coordinate two-jet of `(c'⁻¹)^* g'_σ` (the limit chart metric,
whose coefficients are `lrstChartMetricCoord c c'`):

* `LimitRowScalarChartJetUniformStatement` (child (J1-a), **open**): `J_k → J_∞` uniformly on
  `B̄(w, ε)`;
* `LimitRowScalarChartJetDerivBoundStatement` (child (J1-b), **open**): eventually `J_k` is
  differentiable on `B̄(w, ε)` with `‖DJ_k‖ ≤ B`;
* `LimitRowChartLimitJetContinuousStatement` ((J2-a), **proved**, `lrsChartLimitJet_continuousOn`,
  about one regular chart): `J_∞` is continuous where `σ ∈ interior c.times`, `z ∈ c'.target`
  (the `z`-two-jet of a jointly smooth function, `lrsj_continuousOn_jet2_slice`);
* `lrsChartLimitJet_det_ne_zero` ((J2-b), **proved**): the value matrix of `J_∞` is invertible
  (`g'_σ` is Riemannian and `d(c'⁻¹)` injective);
* `exists_compact_nondeg_of_tendstoUniformlyOn` ((J3), **proved**): a uniform limit of jets with
  continuous non-degenerate limit on a compact set eventually lies in a closed thickening of the
  limit image, a compact set of non-degenerate jets;
* the glue `limitRowScalarChartJetC1_of_children` (**proved**) and
  `limitRowScalarChartJetC1_of_uniform_derivBound` ((R-jet-C¹) over (J1-a), (J1-b) alone).

Corollaries: R-ball and hDevWA over (J1-a) and (J1-b).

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
open DifferentialGeometry.Tensor.Coordinates (chartModelBasis)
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

/-! ## The limit jet and its non-degeneracy -/

/-- **The coordinate two-jet of a regular chart's metric.** `J_∞(σ, z) = J²_z G_∞(σ, ·)` with
`G_∞(σ, ·)` the coefficients (in the basis `chartModelBasis`) of `(c'⁻¹)^* g'_σ`; its entries
are those of `lrstChartMetricCoord c c'`. -/
def lrsChartLimitJet {I : Set ℝ} {F : MetricFlow.{u} I} (c : F.RegularChart)
    (c' : OpenPartialHomeomorph c.Carrier (EuclideanSpace ℝ (Fin c.dim)))
    (q : ℝ × EuclideanSpace ℝ (Fin c.dim)) :
    MatJet (EuclideanSpace ℝ (Fin c.dim)) (Module.finrank ℝ (EuclideanSpace ℝ (Fin c.dim))) :=
  jet2 (coefficientGram (pullbackMetricCoefficients (c.metric q.1) c'.symm)) q.2

/-- A Gram matrix (in `chartModelBasis`) of a positive definite bilinear form is invertible. -/
theorem lrsj_det_coefficientGram_ne_zero {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] {b : V → V →L[ℝ] V →L[ℝ] ℝ} {w : V}
    (hpos : ∀ v : V, v ≠ 0 → 0 < b w v v) :
    (Matrix.of (coefficientGram b w)).det ≠ 0 := by
  intro hdet0
  obtain ⟨c, hc0, hcv⟩ :=
    (Matrix.exists_mulVec_eq_zero_iff (M := Matrix.of (coefficientGram b w))).2 hdet0
  set v : V := ∑ i, c i • chartModelBasis V i with hv
  have hrow0 : ∀ i, (b w (chartModelBasis V i)) v = 0 := by
    intro i
    have h1 : (b w (chartModelBasis V i)) v =
        ∑ j, Matrix.of (coefficientGram b w) i j * c j := by
      rw [hv, map_sum]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [map_smul, smul_eq_mul, mul_comm]
      simp only [coefficientGram_apply, Matrix.of_apply]
    have h2 : (∑ j, Matrix.of (coefficientGram b w) i j * c j) = 0 := by
      simpa [Matrix.mulVec, dotProduct] using congrFun hcv i
    rw [h1, h2]
  have hinner : b w v v = 0 := by
    have hout : (b w) v = ∑ i, c i • ((b w) (chartModelBasis V i)) := by
      rw [hv, map_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [map_smul]
    calc b w v v = (∑ i, c i • ((b w) (chartModelBasis V i))) v := by rw [hout]
      _ = ∑ i, c i • ((b w (chartModelBasis V i)) v) := by
          rw [_root_.sum_apply]
          exact Finset.sum_congr rfl fun i _ => by rw [_root_.smul_apply]
      _ = 0 := by
          refine Finset.sum_eq_zero fun i _ => ?_
          rw [hrow0 i, smul_zero]
  have hvne : v ≠ 0 := by
    intro hv0
    apply hc0
    have hz : ∑ i, c i • chartModelBasis V i = 0 := hv.symm.trans hv0
    have hall := Fintype.linearIndependent_iff.1 (chartModelBasis V).linearIndependent c hz
    funext i
    exact hall i
  exact absurd hinner (ne_of_gt (hpos v hvne))

/-- **(J2-b) The limit jets are non-degenerate on the chart target.** -/
theorem lrsChartLimitJet_det_ne_zero {I : Set ℝ} {F : MetricFlow.{u} I} (c : F.RegularChart)
    {c' : OpenPartialHomeomorph c.Carrier (EuclideanSpace ℝ (Fin c.dim))}
    (hc' : c' ∈ atlas (EuclideanSpace ℝ (Fin c.dim)) c.Carrier)
    {q : ℝ × EuclideanSpace ℝ (Fin c.dim)} (hq : q.2 ∈ c'.target) :
    (Matrix.of (lrsChartLimitJet c c' q).1).det ≠ 0 := by
  have hinj : Function.Injective (mfderiv (𝓡 c.dim) (𝓡 c.dim) c'.symm q.2) :=
    (mdifferentiable_of_mem_atlas (I := 𝓡 c.dim) hc').symm.mfderiv_injective
      (by simpa using hq)
  exact lrsj_det_coefficientGram_ne_zero fun v hv =>
    pullbackMetricCoefficients_pos (c.metric q.1) hinj hv

/-! ## (J3) A compact set of non-degenerate jets from uniform convergence -/

/-- **(J3) Uniform limits of jets with a continuous non-degenerate limit.** On a compact `K`,
if `J_k → J_∞` uniformly, `J_∞` is continuous and its value matrices are invertible, then a
compact set of non-degenerate jets eventually contains `J_k(K)`. -/
theorem exists_compact_nondeg_of_tendstoUniformlyOn {X V : Type*} [TopologicalSpace X]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] {n : ℕ} {K : Set X}
    (hK : IsCompact K) {J : ℕ → X → MatJet V n} {J₀ : X → MatJet V n}
    (hc : ContinuousOn J₀ K) (hdet : ∀ q ∈ K, (Matrix.of (J₀ q).1).det ≠ 0)
    (hu : TendstoUniformlyOn J J₀ atTop K) :
    ∃ L : Set (MatJet V n), IsCompact L ∧ (∀ P ∈ L, (Matrix.of P.1).det ≠ 0) ∧
      ∀ᶠ k in atTop, ∀ q ∈ K, J k q ∈ L := by
  have hJK : IsCompact (J₀ '' K) := hK.image_of_continuousOn hc
  have hUo : IsOpen {P : MatJet V n | (Matrix.of P.1).det ≠ 0} :=
    isOpen_ne_fun ((continuous_matrix (f := fun G : Fin n → Fin n → ℝ => Matrix.of G)
      fun a' b' => continuous_apply_apply a' b').matrix_det.comp continuous_fst)
      continuous_const
  have hJU : J₀ '' K ⊆ {P : MatJet V n | (Matrix.of P.1).det ≠ 0} := by
    rintro _ ⟨q, hq, rfl⟩
    exact hdet q hq
  obtain ⟨δ, hδ, hδU⟩ := hJK.exists_cthickening_subset_open hUo hJU
  refine ⟨Metric.cthickening δ (J₀ '' K), hJK.cthickening, fun P hP => hδU hP, ?_⟩
  filter_upwards [Metric.tendstoUniformlyOn_iff.1 hu δ hδ] with k hk q hq
  exact Metric.mem_cthickening_of_dist_le _ (J₀ q) δ _ (mem_image_of_mem J₀ hq)
    (by rw [dist_comm]; exact (hk q hq).le)

/-! ## The open children -/

/-- **(J2-a): the coordinate two-jet of a regular chart's metric is continuous** on the
chart region `{σ ∈ interior c.times, z ∈ c'.target}`.

*Why true.* The coefficients `(σ, z) ↦ G_∞(σ, z)_{lm} = lrstChartMetricCoord c c'
(σ, z, e_l, e_m)` (`e = chartModelBasis`) are `C^∞` there (`lrgt_contDiffAt_chartMetricCoord`
composed with the affine `(σ, z) ↦ (σ, z, e_l, e_m)`), so `G_∞` is jointly `C^∞` on the open
region; there `∂_z G_∞ = DG_∞ ∘ inr` and `∂_z² G_∞ = D(DG_∞ ∘ inr) ∘ inr` are continuous
(`ContDiffAt.fderiv_right`, `fderiv` of `z ↦ G(σ, z)` by the chain rule with `z ↦ (σ, z)`).
Size 40-70 lines.

*Refute check.* The flat chart `c'⁻¹ = id`, `g'_σ = g_eucl`: `J_∞ ≡ (I, 0, 0)`. -/
def LimitRowChartLimitJetContinuousStatement : Prop :=
  ∀ {I : Set ℝ} (F : MetricFlow.{u} I) (c : F.RegularChart)
    (c' : OpenPartialHomeomorph c.Carrier (EuclideanSpace ℝ (Fin c.dim))),
    c' ∈ atlas (EuclideanSpace ℝ (Fin c.dim)) c.Carrier →
    ContinuousOn (lrsChartLimitJet c c') {q | q.1 ∈ interior c.times ∧ q.2 ∈ c'.target}

/-- The partial `z`-derivative of a function on `ℝ × V` differentiable at `p`. -/
theorem lrsj_fderiv_slice {V F : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {K : ℝ × V → F} {p : ℝ × V}
    (hK : DifferentiableAt ℝ K p) :
    fderiv ℝ (fun z => K (p.1, z)) p.2 =
      (fderiv ℝ K p).comp (ContinuousLinearMap.inr ℝ ℝ V) :=
  (hK.hasFDerivAt.comp p.2 (hasFDerivAt_prodMk_right p.1 p.2)).fderiv

/-- **The `z`-two-jet of a jointly smooth function on an open set of `ℝ × V` is continuous.** -/
theorem lrsj_continuousOn_jet2_slice {V F : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {G : ℝ × V → F} {U : Set (ℝ × V)}
    (hU : IsOpen U) (hG : ContDiffOn ℝ ∞ G U) :
    ContinuousOn (fun q : ℝ × V => jet2 (fun z => G (q.1, z)) q.2) U := by
  have hdG : ContDiffOn ℝ ∞ (fderiv ℝ G) U := hG.fderiv_of_isOpen hU (by simp)
  have hH : ContDiffOn ℝ ∞
      (fun p => (fderiv ℝ G p).comp (ContinuousLinearMap.inr ℝ ℝ V)) U :=
    hdG.clm_comp contDiffOn_const
  have hdiff : ∀ p ∈ U, DifferentiableAt ℝ G p := fun p hp =>
    (hG.contDiffAt (hU.mem_nhds hp)).differentiableAt (by simp)
  have hdiffH : ∀ p ∈ U, DifferentiableAt ℝ
      (fun p => (fderiv ℝ G p).comp (ContinuousLinearMap.inr ℝ ℝ V)) p := fun p hp =>
    (hH.contDiffAt (hU.mem_nhds hp)).differentiableAt (by simp)
  have heq : ∀ q ∈ U, jet2 (fun z => G (q.1, z)) q.2 =
      (G q, (fderiv ℝ G q).comp (ContinuousLinearMap.inr ℝ ℝ V),
        (fderiv ℝ (fun p => (fderiv ℝ G p).comp (ContinuousLinearMap.inr ℝ ℝ V)) q).comp
          (ContinuousLinearMap.inr ℝ ℝ V)) := by
    intro q hq
    have h1 := lrsj_fderiv_slice (hdiff q hq)
    have hc : Continuous (fun y : V => ((q.1, y) : ℝ × V)) := by fun_prop
    have hev : (fun y => fderiv ℝ (fun z => G (q.1, z)) y) =ᶠ[𝓝 q.2]
        (fun y => (fun p => (fderiv ℝ G p).comp (ContinuousLinearMap.inr ℝ ℝ V)) (q.1, y)) := by
      filter_upwards [hc.continuousAt.preimage_mem_nhds (hU.mem_nhds hq)] with y hy
      exact lrsj_fderiv_slice (p := (q.1, y)) (hdiff _ hy)
    have h2 := lrsj_fderiv_slice (hdiffH q hq)
    simp only [jet2]
    rw [h1, hev.fderiv_eq, h2]
  have hc : ContinuousOn (fun q => (G q, (fderiv ℝ G q).comp (ContinuousLinearMap.inr ℝ ℝ V),
      (fderiv ℝ (fun p => (fderiv ℝ G p).comp (ContinuousLinearMap.inr ℝ ℝ V)) q).comp
        (ContinuousLinearMap.inr ℝ ℝ V))) U :=
    hG.continuousOn.prodMk (hH.continuousOn.prodMk
      ((hH.continuousOn_fderiv_of_isOpen hU (by simp)).clm_comp continuousOn_const))
  exact hc.congr heq

/-- **(J2-a) holds.** -/
theorem lrsChartLimitJet_continuousOn : LimitRowChartLimitJetContinuousStatement.{u} := by
  intro I F c c' hc'
  set U : Set (ℝ × EuclideanSpace ℝ (Fin c.dim)) :=
    {q | q.1 ∈ interior c.times ∧ q.2 ∈ c'.target} with hUdef
  have hU : IsOpen U :=
    (isOpen_interior.preimage continuous_fst).inter (c'.open_target.preimage continuous_snd)
  set G : ℝ × EuclideanSpace ℝ (Fin c.dim) →
      Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin c.dim))) →
        Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin c.dim))) → ℝ :=
    fun q => coefficientGram (pullbackMetricCoefficients (c.metric q.1) c'.symm) q.2 with hGdef
  have hG : ContDiffOn ℝ ∞ G U := by
    intro q hq
    refine ContDiffAt.contDiffWithinAt ?_
    refine contDiffAt_pi.2 fun l => contDiffAt_pi.2 fun m => ?_
    have hca := lrgt_contDiffAt_chartMetricCoord c hc'
      (x := (q.1, q.2, chartModelBasis (EuclideanSpace ℝ (Fin c.dim)) l,
        chartModelBasis (EuclideanSpace ℝ (Fin c.dim)) m)) hq.1 hq.2
    have hf : ContDiff ℝ ∞ (fun p : ℝ × EuclideanSpace ℝ (Fin c.dim) =>
        (p.1, p.2, chartModelBasis (EuclideanSpace ℝ (Fin c.dim)) l,
          chartModelBasis (EuclideanSpace ℝ (Fin c.dim)) m)) :=
      contDiff_fst.prodMk (contDiff_snd.prodMk contDiff_const)
    refine (hca.comp q hf.contDiffAt).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun x => ?_)
    simp only [hGdef, coefficientGram_apply, pullbackMetricCoefficients_apply,
      lrstChartMetricCoord, Function.comp_apply]
  exact lrsj_continuousOn_jet2_slice hU hG

variable (E) in
/-- **Child (J1-a): the coordinate two-jets converge uniformly to the limit jet** on `B̄(w, ε)`.
Setting of `LimitRowScalarChartJetC1Statement`.

*Why true.* `B̄(w, ε) × B̄(0, 1)² ⊆ lrstChartRegion c c' ℛ*` (it lies in `B(w, 2ε)`) is compact;
`D.joint_metric` with `p = 2` gives `C²` convergence there of `lrstRowMetricCoord g_k T_k
(D.map k) c c'` to `lrstChartMetricCoord c c'`. For `σ ∈ c.times`,
`J_k(σ, z)` and `J_∞(σ, z)` are the values and first two `z`-derivatives of these coefficients
at `(σ, z, e_l, e_m)` (`lrstRead_slice_eq`; `e_l = chartModelBasis` vectors, of norm `≤ C_d`,
so rescale to the unit balls by bilinearity); the `z`-derivatives are restrictions of the full
iterated derivatives (smoothness on the open region over `D.domain k`, eventually by
`D.exhausts`, as in `lrhcgD_rowMetric_contDiffAt` via `D.toPrimeOfId.toMaps`), so
`‖J_k - J_∞‖ ≤ C_d (‖G_k - G_∞‖_{C²})` uniformly (the partial-derivative identities of
`lrsj_continuousOn_jet2_slice`, `lrsj_fderiv_slice`). Size 80-120 lines.

*Refute check.* Flat static rows, `D` the identity read: `J_k = J_∞ = (I, 0, 0)`. -/
def LimitRowScalarChartJetUniformStatement : Prop :=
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
    TendstoUniformlyOn
      (fun k => lrsChartJet (Z (φ k)).S.base.metric (Z (φ k)).T
        (lrstRead (D.map k) (Z (φ k)).p c c'))
      (lrsChartLimitJet c c') atTop (Metric.closedBall w ε)

variable (E) in
/-- **Child (J1-b): the coordinate two-jets are eventually uniformly `C¹`** on `B̄(w, ε)`.
Setting of `LimitRowScalarChartJetC1Statement`.

*Why true.* Eventually `B̄(w, 3ε/2)` lies in the chart region over `D.domain k`
(`D.exhausts`), where `Ψ_k` is smooth (`D.joint_smooth`) and the row metric jointly smooth,
so `G_k(σ, z) = (lrstRowMetricCoord … (σ, z, e_l, e_m))_{lm}` is `C^∞` on the open
`B(w, 3ε/2)` and `J_k = (G_k, D G_k ∘ inr, D(DG_k ∘ inr) ∘ inr)` there; hence `J_k` is
differentiable on `B̄(w, ε)` and `‖DJ_k‖ ≤ C_d (‖DG_k‖ + ‖D²G_k‖ + ‖D³G_k‖)`, which
`D.joint_metric` with `p = 3` on `B̄(w, ε) × B̄(0, 1)²` bounds uniformly in `k` (the `C^r`
bounds of `lrhcgD_inputJetBound`, `(z, σ)` order, by the swap isometry). Size 100-150 lines.

*Refute check.* Flat static rows, `D` the identity read: `DJ_k = 0`. -/
def LimitRowScalarChartJetDerivBoundStatement : Prop :=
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
      DifferentiableAt ℝ (lrsChartJet (Z (φ k)).S.base.metric (Z (φ k)).T
          (lrstRead (D.map k) (Z (φ k)).p c c')) q ∧
        ‖fderiv ℝ (lrsChartJet (Z (φ k)).S.base.metric (Z (φ k)).T
          (lrstRead (D.map k) (Z (φ k)).p c c')) q‖ ≤ B

/-! ## The glue -/

/-- **(R-jet-C¹) over (J1-a), (J1-b) and (J2-a).** -/
theorem limitRowScalarChartJetC1_of_children
    (hU : LimitRowScalarChartJetUniformStatement.{u} E)
    (hD : LimitRowScalarChartJetDerivBoundStatement.{u} E)
    (hC : LimitRowChartLimitJetContinuousStatement.{u}) :
    LimitRowScalarChartJetC1Statement.{u} E := by
  intro _ Y Z hlim φ R C hZ M a hlt hS hI hIn hcompat D c c' hc' w ε hε hball
  have hK : Metric.closedBall w ε ⊆
      lrstChartRegion₀ c c' (limitRowStar Z φ R C M a hI hIn hcompat) :=
    (Metric.closedBall_subset_ball (by linarith)).trans hball
  obtain ⟨L, hLc, hLdet, hev⟩ := exists_compact_nondeg_of_tendstoUniformlyOn
    (isCompact_closedBall w ε)
    ((hC R.flow c c' hc').mono fun q hq => ⟨(hK hq).1, (hK hq).2.1⟩)
    (fun q hq => lrsChartLimitJet_det_ne_zero c hc' (hK hq).2.1)
    (hU Z hlim φ R C hZ M a hlt hS hI hIn hcompat D c c' hc' w ε hε hball)
  obtain ⟨B, hB⟩ := hD Z hlim φ R C hZ M a hlt hS hI hIn hcompat D c c' hc' w ε hε hball
  refine ⟨L, hLc, hLdet, B, ?_⟩
  filter_upwards [hev, hB] with k hk hBk q hq
  exact ⟨hk q hq, (hBk q hq).1, (hBk q hq).2⟩

/-- **(R-jet-C¹) over (J1-a) and (J1-b)** ((J2-a) is proved). -/
theorem limitRowScalarChartJetC1_of_uniform_derivBound
    (hU : LimitRowScalarChartJetUniformStatement.{u} E)
    (hD : LimitRowScalarChartJetDerivBoundStatement.{u} E) :
    LimitRowScalarChartJetC1Statement.{u} E :=
  limitRowScalarChartJetC1_of_children hU hD lrsChartLimitJet_continuousOn

/-! ## R-ball and hDevWA over the children -/

/-- **R-ball over (J1-a) and (J1-b).** -/
theorem limitRowScalarJetChartBall_of_jetC1Children
    (hU : LimitRowScalarChartJetUniformStatement.{u} E)
    (hD : LimitRowScalarChartJetDerivBoundStatement.{u} E) :
    LimitRowScalarJetChartBallStatement.{u} E :=
  limitRowScalarJetChartBall_of_jetC1 (limitRowScalarChartJetC1_of_uniform_derivBound hU hD)

/-- **hDevWA over 18 open leaves**, with (R-jet-C¹) discharged over (J1-a) and (J1-b). -/
theorem weakBckwdsFlatDevelopmentWA_of_frontier_jetC1Children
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
    (hU : LimitRowScalarChartJetUniformStatement.{u} E)
    (hD : LimitRowScalarChartJetDerivBoundStatement.{u} E)
    (hLap : WeakBckwdsDevRowSliceAtomJetStatement'.{u} E sliceJetLaplacianAtom)
    (hGrad : WeakBckwdsDevRowSliceAtomJetStatement'.{u} E sliceJetGradSqAtom)
    (hPot : WeakBckwdsDevRowSliceAtomJetStatement'.{u} E sliceJetPotentialAtom) :
    WeakBckwdsFlatDevelopmentWAStatement.{u} E :=
  weakBckwdsFlatDevelopmentWA_of_frontier_jetC1 hB2 hreg hsv hb1 hb2 hB3c hKPlo hKPup hFCQ
    hSC hCapRow hFarCoord hVol (limitRowScalarChartJetC1_of_uniform_derivBound hU hD) hLap
    hGrad hPot

end RicciFlow.Bamler.Structure
