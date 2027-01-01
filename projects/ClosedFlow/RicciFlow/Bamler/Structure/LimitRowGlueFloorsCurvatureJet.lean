/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Thm1560RicciEnergyFloorsProof
import DifferentialGeometry.Geometry.Curvature.Coordinates.MetricJet.CurvatureFromJet
import DifferentialGeometry.Geometry.Curvature.LocalPullbackRicci

/-! # `|Rm|²` as a function of the metric two-jet

The Riemann analogue of `ricNormJet` (`Thm1560RicciEnergyFloorsProof.lean`), used for the
curvature child of the glued-map radius floor (Bamler II, arXiv v2 `synthflow31-arxiv-2.tex`,
`Thm_smooth_convergence`, Theorem 9.31; journal Theorem 9.21(a), order `2`).

* `rmCompJet V J a`: the component `Rm(e_{a 0}, e_{a 1}, e_{a 2}, e_{a 3})` of the curvature
  of a metric with two-jet `J` (`metricRm04StandardAt_centeredChartBasis_eq_jet`).
* `rmNormJet V J = Σ J⁻¹ J⁻¹ J⁻¹ J⁻¹ rmCompJet rmCompJet`, smooth near non-degenerate jets.
* `rm04_mfderiv_eq_rmCompJet`, `normSq_rm04_eq_rmNormJet`: naturality in a local
  parametrization `ψ` with injective differential and `dim V = dim M'`.
* `exists_rmNormJet_close`, `eventually_rmNormJet_le`: near a compact set of non-degenerate
  jets `rmNormJet` is uniformly continuous, so `C^∞`-converging Gram matrices have
  eventually bounded `rmNormJet` of their spatial two-jets on compacta.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.CheegerGromovCompactness
open scoped Manifold ContDiff Topology
namespace RicciFlow.Bamler.Structure

section RmNormJet

open DifferentialGeometry.Analysis DifferentialGeometry.Tensor.Coordinates
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry

variable (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- The jet expression `Σ_{l'} J_{a₃ l'} R(J)_{a₂ a₀ a₁}{}^{l'}` of the curvature component
`Rm(e_{a 0}, e_{a 1}, e_{a 2}, e_{a 3})` of a metric with two-jet `J`. -/
def rmCompJet (J : MatJet V (Module.finrank ℝ V)) (a : Fin 4 → Fin (Module.finrank ℝ V)) : ℝ :=
  ∑ l' : Fin (Module.finrank ℝ V),
    J.1 (a 3) l' * jetRiemann (chartModelBasis V) J (a 2) (a 0) (a 1) l'

/-- `|Rm|²` as a function of a metric two-jet: `Σ J⁻¹ J⁻¹ J⁻¹ J⁻¹ rmCompJet rmCompJet`. -/
def rmNormJet (J : MatJet V (Module.finrank ℝ V)) : ℝ :=
  ∑ a : Fin 4 → Fin (Module.finrank ℝ V), ∑ b : Fin 4 → Fin (Module.finrank ℝ V),
    (∏ l : Fin 4, (Matrix.of J.1)⁻¹ (a l) (b l)) * rmCompJet V J a * rmCompJet V J b

variable {V}

/-- `rmCompJet` is smooth near non-degenerate jets. -/
theorem contDiffAt_rmCompJet {J : MatJet V (Module.finrank ℝ V)}
    (hJ : (Matrix.of J.1).det ≠ 0) (a : Fin 4 → Fin (Module.finrank ℝ V)) :
    ContDiffAt ℝ ∞ (fun J' => rmCompJet V J' a) J := by
  unfold rmCompJet
  exact ContDiffAt.sum fun l' _ => (contDiff_jetVal (a 3) l').contDiffAt.mul
    (contDiffAt_jetRiemann (chartModelBasis V) hJ (a 2) (a 0) (a 1) l')

/-- `rmNormJet` is continuous at non-degenerate jets. -/
theorem continuousAt_rmNormJet {J : MatJet V (Module.finrank ℝ V)}
    (hJ : (Matrix.of J.1).det ≠ 0) : ContinuousAt (rmNormJet V) J := by
  have h : ContDiffAt ℝ ∞ (rmNormJet V) J := by
    unfold rmNormJet
    exact ContDiffAt.sum fun a _ => ContDiffAt.sum fun b _ =>
      ((contDiffAt_prod fun l _ => contDiffAt_jetInvGram hJ (a l) (b l)).mul
        (contDiffAt_rmCompJet hJ a)).mul (contDiffAt_rmCompJet hJ b)
  exact h.continuousAt

variable {E' M' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [TopologicalSpace M'] [ChartedSpace E' M'] [IsManifold 𝓘(ℝ, E') ∞ M'] [T2Space M']

/-- **Naturality of the curvature components in a local parametrization.** If `ψ : V → M'` is
smooth with injective differential on an open `U` and `dim V = dim M'`, then
`Rm_g(dψ e_{a 0}, …, dψ e_{a 3})` at `ψ y₀` is `rmCompJet` of the two-jet of the pulled back
Gram matrix at `y₀`. -/
theorem rm04_mfderiv_eq_rmCompJet (g : SmoothRiemannianMetric 𝓘(ℝ, E') M') {ψ : V → M'}
    {U : Set V} (hU : IsOpen U) (hψ : ContMDiffOn 𝓘(ℝ, V) 𝓘(ℝ, E') ∞ ψ U)
    (hinj : ∀ y ∈ U, Function.Injective (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, E') ψ y))
    (hdim : Module.finrank ℝ V = Module.finrank ℝ E') {y₀ : V} (hy₀ : y₀ ∈ U)
    (a : Fin 4 → Fin (Module.finrank ℝ V)) :
    metricRm04StandardAt g (ψ y₀)
        (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, E') ψ y₀ (chartModelBasis V (a 0)))
        (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, E') ψ y₀ (chartModelBasis V (a 1)))
        (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, E') ψ y₀ (chartModelBasis V (a 2)))
        (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, E') ψ y₀ (chartModelBasis V (a 3))) =
      rmCompJet V (jet2 (coefficientGram (pullbackMetricCoefficients g ψ)) y₀) a := by
  let W : TopologicalSpace.Opens V := ⟨U, hU⟩
  let Ψ : W → M' := fun x => ψ x
  have : SigmaCompactSpace W :=
    isSigmaCompact_iff_sigmaCompactSpace.mp
      (DifferentialGeometry.Geometry.isSigmaCompact_of_isOpen 𝓘(ℝ, V) hU)
  have hΨ : ContMDiff 𝓘(ℝ, V) 𝓘(ℝ, E') ∞ Ψ :=
    hψ.comp_contMDiff contMDiff_subtype_val (fun x => x.2)
  have hdΨ (x : W) (v : V) :
      mfderiv 𝓘(ℝ, V) 𝓘(ℝ, E') Ψ x v = mfderiv 𝓘(ℝ, V) 𝓘(ℝ, E') ψ x v := by
    have hψx : MDifferentiableAt 𝓘(ℝ, V) 𝓘(ℝ, E') ψ (x : V) :=
      ((hψ x x.2).contMDiffAt (hU.mem_nhds x.2)).mdifferentiableAt (by simp)
    have hval : MDifferentiableAt 𝓘(ℝ, V) 𝓘(ℝ, V) (Subtype.val : W → V) x :=
      (contMDiff_subtype_val (n := ∞)).contMDiffAt.mdifferentiableAt (by simp)
    have h := mfderiv_comp x hψx hval
    change mfderiv 𝓘(ℝ, V) 𝓘(ℝ, E') (ψ ∘ Subtype.val) x v = _
    rw [h]
    change mfderiv 𝓘(ℝ, V) 𝓘(ℝ, E') ψ x (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) Subtype.val x v) = _
    rw [DifferentialGeometry.mfderiv_subtype_val_apply (I := 𝓘(ℝ, V)) W x v]
  have hloc : IsLocalDiffeomorph 𝓘(ℝ, V) 𝓘(ℝ, E') ∞ Ψ :=
    DifferentialGeometry.Topology.Manifold.isLocalDiffeomorph_of_injective_mfderiv Ψ hΨ
      (fun x v w hvw => hinj x x.2 ((hdΨ x v).symm.trans (hvw.trans (hdΨ x w)))) hdim
  let h := DifferentialGeometry.localPullMetric g Ψ hloc
  let p : W := ⟨y₀, hy₀⟩
  have hpe : extChartAt 𝓘(ℝ, V) p p = y₀ := rfl
  have hgram (z : W) (l m : Fin (Module.finrank ℝ V)) :
      chartGramMatrix h p z l m =
        DifferentialGeometry.Geometry.pullbackMetricCoefficients g ψ (z : V)
          (chartModelBasis V l) (chartModelBasis V m) := by
    rw [chartGramMatrix_apply, ChartScalar.chartBasisVecFiber_opens_model' W p z l,
      ChartScalar.chartBasisVecFiber_opens_model' W p z m]
    refine (DifferentialGeometry.localPullMetric_inner g Ψ hloc z _ _).trans ?_
    rw [hdΨ, hdΨ]
    rfl
  have hev : chartGramPi h p =ᶠ[𝓝 y₀]
      coefficientGram (DifferentialGeometry.Geometry.pullbackMetricCoefficients g ψ) := by
    have ht := extChartAt_target_mem_nhds (I := 𝓘(ℝ, V)) p
    rw [hpe] at ht
    filter_upwards [ht] with y hy
    funext l m
    rw [chartGramPi_apply, chartGramOnE_def, hgram, ChartScalar.extChartAt_opens_model_symm' W p hy,
      coefficientGram_apply]
  have hbasis (i : Fin (Module.finrank ℝ V)) :
      centeredChartTangentBasis (I := 𝓘(ℝ, V)) p i = chartModelBasis V i := by
    rw [← DifferentialGeometry.Geometry.Connection.chartBasisVecFiber_self (I := 𝓘(ℝ, V)) p i,
      ChartScalar.chartBasisVecFiber_opens_model' W p p i]
  have hT : IsOpen (extChartAt 𝓘(ℝ, V) p).target := isOpen_extChartAt_target p
  have hmem : extChartAt 𝓘(ℝ, V) p p ∈ (extChartAt 𝓘(ℝ, V) p).target := mem_extChartAt_target p
  have hcdAt : ∀ w ∈ (extChartAt 𝓘(ℝ, V) p).target, ContDiffAt ℝ ∞ (chartGramPi h p) w :=
    fun w hw => contDiffAt_pi.2 fun l => contDiffAt_pi.2 fun m =>
      (chartGramOnE_contDiffOn h p l m).contDiffAt (hT.mem_nhds hw)
  have hG : DifferentiableAt ℝ (chartGramPi h p) (extChartAt 𝓘(ℝ, V) p p) :=
    (hcdAt _ hmem).differentiableAt (by simp)
  have hG1 : ∀ᶠ w in 𝓝 (extChartAt 𝓘(ℝ, V) p p), DifferentiableAt ℝ (chartGramPi h p) w :=
    Filter.eventually_of_mem (hT.mem_nhds hmem) fun w hw =>
      (hcdAt w hw).differentiableAt (by simp)
  have hG2 : DifferentiableAt ℝ (fun w => fderiv ℝ (chartGramPi h p) w)
      (extChartAt 𝓘(ℝ, V) p p) :=
    (((hcdAt _ hmem).of_le (by decide : (2 : ℕ∞) ≤ ∞)).fderiv_right
      (m := 1) (n := 2) (by decide)).differentiableAt (by simp)
  have hjet := metricRm04StandardAt_centeredChartBasis_eq_jet h p hG hG1 hG2
    (a 0) (a 1) (a 2) (a 3)
  rw [hbasis, hbasis, hbasis, hbasis, hpe, jet2_congr_of_eventuallyEq hev] at hjet
  have hpull := metricRm04StdAt_localPullMetric g Ψ hloc p (chartModelBasis V (a 0))
    (chartModelBasis V (a 1)) (chartModelBasis V (a 2)) (chartModelBasis V (a 3))
  rw [hdΨ, hdΨ, hdΨ, hdΨ] at hpull
  change metricRm04StandardAt g (Ψ p) _ _ _ _ = _
  rw [← hpull, hjet]
  unfold rmCompJet
  refine Finset.sum_congr rfl fun l' _ => ?_
  rw [hgram]
  rfl

/-- **Naturality of `|Rm|²` in a local parametrization.** If `ψ : V → M'` is smooth with
injective differential on an open `U` and `dim V = dim M'`, then `|Rm_g|²_g(ψ y₀)` is
`rmNormJet` of the two-jet of the pulled back Gram matrix at `y₀`. -/
theorem normSq_rm04_eq_rmNormJet (g : SmoothRiemannianMetric 𝓘(ℝ, E') M') {ψ : V → M'}
    {U : Set V} (hU : IsOpen U) (hψ : ContMDiffOn 𝓘(ℝ, V) 𝓘(ℝ, E') ∞ ψ U)
    (hinj : ∀ y ∈ U, Function.Injective (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, E') ψ y))
    (hdim : Module.finrank ℝ V = Module.finrank ℝ E') {y₀ : V} (hy₀ : y₀ ∈ U) :
    normSq0S g (ψ y₀) 4 (metricRm04At g (ψ y₀)) =
      rmNormJet V (jet2 (coefficientGram (pullbackMetricCoefficients g ψ)) y₀) := by
  classical
  set L : V →L[ℝ] TangentSpace 𝓘(ℝ, E') (ψ y₀) := mfderiv 𝓘(ℝ, V) 𝓘(ℝ, E') ψ y₀ with hL
  set bas := chartModelBasis V with hbas
  set e : V ≃ₗ[ℝ] TangentSpace 𝓘(ℝ, E') (ψ y₀) :=
    LinearMap.linearEquivOfInjective L.toLinearMap (hinj y₀ hy₀) hdim with he
  set b := bas.map e with hb
  have hbapp (l) : b l = L (bas l) := by
    rw [hb, Module.Basis.map_apply]
    rfl
  set J := jet2 (coefficientGram (pullbackMetricCoefficients g ψ)) y₀ with hJ
  have hJ1 : Matrix.of J.1 = Matrix.of fun i j => g.inner (ψ y₀) (b i) (b j) := by
    ext i j
    simp only [hJ, jet2, Matrix.of_apply, coefficientGram_apply,
      pullbackMetricCoefficients_apply, hbapp]
    rfl
  have hdet : (Matrix.of J.1).det ≠ 0 :=
    ChartScalar.det_coefficientGram_ne_zero' fun v hv =>
      pullbackMetricCoefficients_pos g (hinj y₀ hy₀) hv
  have hinv : MetricInverseInBasis g (ψ y₀) b (fun i j => (Matrix.of J.1)⁻¹ i j) := by
    intro i j
    have hu : IsUnit (Matrix.of J.1).det := isUnit_iff_ne_zero.2 hdet
    have h1 := congrFun (congrFun (Matrix.nonsing_inv_mul (Matrix.of J.1) hu) i) j
    have h2 := congrFun (congrFun (Matrix.mul_nonsing_inv (Matrix.of J.1) hu) i) j
    rw [Matrix.mul_apply, Matrix.one_apply] at h1 h2
    rw [hJ1] at h1 h2
    simp only [Matrix.of_apply] at h1 h2
    rw [← hJ1] at h1 h2
    exact ⟨h1, h2⟩
  rw [normSq0S_eq_coord g (ψ y₀) 4 b _ hinv]
  simp only [coordInner0S, tensor0SComponent]
  unfold rmNormJet
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => ?_
  have hR (a : Fin 4 → Fin (Module.finrank ℝ V)) :
      metricRm04At g (ψ y₀) (fun i => b (a i)) = rmCompJet V J a := by
    have hv : (fun i => b (a i)) =
        vec4 (I := 𝓘(ℝ, E')) (x := ψ y₀) (b (a 0)) (b (a 1)) (b (a 2)) (b (a 3)) := by
      funext i
      fin_cases i <;> rfl
    rw [hv, ← metricRm04StandardAt_apply, hbapp, hbapp, hbapp, hbapp]
    exact rm04_mfderiv_eq_rmCompJet g hU hψ hinj hdim hy₀ a
  rw [hR a, hR c]

/-- **`|Rm|²` from a non-degenerate Gram matrix.** If the pulled back Gram matrix of a smooth
`ψ` on an open `W` is a continuous `Gm`, then at any `y₀ ∈ W` with `det Gm y₀ ≠ 0` the norm
`|Rm_g|²(ψ y₀)` is `rmNormJet` of the two-jet of `Gm`. -/
theorem normSq_rm04_eq_rmNormJet_of_det (g : SmoothRiemannianMetric 𝓘(ℝ, E') M')
    {ψ : V → M'} {W : Set V} (hW : IsOpen W)
    {Gm : V → Fin (Module.finrank ℝ V) → Fin (Module.finrank ℝ V) → ℝ}
    (hGψ : coefficientGram (pullbackMetricCoefficients g ψ) = Gm) (hGc : ContinuousOn Gm W)
    (hψ : ContMDiffOn 𝓘(ℝ, V) 𝓘(ℝ, E') ∞ ψ W)
    (hdim : Module.finrank ℝ V = Module.finrank ℝ E') {y₀ : V} (hy₀ : y₀ ∈ W)
    (hdet : (Matrix.of (Gm y₀)).det ≠ 0) :
    normSq0S g (ψ y₀) 4 (metricRm04At g (ψ y₀)) = rmNormJet V (jet2 Gm y₀) := by
  have hdc : ContinuousOn (fun y => (Matrix.of (Gm y)).det) W :=
    (Continuous.matrix_det (by exact continuous_id)).comp_continuousOn hGc
  have hUo := hdc.isOpen_inter_preimage hW (isOpen_compl_singleton (x := (0 : ℝ)))
  rw [← hGψ]
  refine normSq_rm04_eq_rmNormJet g hUo (hψ.mono inter_subset_left) (fun y hy => ?_) hdim
    ⟨hy₀, hdet⟩
  refine injective_mfderiv_of_det_ne_zero g ψ y ?_
  rw [hGψ]
  exact hy.2

/-- **`rmNormJet` is uniformly continuous near a compact set of non-degenerate jets**, and
jets close to it stay non-degenerate. -/
theorem exists_rmNormJet_close {S : Set (MatJet V (Module.finrank ℝ V))} (hS : IsCompact S)
    (hSd : ∀ J ∈ S, (Matrix.of J.1).det ≠ 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ J ∈ S, ∀ J' : MatJet V (Module.finrank ℝ V), dist J' J ≤ ρ →
      (Matrix.of J'.1).det ≠ 0 ∧ |rmNormJet V J' - rmNormJet V J| < ε := by
  let Mat := Fin (Module.finrank ℝ V) → Fin (Module.finrank ℝ V) → ℝ
  have : FiniteDimensional ℝ (V →L[ℝ] Mat) := ContinuousLinearMap.finiteDimensional
  have : FiniteDimensional ℝ (V →L[ℝ] V →L[ℝ] Mat) := ContinuousLinearMap.finiteDimensional
  have : ProperSpace Mat := FiniteDimensional.proper ℝ Mat
  have : ProperSpace (V →L[ℝ] Mat) := FiniteDimensional.proper ℝ (V →L[ℝ] Mat)
  have : ProperSpace (V →L[ℝ] V →L[ℝ] Mat) := FiniteDimensional.proper ℝ (V →L[ℝ] V →L[ℝ] Mat)
  have : ProperSpace (MatJet V (Module.finrank ℝ V)) :=
    (inferInstance : ProperSpace (Mat × (V →L[ℝ] Mat) × (V →L[ℝ] V →L[ℝ] Mat)))
  have hdc : Continuous fun J : MatJet V (Module.finrank ℝ V) => (Matrix.of J.1).det :=
    Continuous.matrix_det (by exact continuous_fst)
  have hVo : IsOpen {J : MatJet V (Module.finrank ℝ V) | (Matrix.of J.1).det ≠ 0} :=
    isOpen_ne.preimage hdc
  obtain ⟨δ, hδ, hδV⟩ := hS.exists_cthickening_subset_open hVo hSd
  have hT : IsCompact (Metric.cthickening δ S) := hS.cthickening
  have hAc : ContinuousOn (rmNormJet V) (Metric.cthickening δ S) := fun J hJ =>
    (continuousAt_rmNormJet (hδV hJ)).continuousWithinAt
  obtain ⟨ρ₀, hρ₀, h⟩ :=
    Metric.uniformContinuousOn_iff.mp (hT.uniformContinuousOn_of_continuous hAc) ε hε
  refine ⟨min (ρ₀ / 2) δ, lt_min (half_pos hρ₀) hδ, fun J hJ J' hJ' => ?_⟩
  have hJ'T : J' ∈ Metric.cthickening δ S :=
    Metric.mem_cthickening_of_dist_le J' J δ S hJ (hJ'.trans (min_le_right _ _))
  refine ⟨hδV hJ'T, ?_⟩
  have h1 := h J' hJ'T J (Metric.self_subset_cthickening S hJ)
    (hJ'.trans_lt (by linarith [min_le_left (ρ₀ / 2) δ]))
  rw [Real.dist_eq] at h1
  exact h1

end RmNormJet

open DifferentialGeometry.Analysis DifferentialGeometry.Tensor.Coordinates
  DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry in
/-- **`rmNormJet` of converging spatial two-jets is eventually bounded on compacta.** If
`G_n → G₀` in `C^∞` on compacta of an open `U₀` and the limit two-jets are non-degenerate on a
compact `K ⊆ U₀`, then for some `B`, eventually the row jets are non-degenerate on `K` with
`rmNormJet ≤ B`. -/
theorem eventually_rmNormJet_le {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] {U₀ K : Set (ℝ × V)} (hU₀o : IsOpen U₀) (hKc : IsCompact K)
    (hKU₀ : K ⊆ U₀)
    {G : ℕ → ℝ × V → Fin (Module.finrank ℝ V) → Fin (Module.finrank ℝ V) → ℝ}
    {G₀ : ℝ × V → Fin (Module.finrank ℝ V) → Fin (Module.finrank ℝ V) → ℝ}
    (hGs : ∀ n, ContDiffOn ℝ ∞ (G n) U₀) (hG₀s : ContDiffOn ℝ ∞ G₀ U₀)
    (hconv : MapCInfConvergenceOnCompacts U₀ G G₀)
    (hd₀ : ∀ q ∈ K, (Matrix.of (jet2 (fun y => G₀ (q.1, y)) q.2).1).det ≠ 0) :
    ∃ B : ℝ, ∃ n₀ : ℕ, ∀ n, n₀ ≤ n → ∀ q ∈ K,
      (Matrix.of (jet2 (fun y => G n (q.1, y)) q.2).1).det ≠ 0 ∧
      rmNormJet V (jet2 (fun y => G n (q.1, y)) q.2) ≤ B := by
  have hjet := RicciFlow.Analysis.Compactness.mapCInfConvergence_spatial_jet2 hU₀o hconv hGs hG₀s
  have hJ₀c :=
    (RicciFlow.Analysis.Compactness.contDiffOn_spatial_jet2 hU₀o hG₀s).continuousOn
  set S := (fun q : ℝ × V => jet2 (fun y => G₀ (q.1, y)) q.2) '' K with hSdef
  have hS₀c : IsCompact S := hKc.image_of_continuousOn (hJ₀c.mono hKU₀)
  have hSd : ∀ J ∈ S, (Matrix.of J.1).det ≠ 0 := by
    rintro _ ⟨q, hq, rfl⟩
    exact hd₀ q hq
  have hAc : ContinuousOn (rmNormJet V) S := fun J hJ =>
    (continuousAt_rmNormJet (hSd J hJ)).continuousWithinAt
  obtain ⟨B₀, hB₀⟩ := hS₀c.bddAbove_image hAc
  obtain ⟨ρ, hρ, hρc⟩ := exists_rmNormJet_close hS₀c hSd one_pos
  obtain ⟨n₀, hn₀⟩ := hjet K hKc hKU₀ 0 ρ hρ
  refine ⟨B₀ + 1, n₀, fun n hn q hq => ?_⟩
  have h1 := hn₀ n hn 0 le_rfl q hq
  rw [mapDerivNorm, norm_iteratedFDeriv_zero] at h1
  have hmemS : jet2 (fun y => G₀ (q.1, y)) q.2 ∈ S := ⟨q, hq, rfl⟩
  obtain ⟨hdet, hclose⟩ := hρc _ hmemS _ (by rw [dist_eq_norm]; exact h1)
  refine ⟨hdet, ?_⟩
  have hb := hB₀ ⟨_, hmemS, rfl⟩
  linarith [(abs_lt.1 hclose).2]

end RicciFlow.Bamler.Structure
