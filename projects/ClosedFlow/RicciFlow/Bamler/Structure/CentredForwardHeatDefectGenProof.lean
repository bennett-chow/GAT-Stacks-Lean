/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CentredForwardCoordinatesGenSplit
import RicciFlow.Bamler.Structure.CentredFlatCoreForwardC1bcProof
import RicciFlow.Bamler.Structure.HLimGenForwardWindowCompactness
import RicciFlow.Bamler.Structure.CentredForwardJointJetBoundsGenProof

/-! # The forward heat defect (C1c) in dimension `n`

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Lem_improve_rrm_10` (TeX line
7128, `□ y = 0` read in the charts). Target: child C1c of job J46,
`CentredForwardHeatDefectStatementGen E n Φ` (`CentredForwardCoordinatesGenSplit.lean:243`),
proved here over C1a (`CentredForwardJointJetBoundsStatementGen E n Φ`), the form accepted by
`centredForwardCoordinatesGen_of_jetBounds`.

*Port.* `centredForwardHeatDefect_of_jetBounds` (`CentredFlatCoreForwardC1bcProof.lean:187`).
The generic calculus of that file (`iteratedFDeriv_prodMk_slice_apply`,
`tendsto_jetLaplacian_sub_trace_of_filter`) is already dimension-free and is reused; only the
basis-vector bound is restated for `ℝ × ℝⁿ`. The `n = 4` inputs are replaced by their
dimension-free or dimension-`n` forms: `centredCoords_smooth_heat` by
`centredLinearAction_smooth_heat` (any number of coordinates), `rowMetricCoord_contDiffAt` by
`ClosedUnitRicciSource.rowMetricCoord_contDiffAt_hlimGen`, and `sliceChartLaplacianFormula` is
applied with chart dimension `d = n = dim E`.

In the chart, `∂_σ Y = Δ_{g(sᵢ + σ)} Y = G^{ab}(∂_a∂_b Y - Γ^c_ab ∂_c Y)`; flat window
convergence gives `G_ab → δ_ab` and `∂_l G_ab → 0` uniformly on `[-1/10, 1/10] × B̄(0, R)`, and
C1a bounds `∂Y`, `∂²Y` there; the coordinate Laplacian then differs from the Euclidean one by
`o(1)` along `atTop ×ˢ 𝓟 Q`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Geometry
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open RicciFlow.Analysis.Manifold.Coarea RicciFlow.Geometry.Operator
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected

/-- A multilinear map on `ℝ × ℝⁿ` evaluated at vectors `(0, e_a)` is bounded by its norm
(dimension-`n` form of `abs_iteratedFDeriv_inr_basisVec_le`). -/
theorem abs_iteratedFDeriv_inr_basisVec_le_gen {n m : ℕ}
    (f : ℝ × EuclideanSpace ℝ (Fin n) → ℝ) (q : ℝ × EuclideanSpace ℝ (Fin n))
    (v : Fin m → Fin n) :
    |iteratedFDeriv ℝ m f q (fun k => ((0 : ℝ), basisVec (v k)))| ≤
      ‖iteratedFDeriv ℝ m f q‖ := by
  have h := (iteratedFDeriv ℝ m f q).le_opNorm (fun k => ((0 : ℝ), basisVec (v k)))
  have hn : ∀ k, ‖((0 : ℝ), basisVec (v k))‖ = 1 := fun k => by
    rw [Prod.norm_def]
    change max ‖(0 : ℝ)‖ ‖EuclideanSpace.single (v k) (1 : ℝ)‖ = 1
    rw [norm_zero, show ‖EuclideanSpace.single (v k) (1 : ℝ)‖ = 1 by simp]
    exact max_eq_right zero_le_one
  simp only [hn, Finset.prod_const_one, mul_one, Real.norm_eq_abs] at h
  exact h

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **`CentredForwardHeatDefectStatementGen` (C1c) over C1a, for every `n`.** The heat
equation of the centred coordinates in the chart is `∂_σ Y = Δ_G Y` with `G` the pulled-back
metric (`sliceChartLaplacianFormula` with chart dimension `n`); flat window convergence gives
`G → δ` and `∂G → 0` uniformly on `[-1/10, 1/10] × B̄(0, R)`, and C1a bounds the first two
spatial derivatives of `Y` there. Port of `centredForwardHeatDefect_of_jetBounds`. -/
theorem centredForwardHeatDefectGen_of_jetBounds {n : ℕ} {Φ : FiberFloorPack.{u} E (n - 2)}
    (hJ : CentredForwardJointJetBoundsStatementGen.{u} E n Φ) :
    CentredForwardHeatDefectStatementGen.{u} E n Φ := by
  intro hdim A X y s p B δ D hrows φ hφ U χ hreg hflat R ε hε
  have hJ' := hJ hdim A X y s p B δ D hrows φ hφ U χ hreg hflat
  have hT : ∀ i, splittingStart (s i) (δ i) 1 ≤ s i - 100 :=
    fun i => splittingStart_le_sub_hundred (hrows.tol_pos i) (hrows.tol_le i)
  have hreg1 : ∀ i, Icc (s (φ i) - 1) (s (φ i) + 1) ⊆ (X (φ i)).domain.regular :=
    fun i t ht => hrows.regular (φ i) ⟨by linarith [hT (φ i), ht.1], by linarith [ht.2]⟩
  set N : ℕ := ⌈R⌉₊ with hN
  have hRN : R ≤ N := Nat.le_ceil R
  set Q : Set (ℝ × EuclideanSpace ℝ (Fin n)) := Icc (-1 / 10 : ℝ) (1 / 10) ×ˢ
    Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R with hQ
  have hQW : Q ⊆ Ioo (-1 / 9 : ℝ) (1 / 9) ×ˢ
      Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (N + 2) := by
    rintro ⟨σ, x⟩ ⟨hσ, hx⟩
    refine ⟨⟨by linarith [hσ.1], by linarith [hσ.2]⟩, ?_⟩
    rw [mem_ball_zero_iff]
    have := mem_closedBall_zero_iff.mp hx
    linarith
  have hQ1 : Q ⊆ Icc (-1 / 10 : ℝ) (1 / 10) ×ˢ
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) (N + 1) := by
    rintro ⟨σ, x⟩ ⟨hσ, hx⟩
    refine ⟨hσ, ?_⟩
    rw [mem_closedBall_zero_iff]
    have := mem_closedBall_zero_iff.mp hx
    linarith
  have hWo : IsOpen (Ioo (-1 / 9 : ℝ) (1 / 9) ×ˢ
      Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (N + 2)) :=
    isOpen_Ioo.prod Metric.isOpen_ball
  have hK : IsCompact (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R) :=
    isCompact_closedBall 0 R
  -- the pulled-back metrics and their flat limit
  set Bm : ℕ → ℝ → EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := fun i σ =>
    pullbackMetricCoefficients ((X (φ i)).data.S.base.metric (s (φ i) + σ)) (χ i)
    with hBm
  set F : ℕ → ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ×
      EuclideanSpace ℝ (Fin n) → ℝ := fun i =>
    rowMetricCoord (X (φ i)).data.S.base.metric (s (φ i)) (χ i)
      (OpenPartialHomeomorph.refl (EuclideanSpace ℝ (Fin n))) with hF
  set F₀ : ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ×
      EuclideanSpace ℝ (Fin n) → ℝ := fun q => inner ℝ q.2.2.1 q.2.2.2 with hF₀
  have hBF : ∀ i σ x u v, Bm i σ x u v = F i (σ, x, u, v) := fun _ _ _ _ _ => rfl
  have hmemK : ∀ q ∈ Q, ∀ a b : Fin n, ((q.1, q.2, basisVec a, basisVec b) :
      ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) ∈
        Icc (-1 / 8 : ℝ) (1 / 8) ×ˢ (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R ×ˢ
          (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 ×ˢ
            Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)) := by
    intro q hq a b
    exact ⟨⟨by linarith [hq.1.1], by linarith [hq.1.2]⟩, hq.2,
      mem_closedBall_zero_iff.mpr (by simp), mem_closedBall_zero_iff.mpr (by simp)⟩
  -- `G → δ`
  have hmet0 : ∀ ε' : ℝ, 0 < ε' → ∀ᶠ i in atTop, ∀ q ∈ Q, ∀ a b : Fin n,
      |Bm i q.1 q.2 (basisVec a) (basisVec b) - (1 : Matrix (Fin n) (Fin n) ℝ) a b| ≤ ε' := by
    intro ε' hε'
    obtain ⟨k0, hk0⟩ := hflat _ hK 0 ε' hε'
    filter_upwards [eventually_ge_atTop k0] with i hi q hq a b
    have hd := hk0 i hi 0 le_rfl _ (hmemK q hq a b)
    rw [mapDerivNorm, norm_iteratedFDeriv_zero, Real.norm_eq_abs] at hd
    have hinner : inner ℝ (basisVec a) (basisVec b) =
        (1 : Matrix (Fin n) (Fin n) ℝ) a b := by
      rw [EuclideanSpace.inner_single_left]
      by_cases hab : a = b
      · subst hab
        simp
      · simp [hab]
    rw [← hinner, hBF]
    exact hd
  -- `∂G → 0`
  have hmet1 : ∀ ε' : ℝ, 0 < ε' → ∀ᶠ i in atTop, ∀ q ∈ Q, ∀ k a b : Fin n,
      |fderiv ℝ (Bm i q.1) q.2 (basisVec k) (basisVec a) (basisVec b)| ≤ ε' := by
    intro ε' hε'
    obtain ⟨k0, hk0⟩ := hflat _ hK 1 ε' hε'
    filter_upwards [eventually_ge_atTop k0, hreg.2.1 _ hK] with i hi hKU q hq k a b
    obtain ⟨σ, x⟩ := q
    change |fderiv ℝ (Bm i σ) x (basisVec k) (basisVec a) (basisVec b)| ≤ ε'
    have hxU : x ∈ U i := hKU hq.2
    have hσ : σ ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [hq.1.1], by linarith [hq.1.2]⟩
    have hχ : ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, E) ∞ (χ i) x :=
      (hreg.2.2 i).1.contMDiffAt ((hreg.1 i).1.mem_nhds hxU)
    have hBd : DifferentiableAt ℝ (Bm i σ) x :=
      ((contDiffOn_pullback_metric_coefficients _ (hreg.1 i).1 (hreg.2.2 i).1).contDiffAt
        ((hreg.1 i).1.mem_nhds hxU)).differentiableAt (by simp)
    set ι : EuclideanSpace ℝ (Fin n) → ℝ × EuclideanSpace ℝ (Fin n) ×
        EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) :=
      fun x' => (σ, x', basisVec a, basisVec b) with hι
    set L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ × EuclideanSpace ℝ (Fin n) ×
        EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) :=
      (0 : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).prod
        ((ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))).prod
          (0 : EuclideanSpace ℝ (Fin n) →L[ℝ]
            EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))) with hL
    have hιd : HasFDerivAt ι L x :=
      (hasFDerivAt_const σ x).prodMk ((hasFDerivAt_id x).prodMk (hasFDerivAt_const _ x))
    have hFd : DifferentiableAt ℝ (F i) (ι x) :=
      ((X (φ i)).rowMetricCoord_contDiffAt_hlimGen (hreg1 i) (χ i)
        (OpenPartialHomeomorph.refl (EuclideanSpace ℝ (Fin n))) (y := ι x) hσ
        hχ).differentiableAt (by simp)
    have hF₀s : ContDiff ℝ ∞ F₀ :=
      (contDiff_fst.comp (contDiff_snd.comp contDiff_snd)).inner ℝ
        (contDiff_snd.comp (contDiff_snd.comp contDiff_snd))
    set G : ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ×
        EuclideanSpace ℝ (Fin n) → ℝ := fun y' => F i y' - F₀ y' with hG
    have hGd : DifferentiableAt ℝ G (ι x) :=
      hFd.sub (hF₀s.contDiffAt.differentiableAt (by simp))
    have e1 : fderiv ℝ (Bm i σ) x (basisVec k) (basisVec a) (basisVec b) =
        fderiv ℝ (fun x' => Bm i σ x' (basisVec a) (basisVec b)) x (basisVec k) := by
      have h := (hBd.hasFDerivAt.clm_apply (hasFDerivAt_const (basisVec a) x)).clm_apply
        (hasFDerivAt_const (basisVec b) x)
      rw [h.fderiv]
      simp
    have e2 : (fun x' => Bm i σ x' (basisVec a) (basisVec b)) =
        fun x' => G (ι x') + inner ℝ (basisVec a) (basisVec b) := by
      funext x'
      rw [hBF]
      simp only [hG, hι, hF₀]
      ring
    have e3 : fderiv ℝ (fun x' => G (ι x')) x = (fderiv ℝ G (ι x)).comp L :=
      (hGd.hasFDerivAt.comp x hιd).fderiv
    rw [e1, e2, fderiv_add_const, e3, ContinuousLinearMap.comp_apply]
    have hdir : ‖L (basisVec k)‖ ≤ 1 := by
      simp only [hL, ContinuousLinearMap.prod_apply, zero_apply,
        ContinuousLinearMap.id_apply]
      refine norm_prod_le_iff.mpr ⟨by simp, norm_prod_le_iff.mpr ⟨by simp, by simp⟩⟩
    have hd : ‖fderiv ℝ G (ι x)‖ ≤ ε' := by
      have h := hk0 i hi 1 le_rfl _ (hmemK (σ, x) hq a b)
      rw [mapDerivNorm, norm_iteratedFDeriv_one] at h
      exact h
    have hop := (fderiv ℝ G (ι x)).le_opNorm (L (basisVec k))
    rw [Real.norm_eq_abs] at hop
    calc _ ≤ _ := hop
      _ ≤ ε' * 1 := mul_le_mul hd hdir (norm_nonneg _) hε'.le
      _ = ε' := mul_one ε'
  -- the defect, one component at a time
  have hmain : ∀ j : Fin (n - 2), ∀ᶠ i in atTop, ∀ q ∈ Q,
      |fderiv ℝ (forwardChartCoordGen B y s p φ χ i j) q (1, 0) -
        ∑ a, iteratedFDeriv ℝ 2 (forwardChartCoordGen B y s p φ χ i j) q
          ![(0, EuclideanSpace.basisFun (Fin n) ℝ a),
            (0, EuclideanSpace.basisFun (Fin n) ℝ a)]| ≤ ε := by
    intro j
    obtain ⟨hsm, hbd⟩ := hJ' N j
    obtain ⟨C1, hC1⟩ := hbd 1
    obtain ⟨C2, hC2⟩ := hbd 2
    set Fc : ℕ → ℝ × EuclideanSpace ℝ (Fin n) → ℝ := fun i =>
      forwardChartCoordGen B y s p φ χ i j with hFc
    set Dj : ℕ × (ℝ × EuclideanSpace ℝ (Fin n)) → CoordJet n := fun r =>
      coordJet (Bm r.1 r.2.1) (fun v => Fc r.1 (r.2.1, v)) r.2.2 with hDj
    set lf : Filter (ℕ × (ℝ × EuclideanSpace ℝ (Fin n))) := atTop ×ˢ 𝓟 Q with hlf
    have hJ1 : Tendsto (fun r => (Dj r).1) lf (𝓝 1) := by
      refine tendsto_pi_nhds.mpr fun a => tendsto_pi_nhds.mpr fun b => ?_
      rw [Metric.tendsto_nhds]
      intro ε' hε'
      have h : ∀ᶠ r in lf, ∀ a b : Fin n, |Bm r.1 r.2.1 r.2.2 (basisVec a) (basisVec b) -
          (1 : Matrix (Fin n) (Fin n) ℝ) a b| ≤ ε' / 2 :=
        eventually_prod_principal_iff.mpr (hmet0 (ε' / 2) (by positivity))
      filter_upwards [h] with r hr
      simp only [Real.dist_eq]
      exact (hr a b).trans_lt (by linarith)
    have hJ2 : ∀ k a b, Tendsto (fun r => (Dj r).2.1 k a b) lf (𝓝 0) := by
      intro k a b
      rw [Metric.tendsto_nhds]
      intro ε' hε'
      have h : ∀ᶠ r in lf, ∀ k a b : Fin n,
          |fderiv ℝ (Bm r.1 r.2.1) r.2.2 (basisVec k) (basisVec a) (basisVec b)| ≤ ε' / 2 :=
        eventually_prod_principal_iff.mpr (hmet1 (ε' / 2) (by positivity))
      filter_upwards [h] with r hr
      simp only [Real.dist_eq, sub_zero]
      exact (hr k a b).trans_lt (by linarith)
    have hY1 : ∀ᶠ r in lf, ∀ a, |(Dj r).2.2.1 a| ≤ C1 := by
      refine eventually_prod_principal_iff.mpr ?_
      filter_upwards [hsm, hC1] with i hi hiC q hq a
      obtain ⟨σ, x⟩ := q
      have e1 : (Dj (i, (σ, x))).2.2.1 a =
          iteratedFDeriv ℝ 1 (Fc i) (σ, x) (fun k => ((0 : ℝ), (fun _ => basisVec a) k)) := by
        exact (iteratedFDeriv_one_apply _).symm.trans
          (iteratedFDeriv_prodMk_slice_apply hWo hi (hQW hq) 1 (fun _ => basisVec a))
      have hb := abs_iteratedFDeriv_inr_basisVec_le_gen (Fc i) (σ, x) (fun _ : Fin 1 => a)
      exact (le_of_eq (congrArg abs e1)).trans (hb.trans (hiC _ (hQ1 hq)))
    have hY2 : ∀ᶠ r in lf, ∀ a b, |(Dj r).2.2.2 a b| ≤ C2 := by
      refine eventually_prod_principal_iff.mpr ?_
      filter_upwards [hsm, hC2] with i hi hiC q hq a b
      obtain ⟨σ, x⟩ := q
      have hv2 : (fun k => basisVec (![a, b] k)) = ![basisVec a, basisVec b] := by
        funext k
        fin_cases k <;> rfl
      have e1 : (Dj (i, (σ, x))).2.2.2 a b =
          iteratedFDeriv ℝ 2 (fun v => Fc i (σ, v)) x (fun k => basisVec (![a, b] k)) := by
        change iteratedFDeriv ℝ 2 (fun v => Fc i (σ, v)) x ![basisVec a, basisVec b] = _
        rw [hv2]
      have e2 := e1.trans
        (iteratedFDeriv_prodMk_slice_apply hWo hi (hQW hq) 2 (fun k => basisVec (![a, b] k)))
      have hb := abs_iteratedFDeriv_inr_basisVec_le_gen (Fc i) (σ, x) ![a, b]
      exact (le_of_eq (congrArg abs e2)).trans (hb.trans (hiC _ (hQ1 hq)))
    have hdet : ∀ᶠ r in lf, (Dj r).1.det ≠ 0 :=
      (((Continuous.matrix_det (continuous_id : Continuous
        (id : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ))).tendsto 1).comp
          hJ1).eventually_ne (by simp)
    -- the heat equation in the chart
    have htime : ∀ᶠ r in lf, (Dj r).1.det ≠ 0 →
        fderiv ℝ (Fc r.1) r.2 (1, 0) = jetLaplacian (Dj r) := by
      refine eventually_prod_principal_iff.mpr ?_
      filter_upwards [hsm, hreg.2.1 _ hK] with i hi hKU q hq hd
      obtain ⟨σ, x⟩ := q
      have hqW := hQW hq
      have hxU : x ∈ U i := hKU hq.2
      have hσ' : s (φ i) + σ ∈ Ioo (splittingStart (s (φ i)) (δ (φ i)) 1) (s (φ i) + 1) :=
        ⟨by linarith [hT (φ i), hq.1.1], by linarith [hq.1.2]⟩
      obtain ⟨hs, hh⟩ := centredLinearAction_smooth_heat (X (φ i)).data.S.base.metric
        (Icc (splittingStart (s (φ i)) (δ (φ i)) 1) (s (φ i) + 1)) (y (φ i)) (B (φ i))
        (s (φ i)) (p (φ i)) (hrows.smooth (φ i)) (fun k t ht x => hrows.heat (φ i) k t ht x)
      have hder : HasDerivAt (fun σ' => Fc i (σ', x))
          (sliceLaplacian (X (φ i)).data.S.base.metric (s (φ i) + σ)
            (centredCoordsGen B y s p φ i j (s (φ i) + σ)) (χ i x)) σ :=
        ((hh j _ (Ioo_subset_Icc_self hσ') (χ i x)).hasDerivAt
          (Icc_mem_nhds hσ'.1 hσ'.2)).comp_const_add _ σ
      have hfd : DifferentiableAt ℝ (Fc i) (σ, x) :=
        (hi.contDiffAt (hWo.mem_nhds hqW)).differentiableAt (by simp)
      have hin : HasDerivAt (fun σ' => Fc i (σ', x)) (fderiv ℝ (Fc i) (σ, x) (1, 0)) σ := by
        have h := HasFDerivAt.comp_hasDerivAt (x := σ) (l := Fc i) hfd.hasFDerivAt
          ((hasDerivAt_id' σ).prodMk (hasDerivAt_const σ x))
        exact h
      have hslice : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞
          (centredCoordsGen B y s p φ i j (s (φ i) + σ)) :=
        (hs j).comp_contMDiff (contMDiff_const.prodMk contMDiff_id)
          fun _ => ⟨Ioo_subset_Icc_self hσ', mem_univ _⟩
      have hχ : ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, E) ∞ (χ i) x :=
        (hreg.2.2 i).1.contMDiffAt ((hreg.1 i).1.mem_nhds hxU)
      exact (hin.unique hder).trans (sliceChartLaplacianFormula (E := E) _ _ n (χ i) _ x
        hdim.symm hχ hslice hd)
    -- the second derivatives
    have hsec : ∀ᶠ r in lf, ∀ a : Fin n, iteratedFDeriv ℝ 2 (Fc r.1) r.2
        ![(0, EuclideanSpace.basisFun (Fin n) ℝ a), (0, EuclideanSpace.basisFun (Fin n) ℝ a)] =
          (Dj r).2.2.2 a a := by
      refine eventually_prod_principal_iff.mpr ?_
      filter_upwards [hsm] with i hi q hq a
      obtain ⟨σ, x⟩ := q
      have hv : ![((0 : ℝ), EuclideanSpace.basisFun (Fin n) ℝ a),
          ((0 : ℝ), EuclideanSpace.basisFun (Fin n) ℝ a)] =
          fun k => ((0 : ℝ),
            (![basisVec a, basisVec a] : Fin 2 → EuclideanSpace ℝ (Fin n)) k) := by
        funext k
        fin_cases k <;> simp [basisVec]
      rw [hv]
      exact (iteratedFDeriv_prodMk_slice_apply hWo hi (hQW hq) 2
        ![basisVec a, basisVec a]).symm
    have hdefect := tendsto_jetLaplacian_sub_trace_of_filter hJ1 hJ2
      (hY1.mono fun r hr a => (hr a).trans (le_max_left C1 C2))
      (hY2.mono fun r hr a b => (hr a b).trans (le_max_right C1 C2))
    have hsmall := Metric.tendsto_nhds.mp hdefect ε hε
    have hfin : ∀ᶠ r in lf, |fderiv ℝ (Fc r.1) r.2 (1, 0) - ∑ a, iteratedFDeriv ℝ 2 (Fc r.1)
        r.2 ![(0, EuclideanSpace.basisFun (Fin n) ℝ a),
          (0, EuclideanSpace.basisFun (Fin n) ℝ a)]| ≤ ε := by
      filter_upwards [hsmall, htime, hsec, hdet] with r hr ht hs hd
      rw [ht hd, Finset.sum_congr rfl fun a _ => hs a]
      rw [Real.dist_eq, sub_zero] at hr
      exact hr.le
    exact eventually_prod_principal_iff.mp hfin
  filter_upwards [eventually_all.2 hmain] with i hi q hq j
  exact hi j q hq

/-- **`CentredForwardCoordinatesStatementGen` (child C of J35) over C1a alone**: C1b is proved
(`centredForwardLinearGrowthGen`) and C1c follows from C1a
(`centredForwardHeatDefectGen_of_jetBounds`). -/
theorem centredForwardCoordinatesGen_of_jointJetBounds {n : ℕ}
    {Φ : FiberFloorPack.{u} E (n - 2)}
    (hJ : CentredForwardJointJetBoundsStatementGen.{u} E n Φ) :
    CentredForwardCoordinatesStatementGen.{u} E n Φ :=
  centredForwardCoordinatesGen_of_jetBounds hJ centredForwardHeatDefectGen_of_jetBounds

/-- **`CentredForwardHeatDefectStatementGen` (C1c), proved for every `n`**, from the proved
C1a `centredForwardJointJetBoundsGen` (J59). -/
theorem centredForwardHeatDefectGen (n : ℕ) (Φ : FiberFloorPack.{u} E (n - 2)) :
    CentredForwardHeatDefectStatementGen.{u} E n Φ :=
  centredForwardHeatDefectGen_of_jetBounds (centredForwardJointJetBoundsGen n Φ)

/-- **`CentredForwardCoordinatesStatementGen` (child C of J35), proved for every `n`**: C1a
(`centredForwardJointJetBoundsGen`), C1b (`centredForwardLinearGrowthGen`) and C1c
(`centredForwardHeatDefectGen_of_jetBounds`) are all proved. -/
theorem centredForwardCoordinatesGen (n : ℕ) (Φ : FiberFloorPack.{u} E (n - 2)) :
    CentredForwardCoordinatesStatementGen.{u} E n Φ :=
  centredForwardCoordinatesGen_of_jetBounds (centredForwardJointJetBoundsGen n Φ)
    centredForwardHeatDefectGen_of_jetBounds

end RicciFlow.Bamler.Structure
