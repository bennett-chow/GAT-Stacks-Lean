/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CentredFlatCoreJetBoundsProof
import RicciFlow.Bamler.Structure.LimitFromStrongSplittingChartFormula
import RicciFlow.Analysis.Heat.Evolving.ParabolicNeighborhood

/-! # The forward linear growth (C1b) and the forward heat defect (C1c)

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Lem_improve_rrm_10`
(TeX lines 7124–7147; `Lem_splitting_map_HE_control_beyond`, line 6454, proof l.6465–6489),
with `HKCorPnbhdinPstar` (HK paper arXiv:2008.07093v3, `HK08-arxiv-3.tex`,
`Prop_Var_location_Ric_bound` and `Cor_P_sub_Pvar`, l.1905–1925). Two children of
`CentredFlatCoreA2C1Proof.lean` are treated here.

* **C1c** `CentredForwardHeatDefectStatement` is proved over C1a
  (`CentredForwardJointJetBoundsStatement`), `centredForwardHeatDefect_of_jetBounds`. In the
  chart, `∂_σ Y = Δ_{g(zᵢ + σ)} Y = G^{ab}(∂_a∂_b Y - Γ^c_ab ∂_c Y)` (the heat equation of the
  centred coordinates and the proved coordinate formula `sliceChartLaplacianFormula`); the
  flat window convergence gives `G_ab → δ_ab` and `∂_l G_ab → 0` uniformly on
  `[-1/10, 1/10] × B̄(0, R)`, and C1a bounds `∂Y`, `∂²Y` there; the coordinate Laplacian then
  differs from the Euclidean one by `o(1)` (`tendsto_jetLaplacian_sub_trace_of_filter`, along
  `atTop ×ˢ 𝓟 Q`).
* **C1b** `CentredForwardLinearGrowthStatement` is closed over two named children
  (`centredForwardLinearGrowth_of_children`):
  - `CentredPolePStarLinearBoundStatement` — `Lem_splitting_map_HE_control_beyond` with its
    linear dependence on the radius: one `C(A)` with `|Y| ≤ C (1 + Λ)` on
    `P*(pᵢ, Tᵢ; Λ, -1/8, 1/8)`, for all `Λ ≤ Λ₀` once `i` is large (depending on `Λ₀`);
  - `CentredChartWindowPStarLinearStatement` — the chart window lies in `P*`-neighbourhoods
    whose radius grows linearly: `(χᵢ x, Tᵢ + σ) ∈ P*(pᵢ, Tᵢ; c (1 + |x|), -1/8, 1/8)` for
    `σ ∈ [-1/16, 0]`, with one `c`.

No all-`Δ`, `hCharts`, Prop 17.3, Cor 17.2, Nash-transfer, fixed-time nullity or
kernel-continuity input is used; `WorkingAssumptionStatement` is carried but not consumed.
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

local notation "E4" => EuclideanSpace ℝ (Fin 4)

/-! ## Generic calculus -/

section Generic

/-- **Slices of a jointly smooth function** (equality form). For `f` smooth on an open
`W ⊆ ℝ × V` and `(σ, x) ∈ W`, the `m`-th derivative of `z ↦ f (σ, z)` at `x` is the joint
`m`-th derivative at `(σ, x)` evaluated on the vectors `(0, uₖ)`. -/
theorem iteratedFDeriv_prodMk_slice_apply {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {W : Set (ℝ × V)} (hW : IsOpen W) {f : ℝ × V → ℝ} (hf : ContDiffOn ℝ ∞ f W) {σ : ℝ}
    {x : V} (hx : (σ, x) ∈ W) (m : ℕ) (v : Fin m → V) :
    iteratedFDeriv ℝ m (fun z => f (σ, z)) x v =
      iteratedFDeriv ℝ m f (σ, x) (fun k => ((0 : ℝ), v k)) := by
  set c : ℝ × V := (σ, 0) with hc
  set pr : V →L[ℝ] ℝ × V := ContinuousLinearMap.inr ℝ ℝ V with hpr
  set f' : ℝ × V → ℝ := fun q => f (q + c) with hf'
  set W' : Set (ℝ × V) := (fun q => q + c) ⁻¹' W with hW'
  have hW'o : IsOpen W' := hW.preimage (continuous_id.add continuous_const)
  have hf'W : ContDiffOn ℝ ∞ f' W' :=
    hf.comp (contDiff_id.add contDiff_const).contDiffOn fun q hq => hq
  have hpc : ∀ z : V, pr z + c = (σ, z) := fun z => by
    simp [pr, c]
  have he : (fun z => f (σ, z)) = f' ∘ pr := by
    funext z
    simp only [Function.comp_apply, f', hpc]
  have hxW' : pr x ∈ W' := by
    change pr x + c ∈ W
    rw [hpc]
    exact hx
  have hU : IsOpen (pr ⁻¹' W') := hW'o.preimage pr.continuous
  rw [he, ← iteratedFDerivWithin_of_isOpen m hU hxW',
    pr.iteratedFDerivWithin_comp_right hf'W hW'o.uniqueDiffOn hU.uniqueDiffOn hxW'
      (by exact_mod_cast le_top),
    iteratedFDerivWithin_of_isOpen m hW'o hxW']
  have hshift : iteratedFDeriv ℝ m f' (pr x) = iteratedFDeriv ℝ m f (σ, x) := by
    rw [← hpc x]
    exact iteratedFDeriv_comp_add_right m c (pr x)
  rw [ContinuousMultilinearMap.compContinuousLinearMap_apply, hshift]
  rfl

/-- A multilinear map on `ℝ × ℝ⁴` evaluated at vectors `(0, e_a)` is bounded by its norm. -/
theorem abs_iteratedFDeriv_inr_basisVec_le {m : ℕ} (f : ℝ × E4 → ℝ) (q : ℝ × E4)
    (v : Fin m → Fin 4) :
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

/-- A product of a function tending to `0` and an eventually bounded one tends to `0`. -/
theorem tendsto_zero_mul_of_eventually_abs_le {α : Type*} {l : Filter α} {f g : α → ℝ}
    (hf : Tendsto f l (𝓝 0)) {C : ℝ} (hg : ∀ᶠ n in l, |g n| ≤ C) :
    Tendsto (fun n => f n * g n) l (𝓝 0) :=
  hf.zero_mul_isBoundedUnder_le (isBoundedUnder_of_eventually_le
    (hg.mono fun n hn => by simpa [Real.norm_eq_abs] using hn))

/-- **The coordinate Laplacian near the Euclidean metric, along any filter.** If `G → 1` and
`∂G → 0` and the function parts of the jets are eventually bounded, then
`Δ_G Y - ∑_a ∂_a∂_a Y → 0`. (Filter version of `tendsto_jetLaplacian_sub_trace`.) -/
theorem tendsto_jetLaplacian_sub_trace_of_filter {α : Type*} {l : Filter α} {d : ℕ}
    {D : α → CoordJet d}
    (h1 : Tendsto (fun n => (D n).1) l (𝓝 1))
    (h2 : ∀ k a b, Tendsto (fun n => (D n).2.1 k a b) l (𝓝 0)) {C : ℝ}
    (hY1 : ∀ᶠ n in l, ∀ a, |(D n).2.2.1 a| ≤ C)
    (hY2 : ∀ᶠ n in l, ∀ a b, |(D n).2.2.2 a b| ≤ C) :
    Tendsto (fun n => jetLaplacian (D n) - ∑ a, (D n).2.2.2 a a) l (𝓝 0) := by
  have hc : ContinuousAt Inv.inv (1 : Matrix (Fin d) (Fin d) ℝ) := by
    refine continuousAt_matrix_inv _ ?_
    rw [Ring.inverse_eq_inv']
    exact continuousAt_inv₀ (by simp)
  have hinv : Tendsto (fun n => (D n).1⁻¹) l (𝓝 1) := by
    have h := hc.tendsto.comp h1
    rwa [inv_one] at h
  have hent : ∀ a b, Tendsto (fun n => (D n).1⁻¹ a b) l
      (𝓝 ((1 : Matrix (Fin d) (Fin d) ℝ) a b)) :=
    fun a b => tendsto_matrix_entry hinv a b
  have hΓ : ∀ k a b, Tendsto (fun n => jetChristoffel (D n) k a b) l (𝓝 0) := by
    intro k a b
    unfold jetChristoffel
    have h := tendsto_finsetSum (Finset.univ : Finset (Fin d)) fun m _ =>
      (hent k m).mul ((((h2 a b m).add (h2 b a m)).sub (h2 m a b)).div_const 2)
    simpa using h
  have hrw : ∀ n, jetLaplacian (D n) - ∑ a, (D n).2.2.2 a a = ∑ a, ∑ b,
      (((D n).1⁻¹ a b - (1 : Matrix (Fin d) (Fin d) ℝ) a b) * (D n).2.2.2 a b -
        (D n).1⁻¹ a b * ∑ k, jetChristoffel (D n) k a b * (D n).2.2.1 k) := by
    intro n
    have htr : ∑ a, (D n).2.2.2 a a =
        ∑ a, ∑ b, (1 : Matrix (Fin d) (Fin d) ℝ) a b * (D n).2.2.2 a b := by
      refine Finset.sum_congr rfl fun a _ => ?_
      simp [Matrix.one_apply]
    rw [htr, jetLaplacian, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    unfold jetHess
    have hk : ∑ k, (D n).2.2.1 k * jetChristoffel (D n) k a b =
        ∑ k, jetChristoffel (D n) k a b * (D n).2.2.1 k :=
      Finset.sum_congr rfl fun k _ => mul_comm _ _
    rw [hk]
    ring
  refine (tendsto_congr hrw).mpr ?_
  have hA : ∀ a b, Tendsto (fun n => ((D n).1⁻¹ a b - (1 : Matrix (Fin d) (Fin d) ℝ) a b) *
      (D n).2.2.2 a b) l (𝓝 0) := by
    intro a b
    have h0 : Tendsto (fun n => (D n).1⁻¹ a b - (1 : Matrix (Fin d) (Fin d) ℝ) a b) l
        (𝓝 0) := by
      have h := (hent a b).sub_const ((1 : Matrix (Fin d) (Fin d) ℝ) a b)
      rwa [sub_self] at h
    exact tendsto_zero_mul_of_eventually_abs_le h0 (hY2.mono fun n hn => hn a b)
  have hB : ∀ a b, Tendsto (fun n => (D n).1⁻¹ a b *
      ∑ k, jetChristoffel (D n) k a b * (D n).2.2.1 k) l (𝓝 0) := by
    intro a b
    have hs : Tendsto (fun n => ∑ k, jetChristoffel (D n) k a b * (D n).2.2.1 k) l
        (𝓝 0) := by
      have h := tendsto_finsetSum (Finset.univ : Finset (Fin d)) fun k _ =>
        tendsto_zero_mul_of_eventually_abs_le (hΓ k a b) (hY1.mono fun n hn => hn k)
      simpa using h
    have h := (hent a b).mul hs
    rwa [mul_zero] at h
  have h := tendsto_finsetSum (Finset.univ : Finset (Fin d)) fun a _ =>
    tendsto_finsetSum (Finset.univ : Finset (Fin d)) fun b _ => (hA a b).sub (hB a b)
  simpa using h

end Generic

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## C1c: the heat defect -/

/-- **`CentredForwardHeatDefectStatement` (C1c) over C1a.** The heat equation of the centred
coordinates in the chart is `∂_σ Y = Δ_{G} Y` with `G` the pulled-back metric
(`sliceChartLaplacianFormula`); flat window convergence gives `G → δ` and `∂G → 0` uniformly
on `[-1/10, 1/10] × B̄(0, R)`, and C1a bounds the first two spatial derivatives of `Y` there.
-/
theorem centredForwardHeatDefect_of_jetBounds
    (hJ : CentredForwardJointJetBoundsStatement.{u} E) :
    CentredForwardHeatDefectStatement.{u} E := by
  intro hdim hWA A X e y w T₀ L z p B δ D h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15
    φ hφ U χ hreg hflat R ε hε
  have hJ' := hJ hdim hWA A X e y w T₀ L z p B δ D h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13
    h14 h15 φ hφ U χ hreg hflat
  have hT : ∀ i, splittingStart (z i).time (δ i) 1 ≤ (z i).time - 100 :=
    fun i => splittingStart_le_sub_hundred (h1 i) (h3 i)
  have hreg1 : ∀ i, Icc ((z (φ i)).time - 1) ((z (φ i)).time + 1) ⊆
      (X (φ i)).domain.regular :=
    fun i s hs => h6 (φ i) ⟨by linarith [hT (φ i), hs.1], by linarith [hs.2]⟩
  set N : ℕ := ⌈R⌉₊ with hN
  have hRN : R ≤ N := Nat.le_ceil R
  set Q : Set (ℝ × E4) := Icc (-1 / 10 : ℝ) (1 / 10) ×ˢ Metric.closedBall (0 : E4) R with hQ
  have hQW : Q ⊆ Ioo (-1 / 9 : ℝ) (1 / 9) ×ˢ Metric.ball (0 : E4) (N + 2) := by
    rintro ⟨s, x⟩ ⟨hs, hx⟩
    refine ⟨⟨by linarith [hs.1], by linarith [hs.2]⟩, ?_⟩
    rw [mem_ball_zero_iff]
    have := mem_closedBall_zero_iff.mp hx
    linarith
  have hQ1 : Q ⊆ Icc (-1 / 10 : ℝ) (1 / 10) ×ˢ Metric.closedBall (0 : E4) (N + 1) := by
    rintro ⟨s, x⟩ ⟨hs, hx⟩
    refine ⟨hs, ?_⟩
    rw [mem_closedBall_zero_iff]
    have := mem_closedBall_zero_iff.mp hx
    linarith
  have hWo : IsOpen (Ioo (-1 / 9 : ℝ) (1 / 9) ×ˢ Metric.ball (0 : E4) (N + 2)) :=
    isOpen_Ioo.prod Metric.isOpen_ball
  have hK : IsCompact (Metric.closedBall (0 : E4) R) := isCompact_closedBall 0 R
  -- the pulled-back metrics and their flat limit
  set Bm : ℕ → ℝ → E4 → E4 →L[ℝ] E4 →L[ℝ] ℝ := fun i σ =>
    pullbackMetricCoefficients ((X (φ i)).data.S.base.metric ((z (φ i)).time + σ)) (χ i)
    with hBm
  set F : ℕ → ℝ × E4 × E4 × E4 → ℝ := fun i =>
    rowMetricCoord (X (φ i)).data.S.base.metric ((z (φ i)).time) (χ i)
      (OpenPartialHomeomorph.refl E4) with hF
  set F₀ : ℝ × E4 × E4 × E4 → ℝ := fun q => inner ℝ q.2.2.1 q.2.2.2 with hF₀
  have hBF : ∀ i σ x u v, Bm i σ x u v = F i (σ, x, u, v) := fun _ _ _ _ _ => rfl
  have hmemK : ∀ q ∈ Q, ∀ a b : Fin 4, ((q.1, q.2, basisVec a, basisVec b) :
      ℝ × E4 × E4 × E4) ∈ Icc (-1 / 8 : ℝ) (1 / 8) ×ˢ (Metric.closedBall (0 : E4) R ×ˢ
        (Metric.closedBall (0 : E4) 1 ×ˢ Metric.closedBall (0 : E4) 1)) := by
    intro q hq a b
    exact ⟨⟨by linarith [hq.1.1], by linarith [hq.1.2]⟩, hq.2,
      mem_closedBall_zero_iff.mpr (by simp), mem_closedBall_zero_iff.mpr (by simp)⟩
  -- `G → δ`
  have hmet0 : ∀ ε' : ℝ, 0 < ε' → ∀ᶠ i in atTop, ∀ q ∈ Q, ∀ a b : Fin 4,
      |Bm i q.1 q.2 (basisVec a) (basisVec b) - (1 : Matrix (Fin 4) (Fin 4) ℝ) a b| ≤ ε' := by
    intro ε' hε'
    obtain ⟨k0, hk0⟩ := hflat _ hK 0 ε' hε'
    filter_upwards [eventually_ge_atTop k0] with i hi q hq a b
    have hd := hk0 i hi 0 le_rfl _ (hmemK q hq a b)
    rw [mapDerivNorm, norm_iteratedFDeriv_zero, Real.norm_eq_abs] at hd
    have hinner : inner ℝ (basisVec a) (basisVec b) = (1 : Matrix (Fin 4) (Fin 4) ℝ) a b := by
      rw [EuclideanSpace.inner_single_left]
      by_cases hab : a = b
      · subst hab
        simp
      · simp [hab]
    rw [← hinner, hBF]
    exact hd
  -- `∂G → 0`
  have hmet1 : ∀ ε' : ℝ, 0 < ε' → ∀ᶠ i in atTop, ∀ q ∈ Q, ∀ k a b : Fin 4,
      |fderiv ℝ (Bm i q.1) q.2 (basisVec k) (basisVec a) (basisVec b)| ≤ ε' := by
    intro ε' hε'
    obtain ⟨k0, hk0⟩ := hflat _ hK 1 ε' hε'
    filter_upwards [eventually_ge_atTop k0, hreg.2.1 _ hK] with i hi hKU q hq k a b
    obtain ⟨σ, x⟩ := q
    change |fderiv ℝ (Bm i σ) x (basisVec k) (basisVec a) (basisVec b)| ≤ ε'
    have hxU : x ∈ U i := hKU hq.2
    have hσ : σ ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [hq.1.1], by linarith [hq.1.2]⟩
    have hχ : ContMDiffAt 𝓘(ℝ, E4) 𝓘(ℝ, E) ∞ (χ i) x :=
      (hreg.2.2 i).1.contMDiffAt ((hreg.1 i).1.mem_nhds hxU)
    have hBd : DifferentiableAt ℝ (Bm i σ) x :=
      ((contDiffOn_pullback_metric_coefficients _ (hreg.1 i).1 (hreg.2.2 i).1).contDiffAt
        ((hreg.1 i).1.mem_nhds hxU)).differentiableAt (by simp)
    set ι : E4 → ℝ × E4 × E4 × E4 := fun x' => (σ, x', basisVec a, basisVec b) with hι
    have hιd : HasFDerivAt ι ((0 : E4 →L[ℝ] ℝ).prod
        ((ContinuousLinearMap.id ℝ E4).prod (0 : E4 →L[ℝ] E4 × E4))) x :=
      (hasFDerivAt_const σ x).prodMk ((hasFDerivAt_id x).prodMk (hasFDerivAt_const _ x))
    have hFd : DifferentiableAt ℝ (F i) (ι x) :=
      ((X (φ i)).rowMetricCoord_contDiffAt (hreg1 i) (χ i) (OpenPartialHomeomorph.refl E4)
        (y := ι x) hσ hχ).differentiableAt (by simp)
    have hF₀s : ContDiff ℝ ∞ F₀ :=
      (contDiff_fst.comp (contDiff_snd.comp contDiff_snd)).inner ℝ
        (contDiff_snd.comp (contDiff_snd.comp contDiff_snd))
    set G : ℝ × E4 × E4 × E4 → ℝ := fun y' => F i y' - F₀ y' with hG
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
    have e3 : fderiv ℝ (fun x' => G (ι x')) x = (fderiv ℝ G (ι x)).comp ((0 : E4 →L[ℝ] ℝ).prod
        ((ContinuousLinearMap.id ℝ E4).prod (0 : E4 →L[ℝ] E4 × E4))) :=
      (hGd.hasFDerivAt.comp x hιd).fderiv
    rw [e1, e2, fderiv_add_const, e3, ContinuousLinearMap.comp_apply]
    have hdir : ‖((0 : E4 →L[ℝ] ℝ).prod ((ContinuousLinearMap.id ℝ E4).prod
        (0 : E4 →L[ℝ] E4 × E4))) (basisVec k)‖ ≤ 1 := by
      simp only [ContinuousLinearMap.prod_apply, zero_apply,
        ContinuousLinearMap.id_apply]
      refine norm_prod_le_iff.mpr ⟨by simp, norm_prod_le_iff.mpr ⟨by simp, by simp⟩⟩
    have hd : ‖fderiv ℝ G (ι x)‖ ≤ ε' := by
      have h := hk0 i hi 1 le_rfl _ (hmemK (σ, x) hq a b)
      rw [mapDerivNorm, norm_iteratedFDeriv_one] at h
      exact h
    have hop := (fderiv ℝ G (ι x)).le_opNorm (((0 : E4 →L[ℝ] ℝ).prod
        ((ContinuousLinearMap.id ℝ E4).prod (0 : E4 →L[ℝ] E4 × E4))) (basisVec k))
    rw [Real.norm_eq_abs] at hop
    calc _ ≤ _ := hop
      _ ≤ ε' * 1 := mul_le_mul hd hdir (norm_nonneg _) hε'.le
      _ = ε' := mul_one ε'
  -- the defect, one component at a time
  have hmain : ∀ j : Fin 2, ∀ᶠ i in atTop, ∀ q ∈ Q,
      |fderiv ℝ (forwardChartCoord B y (fun i => (z i).time) p φ χ i j) q (1, 0) -
        ∑ a, iteratedFDeriv ℝ 2 (forwardChartCoord B y (fun i => (z i).time) p φ χ i j) q
          ![(0, EuclideanSpace.basisFun (Fin 4) ℝ a),
            (0, EuclideanSpace.basisFun (Fin 4) ℝ a)]| ≤ ε := by
    intro j
    obtain ⟨hsm, hbd⟩ := hJ' N j
    obtain ⟨C1, hC1⟩ := hbd 1
    obtain ⟨C2, hC2⟩ := hbd 2
    set Fc : ℕ → ℝ × E4 → ℝ := fun i => forwardChartCoord B y (fun i => (z i).time) p φ χ i j
      with hFc
    set Dj : ℕ × (ℝ × E4) → CoordJet 4 := fun r =>
      coordJet (Bm r.1 r.2.1) (fun v => Fc r.1 (r.2.1, v)) r.2.2 with hDj
    set lf : Filter (ℕ × (ℝ × E4)) := atTop ×ˢ 𝓟 Q with hlf
    have hJ1 : Tendsto (fun r => (Dj r).1) lf (𝓝 1) := by
      refine tendsto_pi_nhds.mpr fun a => tendsto_pi_nhds.mpr fun b => ?_
      rw [Metric.tendsto_nhds]
      intro ε' hε'
      have h : ∀ᶠ r in lf, ∀ a b : Fin 4, |Bm r.1 r.2.1 r.2.2 (basisVec a) (basisVec b) -
          (1 : Matrix (Fin 4) (Fin 4) ℝ) a b| ≤ ε' / 2 :=
        eventually_prod_principal_iff.mpr (hmet0 (ε' / 2) (by positivity))
      filter_upwards [h] with r hr
      simp only [Real.dist_eq]
      exact (hr a b).trans_lt (by linarith)
    have hJ2 : ∀ k a b, Tendsto (fun r => (Dj r).2.1 k a b) lf (𝓝 0) := by
      intro k a b
      rw [Metric.tendsto_nhds]
      intro ε' hε'
      have h : ∀ᶠ r in lf, ∀ k a b : Fin 4,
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
      have hb := abs_iteratedFDeriv_inr_basisVec_le (Fc i) (σ, x) (fun _ : Fin 1 => a)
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
      have hb := abs_iteratedFDeriv_inr_basisVec_le (Fc i) (σ, x) ![a, b]
      exact (le_of_eq (congrArg abs e2)).trans (hb.trans (hiC _ (hQ1 hq)))
    have hdet : ∀ᶠ r in lf, (Dj r).1.det ≠ 0 :=
      (((Continuous.matrix_det (continuous_id : Continuous
        (id : Matrix (Fin 4) (Fin 4) ℝ → Matrix (Fin 4) (Fin 4) ℝ))).tendsto 1).comp
          hJ1).eventually_ne (by simp)
    -- the heat equation in the chart
    have htime : ∀ᶠ r in lf, (Dj r).1.det ≠ 0 →
        fderiv ℝ (Fc r.1) r.2 (1, 0) = jetLaplacian (Dj r) := by
      refine eventually_prod_principal_iff.mpr ?_
      filter_upwards [hsm, hreg.2.1 _ hK] with i hi hKU q hq hd
      obtain ⟨σ, x⟩ := q
      have hqW := hQW hq
      have hxU : x ∈ U i := hKU hq.2
      have hσ' : (z (φ i)).time + σ ∈ Ioo (splittingStart (z (φ i)).time (δ (φ i)) 1)
          ((z (φ i)).time + 1) :=
        ⟨by linarith [hT (φ i), hq.1.1], by linarith [hq.1.2]⟩
      obtain ⟨hs, hh⟩ := centredCoords_smooth_heat (T := fun i => (z i).time)
        (t₀ := fun i => splittingStart (z i).time (δ i) 1) (B := B) (p := p) (φ := φ) h9 h10 i j
      have hder : HasDerivAt (fun s => Fc i (s, x))
          (sliceLaplacian (X (φ i)).data.S.base.metric ((z (φ i)).time + σ)
            (centredCoords B y (fun i => (z i).time) p φ i j ((z (φ i)).time + σ)) (χ i x))
          σ :=
        ((hh _ (Ioo_subset_Icc_self hσ') (χ i x)).hasDerivAt
          (Icc_mem_nhds hσ'.1 hσ'.2)).comp_const_add _ σ
      have hfd : DifferentiableAt ℝ (Fc i) (σ, x) :=
        (hi.contDiffAt (hWo.mem_nhds hqW)).differentiableAt (by simp)
      have hin : HasDerivAt (fun s => Fc i (s, x)) (fderiv ℝ (Fc i) (σ, x) (1, 0)) σ := by
        have h := HasFDerivAt.comp_hasDerivAt (x := σ) (l := Fc i) hfd.hasFDerivAt
          ((hasDerivAt_id' σ).prodMk (hasDerivAt_const σ x))
        exact h
      have hslice : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞
          (centredCoords B y (fun i => (z i).time) p φ i j ((z (φ i)).time + σ)) :=
        hs.comp_contMDiff (contMDiff_const.prodMk contMDiff_id)
          fun _ => ⟨Ioo_subset_Icc_self hσ', mem_univ _⟩
      have hχ : ContMDiffAt 𝓘(ℝ, E4) 𝓘(ℝ, E) ∞ (χ i) x :=
        (hreg.2.2 i).1.contMDiffAt ((hreg.1 i).1.mem_nhds hxU)
      exact (hin.unique hder).trans (sliceChartLaplacianFormula (E := E) _ _ 4 (χ i) _ x
        hdim.symm hχ hslice hd)
    -- the second derivatives
    have hsec : ∀ᶠ r in lf, ∀ a : Fin 4, iteratedFDeriv ℝ 2 (Fc r.1) r.2
        ![(0, EuclideanSpace.basisFun (Fin 4) ℝ a), (0, EuclideanSpace.basisFun (Fin 4) ℝ a)] =
          (Dj r).2.2.2 a a := by
      refine eventually_prod_principal_iff.mpr ?_
      filter_upwards [hsm] with i hi q hq a
      obtain ⟨σ, x⟩ := q
      have hv : ![((0 : ℝ), EuclideanSpace.basisFun (Fin 4) ℝ a),
          ((0 : ℝ), EuclideanSpace.basisFun (Fin 4) ℝ a)] =
          fun k => ((0 : ℝ), (![basisVec a, basisVec a] : Fin 2 → E4) k) := by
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
        r.2 ![(0, EuclideanSpace.basisFun (Fin 4) ℝ a),
          (0, EuclideanSpace.basisFun (Fin 4) ℝ a)]| ≤ ε := by
      filter_upwards [hsmall, htime, hsec, hdet] with r hr ht hs hd
      rw [ht hd, Finset.sum_congr rfl fun a _ => hs a]
      rw [Real.dist_eq, sub_zero] at hr
      exact hr.le
    exact eventually_prod_principal_iff.mp hfin
  filter_upwards [eventually_all.2 hmain] with i hi q hq j
  exact hi j q hq

/-! ## C1b: the linear growth -/

variable (E) in
/-- **Child: `Lem_splitting_map_HE_control_beyond` with its linear radius dependence**
(TeX line 6454, proof l.6465–6489). Rows with pole times `Tᵢ` as in
`CentredForwardLinearGrowthStatement`. There is one `C` such that for every `Λ₀` eventually,
for all `Λ ≤ Λ₀`, the centred coordinates `Yᵢ = Bᵢ (yᵢ - yᵢ(pᵢ, Tᵢ))` satisfy
`|Yᵢ| ≤ C (1 + Λ)` on `P*(pᵢ, Tᵢ; Λ, -1/8, 1/8)` of the supplied kernel.

*Why true.* (Units `r = 1`, `t₀ = Tᵢ`.) `Yᵢ` solves the heat equation on
`[Tᵢ - δᵢ⁻¹, Tᵢ + 1]`, is a strong `(2, δᵢ, 1)`-splitting map at `(pᵢ, Tᵢ)` on the band (mean
zero, so `Yᵢ(pᵢ, Tᵢ) = 0`), and `N_{pᵢ, Tᵢ}(δᵢ⁻¹) ≥ -A`. Put `r' = Λ + 1 ≥ 1`. By monotonicity
of `W₁` under the conjugate heat flow, `P*(pᵢ, Tᵢ; Λ, -1/8, 1/8) ⊆ P*(pᵢ, Tᵢ; r')` (the
`W₁`-distance at `Tᵢ - r'²` is at most the one at `Tᵢ - 1/8`, which is `< Λ < r'`, and
`[Tᵢ - 1/8, Tᵢ + 1/8] ⊆ [Tᵢ - r'², Tᵢ + r'²]`). The lemma, with `ζ = (Λ₀ + 1)⁻¹`, gives for
`δᵢ ≤ ε̄(ζ)` — eventually, since `δᵢ → 0` — that `|Yᵢ| ≤ C(A) r'` on `P*(pᵢ, Tᵢ; r')` for all
`r' ∈ [ζ, ζ⁻¹]`, with `C(A)` independent of `ζ` (only the times `≤ Tᵢ + 1/8 < Tᵢ + 1` are used,
so the reproduction formula `Yᵢ(x₁, t₁) = ∫ Yᵢ dν_{x₁, t₁; s}` stays in the heat band).

*Strictly smaller.* A statement about the rows only; no charts, no flat convergence. The
existing per-`Λ` child `CentredPolePStarCoordBoundStatement` (Lane A, `L²` file) is a
consequence. -/
def CentredPolePStarLinearBoundStatement : Prop :=
  Module.finrank ℝ E = 4 →
  ∀ (A : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E)
    (y : ∀ i, Fin 2 → ℝ → (X i).data.M → ℝ) (T : ℕ → ℝ) (p : ∀ i, (X i).data.M)
    (B : ℕ → Matrix (Fin 2) (Fin 2) ℝ) (δ : ℕ → ℝ),
  (∀ i, 0 < δ i) → Tendsto δ atTop (𝓝 0) → (∀ i, δ i ≤ 1 / 100) →
  (∀ i, Icc (splittingStart (T i) (δ i) 1) (T i + 100) ⊆ (X i).domain.regular) →
  (∀ i, (X i).kernelStart ≤ splittingStart (T i) (δ i) 1) →
  (∀ i, T i + 100 ≤ (X i).time) →
  (∀ i j, ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞ (Function.uncurry (y i j))
    (Icc (splittingStart (T i) (δ i) 1) (T i + 1) ×ˢ univ)) →
  (∀ i j, ∀ s ∈ Icc (splittingStart (T i) (δ i) 1) (T i + 1), ∀ x,
    HasDerivWithinAt (fun s => y i j s x)
      (sliceLaplacian (X i).data.S.base.metric s (y i j s) x)
      (Icc (splittingStart (T i) (δ i) 1) (T i + 1)) s) →
  (∀ i, -A ≤ pointedNashEntropy (X i).data.S.base.metric (X i).kernel
    (splittingStart (T i) (δ i) 1) (T i) (p i)) →
  (∀ i, IsStrongSplittingMap (X i).data.S.base.metric (X i).kernel (T i) (δ i) 1 (p i)
    (splittingLinearAction (B i) (poleShiftedCoordinates (y i) (T i) (p i)))) →
  ∃ C : ℝ, ∀ Λ₀ : ℝ≥0, ∀ᶠ i in atTop, ∀ Λ : ℝ≥0, Λ ≤ Λ₀ → ∀ j : Fin 2,
    ∀ w ∈ kernelParabolicNeighborhood (X i).isKernel (p i, T i) Λ (1 / 8) (1 / 8),
      |splittingLinearAction (B i) (poleShiftedCoordinates (y i) (T i) (p i)) j w.2 w.1| ≤
        C * (1 + Λ)

variable (E) in
/-- **Child: the chart window lies in linearly growing `P*`-neighbourhoods**
(`Prop_Var_location_Ric_bound` and `Cor_P_sub_Pvar`(a), HK paper l.1905–1925). Under flat
window convergence of the charts `χᵢ` (centred at `pᵢ`) on `[-1/8, 1/8]`, there is one `c` with
`(χᵢ x, Tᵢ + σ) ∈ P*(pᵢ, Tᵢ; c (1 + |x|), -1/8, 1/8)` for all `σ ∈ [-1/16, 0]` and
`|x| ≤ ρ`, eventually (depending on `ρ`).

*Why true.* With `s = Tᵢ - 1/8`, the triangle inequality and monotonicity of `W₁` under the
conjugate heat flow give
`d_{W₁}^{g_s}(ν_{pᵢ, Tᵢ; s}, ν_{χᵢ x, Tᵢ + σ; s}) ≤ d_{Tᵢ}(pᵢ, χᵢ x) +
  d_{W₁}^{g_{Tᵢ + σ}}(ν_{χᵢ x, Tᵢ; Tᵢ + σ}, δ_{χᵢ x})`.
The pulled-back metrics are eventually `≤ 2 δ` on `B̄(0, ρ)`, so the segment gives
`d_{Tᵢ}(pᵢ, χᵢ x) ≤ 2 |x|`. For the second term take `r = |σ|^{1/2} ≤ 1/4`: the metrics are
eventually `≥ ½ δ` on `B̄(0, ρ + 1)` and `χᵢ` is injective with open image, so
`B(χᵢ x, Tᵢ, r) ⊆ χᵢ(B(0, ρ + 1))`, where the `C²` convergence gives `|Ric| ≤ 1 ≤ r⁻²/16` on
`[Tᵢ - 1/16, Tᵢ]` eventually; `Prop_Var_location_Ric_bound` (`α = 1`, `K = 1/16`) bounds it by
`C₀ r ≤ C₀ / 4`, with `C₀` universal. So `c = max 2 (C₀ / 4 + 1)` works, independently of `ρ`.

*Strictly smaller.* A statement about distances only; no coordinates. -/
def CentredChartWindowPStarLinearStatement : Prop :=
  Module.finrank ℝ E = 4 →
  ∀ (X : ℕ → ClosedUnitRicciSource.{u} E) (T : ℕ → ℝ) (p : ∀ i, (X i).data.M)
    (U : ℕ → Set E4) (χ : ∀ i, E4 → (X i).data.M),
  (∀ i, Icc (T i - 100) (T i + 100) ⊆ (X i).domain.regular) →
  (∀ i, (X i).kernelStart ≤ T i - 100) → (∀ i, T i + 100 ≤ (X i).time) →
  CentredChartsRegular X p U χ → FlatWindowConverges X T χ (-1 / 8) (1 / 8) →
  ∃ c : ℝ≥0, ∀ ρ : ℝ, ∀ᶠ i in atTop, ∀ σ ∈ Icc (-1 / 16 : ℝ) 0,
    ∀ x ∈ Metric.closedBall (0 : E4) ρ,
      (χ i x, T i + σ) ∈ kernelParabolicNeighborhood (X i).isKernel (p i, T i)
        (c * (1 + ‖x‖₊)) (1 / 8) (1 / 8)

/-- **`CentredForwardLinearGrowthStatement` (C1b) over its two children.** For `|x| ≤ R`,
`(χᵢ x, zᵢ + σ)` lies in `P*(pᵢ, zᵢ; Λ)` with `Λ = c (1 + |x|) ≤ c (1 + R)`, so
`|Y| ≤ C (1 + Λ) ≤ max C 0 (1 + c) (1 + |x|)`. -/
theorem centredForwardLinearGrowth_of_children
    (hpole : CentredPolePStarLinearBoundStatement.{u} E)
    (hwin : CentredChartWindowPStarLinearStatement.{u} E) :
    CentredForwardLinearGrowthStatement.{u} E := by
  intro hdim hWA A X e y w T₀ L z p B δ D h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15
    φ hφ U χ hreg hflat
  have hT : ∀ i, splittingStart (z i).time (δ i) 1 ≤ (z i).time - 100 :=
    fun i => splittingStart_le_sub_hundred (h1 i) (h3 i)
  obtain ⟨C, hC⟩ := hpole hdim A X y (fun i => (z i).time) p B δ h1 h2 h3 h6 h7 h8 h9 h10 h11
    h13
  obtain ⟨c, hc⟩ := hwin hdim (fun i => X (φ i)) (fun i => (z (φ i)).time) (fun i => p (φ i))
    U χ (fun i s hs => h6 (φ i) ⟨by linarith [hT (φ i), hs.1], hs.2⟩)
    (fun i => (h7 (φ i)).trans (hT (φ i))) (fun i => h8 (φ i)) hreg hflat
  refine ⟨max C 0 * (1 + c), fun R => ?_⟩
  filter_upwards [hφ.tendsto_atTop.eventually (hC (c * (1 + R.toNNReal))), hc R]
    with i hiC hic σ hσ x hx j
  have hxR : ‖x‖₊ ≤ R.toNNReal := by
    rw [← NNReal.coe_le_coe, coe_nnnorm, Real.coe_toNNReal']
    exact (mem_closedBall_zero_iff.mp hx).trans (le_max_left _ _)
  have hΛ : c * (1 + ‖x‖₊) ≤ c * (1 + R.toNNReal) := by gcongr
  have h := hiC _ hΛ j _ (hic σ hσ x hx)
  have hcx : ((c * (1 + ‖x‖₊) : ℝ≥0) : ℝ) = c * (1 + ‖x‖) := by
    rw [NNReal.coe_mul, NNReal.coe_add, NNReal.coe_one, coe_nnnorm]
  rw [hcx] at h
  have hlin : 1 + (c : ℝ) * (1 + ‖x‖) ≤ (1 + c) * (1 + ‖x‖) := by
    nlinarith [norm_nonneg x, c.coe_nonneg]
  calc |forwardChartCoord B y (fun i => (z i).time) p φ χ i j (σ, x)|
      ≤ C * (1 + c * (1 + ‖x‖)) := h
    _ ≤ max C 0 * (1 + c * (1 + ‖x‖)) :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
    _ ≤ max C 0 * ((1 + c) * (1 + ‖x‖)) := mul_le_mul_of_nonneg_left hlin (le_max_right _ _)
    _ = max C 0 * (1 + c) * (1 + ‖x‖) := by ring

end RicciFlow.Bamler.Structure
