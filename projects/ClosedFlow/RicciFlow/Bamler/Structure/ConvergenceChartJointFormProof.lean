/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.ConvergenceChartScalarProof
import RicciFlow.Analysis.Heat.RicciFlowJointConvergence
import DifferentialGeometry.Geometry.Curvature.Coordinates.MetricJet.ChartBridge
import DifferentialGeometry.Geometry.Metric.Convergence.Compactness.Precompactness
import DifferentialGeometry.Analysis.Calculus.IteratedDerivative.Pi

/-! # Joint convergence of the coordinate forms of an atlas member

Bamler II, arXiv v2 `synthflow31-arxiv-2.tex`, `Thm_smooth_convergence` (Theorem 9.31, journal
9.21(a)); Hamilton 1995, §4. This file proves `ConvergenceChartJointFormStatement`.

In the chart at `p₀`, the Gram matrices `G_k(σ, y)` of the pulled-back stage metrics and
`G(σ, y)` of the limit metrics are smooth, nondegenerate solutions of the coordinate Ricci flow
`∂_σ G = -2 Ric(G)` (`hasDerivAt_chartGramPi_of_ricciFlow`; for the pull-backs by naturality
of `Ric`, `ricciTensor_localPull`). `MetricTendsto`, with the reference changed to a fixed limit
metric near each time (`exists_window_fixedReference`), gives uniform convergence on compacta
of all spatial derivatives (`tendstoUniformlyOn_chartGramPi_jets`, through `chartJet_sub_le`).
Lane A's `mapCInfConvergenceOnCompacts_of_ricciFlow_spatial` upgrades this to joint `C^∞`
convergence, and the coordinate forms are linear in the Gram entries.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Bundle Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Analysis
open DifferentialGeometry.Tensor.Coordinates
open DifferentialGeometry.CheegerGromovCompactness
open Bamler Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff Topology
universe u v
namespace RicciFlow.Bamler.Structure

section Pi

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Iterated derivatives of a finite product of maps are controlled entrywise. -/
theorem norm_iteratedFDeriv_pi_sub_le {ι : Type*} [Fintype ι] {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f g : ι → E → F} {y : E} {r : ℕ}
    (hf : ∀ i, ContDiffAt ℝ ∞ (f i) y) (hg : ∀ i, ContDiffAt ℝ ∞ (g i) y) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ i, ‖iteratedFDeriv ℝ r (f i) y - iteratedFDeriv ℝ r (g i) y‖ ≤ c) :
    ‖iteratedFDeriv ℝ r (fun z i => f i z) y - iteratedFDeriv ℝ r (fun z i => g i z) y‖ ≤ c := by
  have hr : ((r : ℕ∞) : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞) := by exact_mod_cast le_top
  rw [iteratedFDeriv_pi hf hr, iteratedFDeriv_pi hg hr]
  have key : ContinuousMultilinearMap.pi (fun i => iteratedFDeriv ℝ r (f i) y) -
      ContinuousMultilinearMap.pi (fun i => iteratedFDeriv ℝ r (g i) y) =
      ContinuousMultilinearMap.pi
        (fun i => iteratedFDeriv ℝ r (f i) y - iteratedFDeriv ℝ r (g i) y) := by
    ext m i
    simp
  rw [key, ContinuousMultilinearMap.opNorm_pi]
  exact (pi_norm_le_iff_of_nonneg hc).2 h

end Pi

section Generic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [SigmaCompactSpace M]

omit [CompleteSpace E] [SigmaCompactSpace M] in
/-- **The coordinate Ricci flow equation** for the chart Gram matrix of a family solving
`∂_σ g = -2 Ric(g)` at `σ`. -/
theorem hasDerivAt_chartGramPi_of_ricciFlow (g : ℝ → SmoothRiemannianMetric I M) (α : M)
    {σ : ℝ} {y : E} (hy : y ∈ (extChartAt I α).target)
    (hpde : ∀ (x : M) (v w : TangentSpace I x),
      HasDerivAt (fun s => (g s).inner x v w) (-2 * ricciTensor (g σ) x v w) σ) :
    HasDerivAt (fun s => chartGramPi (g s) α y)
      (jetRicciFlow (chartModelBasis E) (jet2 (chartGramPi (g σ) α) y)) σ := by
  have hT := isOpen_extChartAt_target (I := I) α
  have hyi : y ∈ interior (extChartAt I α).target := by rwa [hT.interior_eq]
  have hs : ContDiffOn ℝ ∞ (chartGramPi (g σ) α) (extChartAt I α).target :=
    contDiffOn_pi.2 fun a => contDiffOn_pi.2 fun b => chartGramOnE_contDiffOn (g σ) α a b
  have hAt := hs.contDiffAt (hT.mem_nhds hy)
  have hG1 : ∀ᶠ z in 𝓝 y, DifferentiableAt ℝ (chartGramPi (g σ) α) z := by
    filter_upwards [hT.mem_nhds hy] with z hz
    exact (hs.contDiffAt (hT.mem_nhds hz)).differentiableAt (by simp)
  have hG2 := (hAt.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  have hgs : (extChartAt I α).symm y ∈ chartLeviCivitaGoodSet (I := I) α := by
    rw [chartLeviCivitaGoodSet_eq_extChartAt_source]
    exact (extChartAt I α).map_target hy
  apply hasDerivAt_pi.mpr
  intro a
  apply hasDerivAt_pi.mpr
  intro b
  change HasDerivAt (fun s => chartGramOnE (g s) α a b y)
    (jetRicciFlow (chartModelBasis E) (jet2 (chartGramPi (g σ) α) y) a b) σ
  rw [jetRicciFlow_chartGram (g σ) α hyi (hAt.differentiableAt (by simp)) hG1 hG2]
  exact (chartGramEntryPDE_of_metricPDE g α (sL := univ) hgs
    ((extChartAt I α).right_inv hy) a b (hpde _ _ _).hasDerivWithinAt).hasDerivAt univ_mem

omit [CompleteSpace E] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
/-- The chart Gram matrix of a metric is nondegenerate on the chart target. -/
theorem det_chartGramPi_ne_zero (g : SmoothRiemannianMetric I M) (α : M) {y : E}
    (hy : y ∈ (extChartAt I α).target) : (Matrix.of (chartGramPi g α y)).det ≠ 0 := by
  have hm : Matrix.of (chartGramPi g α y) = chartGramMatrix g α ((extChartAt I α).symm y) := by
    ext a b
    simp only [Matrix.of_apply, chartGramPi_apply, chartGramOnE_def]
  rw [hm]
  exact (chartGramMatrix_det_pos g α (extChartAt_symm_mem_trivializationAt_baseSet α hy)).ne'

/-- **Spatial derivatives of the chart Gram matrices converge uniformly on compacta** of
`A × e.target`, jointly in time, from time-uniform convergence measured with `g t`. -/
theorem tendstoUniformlyOn_chartGramPi_jets (g : ℝ → SmoothRiemannianMetric I M)
    (h : ℕ → ℝ → SmoothRiemannianMetric I M) {A : Set ℝ} (hA : IsOpen A)
    (hg : ∀ (x : M) (i j : Fin (Module.finrank ℝ E)), ContDiffOn ℝ ∞
      (fun q : ℝ × E => chartGramOnE (g q.1) x i j q.2) (A ×ˢ (extChartAt I x).target))
    (hconv : ∀ Kc : Set M, IsCompact Kc → ∀ a b : ℝ, Icc a b ⊆ A → ∀ m : ℕ, ∀ ε : ℝ, 0 < ε →
      ∀ᶠ n in atTop, ∀ t ∈ Icc a b, metricDerivNormSupOn Kc m (h n t) (g t) (g t) < ε)
    (p₀ : M) (Kq : Set (ℝ × E)) (hKq : IsCompact Kq)
    (hKqU : Kq ⊆ A ×ˢ (extChartAt I p₀).target) (r : ℕ) :
    TendstoUniformlyOn (fun k q => iteratedFDeriv ℝ r (fun z => chartGramPi (h k q.1) p₀ z) q.2)
      (fun q => iteratedFDeriv ℝ r (fun z => chartGramPi (g q.1) p₀ z) q.2) atTop Kq := by
  have hT := isOpen_extChartAt_target (I := I) p₀
  have hU : IsOpen (A ×ˢ (extChartAt I p₀).target) := hA.prod hT
  have : ProperSpace E := FiniteDimensional.proper ℝ E
  refine (tendstoLocallyUniformlyOn_iff_forall_isCompact hU).1
    (tendstoLocallyUniformlyOn_of_forall_exists_nhds ?_) Kq hKqU hKq
  rintro ⟨t₀, y₀⟩ ⟨ht₀, hy₀⟩
  obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.1 hT y₀ hy₀
  have hCbT : Metric.closedBall y₀ (ρ / 2) ⊆ (extChartAt I p₀).target :=
    (Metric.closedBall_subset_ball (by linarith)).trans hball
  have hKc : IsCompact ((extChartAt I p₀).symm '' Metric.closedBall y₀ (ρ / 2)) :=
    (isCompact_closedBall _ _).image_of_continuousOn
      ((continuousOn_extChartAt_symm p₀).mono hCbT)
  have hKchart : (extChartAt I p₀).symm '' Metric.closedBall y₀ (ρ / 2) ⊆
      (chartAt H p₀).source := by
    rintro x ⟨w, hw, rfl⟩
    rw [← extChartAt_source (I := I)]
    exact (extChartAt I p₀).map_target (hCbT hw)
  obtain ⟨C₁, hC₁, hjet⟩ := chartJet_sub_le (g t₀) p₀ hKc hKchart r
  obtain ⟨δ, hδ, -, hwin⟩ := exists_window_fixedReference g h hA hg hconv ht₀ hKc r
  refine ⟨Icc (t₀ - δ) (t₀ + δ) ×ˢ Metric.closedBall y₀ (ρ / 2),
    mem_nhdsWithin_of_mem_nhds (prod_mem_nhds (Icc_mem_nhds (by linarith) (by linarith))
      (Metric.closedBall_mem_nhds y₀ (by positivity))), ?_⟩
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have hr : (0 : ℝ) < r + 1 := by positivity
  set ε' : ℝ := ε / (2 * (C₁ + 1) * (r + 1)) with hε'
  have hε'0 : 0 < ε' := by positivity
  have hε'eq : (C₁ + 1) * ((r + 1) * ε') = ε / 2 := by
    rw [hε']
    field_simp
  filter_upwards [hwin ε' hε'0] with k hk
  rintro ⟨t, y⟩ ⟨ht, hy⟩
  rw [dist_comm, dist_eq_norm]
  change ‖iteratedFDeriv ℝ r (fun z a b => chartGramOnE (h k t) p₀ a b z) y -
    iteratedFDeriv ℝ r (fun z a b => chartGramOnE (g t) p₀ a b z) y‖ < ε
  have hx : (extChartAt I p₀).symm y ∈ (extChartAt I p₀).symm '' Metric.closedBall y₀ (ρ / 2) :=
    ⟨y, hy, rfl⟩
  have hxy : extChartAt I p₀ ((extChartAt I p₀).symm y) = y :=
    (extChartAt I p₀).right_inv (hCbT hy)
  have hentry : ∀ a b, ‖iteratedFDeriv ℝ r (chartGramOnE (h k t) p₀ a b) y -
      iteratedFDeriv ℝ r (chartGramOnE (g t) p₀ a b) y‖ ≤ ε / 2 := by
    intro a b
    have hb := hjet (h k t) (g t) _ hx a b
    rw [hxy] at hb
    have hsum : ∑ q ∈ Finset.range (r + 1),
        metricDerivNorm q (h k t) (g t) (g t₀) ((extChartAt I p₀).symm y) ≤ (r + 1) * ε' := by
      calc _ ≤ ∑ _q ∈ Finset.range (r + 1), ε' := Finset.sum_le_sum fun q hq =>
            (derivNorm_le_sup hKc (Nat.lt_succ_iff.mp (Finset.mem_range.mp hq)) _ _ _ hx).trans
              (hk t ht).le
        _ = (r + 1) * ε' := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          push_cast
          ring
    calc _ ≤ C₁ * ((r + 1) * ε') := hb.trans (mul_le_mul_of_nonneg_left hsum hC₁)
      _ ≤ (C₁ + 1) * ((r + 1) * ε') :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = ε / 2 := hε'eq
  have hsm : ∀ (G : SmoothRiemannianMetric I M) (a b : Fin (Module.finrank ℝ E)),
      ContDiffAt ℝ ∞ (chartGramOnE G p₀ a b) y := fun G a b =>
    (chartGramOnE_contDiffOn G p₀ a b).contDiffAt (hT.mem_nhds (hCbT hy))
  have hfin := norm_iteratedFDeriv_pi_sub_le
    (f := fun a z b => chartGramOnE (h k t) p₀ a b z)
    (g := fun a z b => chartGramOnE (g t) p₀ a b z)
    (fun a => contDiffAt_pi.2 fun b => hsm _ a b) (fun a => contDiffAt_pi.2 fun b => hsm _ a b)
    (by positivity) fun a => norm_iteratedFDeriv_pi_sub_le (hsm _ a) (hsm _ a) (by positivity)
      (hentry a)
  exact hfin.trans_lt (by linarith)

end Generic

section Assembly

variable {d : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin d)) M]
  [IsManifold (𝓡 d) ∞ M] [T2Space M] [SigmaCompactSpace M]

/-- **Joint `C^∞` convergence of coordinate forms of Ricci flows.** Let `g` and `h k` be families
of metrics with jointly smooth chart Gram entries on an open time set `A`, solving
`∂_σ g = -2 Ric(g)` at every `σ ∈ A`, with `h k t → g t` in every `C^m` on compacta, uniformly
for `t` in compact windows of `A` (measured with `g t`). Then the coordinate forms in the chart
at `p₀` converge in `C^∞` on compacta of `A × e.target`, jointly in `(σ, y)`. -/
theorem mapCInf_lrsmForm_of_ricciFlow (g : ℝ → SmoothRiemannianMetric (𝓡 d) M)
    (h : ℕ → ℝ → SmoothRiemannianMetric (𝓡 d) M) {A : Set ℝ} (hA : IsOpen A)
    (hg : ∀ (x : M) (i j : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin d)))), ContDiffOn ℝ ∞
      (fun q : ℝ × EuclideanSpace ℝ (Fin d) => chartGramOnE (g q.1) x i j q.2)
      (A ×ˢ (extChartAt (𝓡 d) x).target))
    (hh : ∀ (k : ℕ) (x : M) (i j : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin d)))),
      ContDiffOn ℝ ∞
        (fun q : ℝ × EuclideanSpace ℝ (Fin d) => chartGramOnE (h k q.1) x i j q.2)
        (A ×ˢ (extChartAt (𝓡 d) x).target))
    (hgrf : ∀ σ ∈ A, ∀ (x : M) (v w : TangentSpace (𝓡 d) x),
      HasDerivAt (fun s => (g s).inner x v w) (-2 * ricciTensor (g σ) x v w) σ)
    (hhrf : ∀ (k : ℕ), ∀ σ ∈ A, ∀ (x : M) (v w : TangentSpace (𝓡 d) x),
      HasDerivAt (fun s => (h k s).inner x v w) (-2 * ricciTensor (h k σ) x v w) σ)
    (hconv : ∀ Kc : Set M, IsCompact Kc → ∀ a b : ℝ, Icc a b ⊆ A → ∀ m : ℕ, ∀ ε : ℝ, 0 < ε →
      ∀ᶠ n in atTop, ∀ t ∈ Icc a b, metricDerivNormSupOn Kc m (h n t) (g t) (g t) < ε)
    (p₀ : M) :
    MapCInfConvergenceOnCompacts (A ×ˢ (extChartAt (𝓡 d) p₀).target)
      (fun k q => lrsmForm (h k q.1) p₀ q.2) (fun q => lrsmForm (g q.1) p₀ q.2) := by
  have hT := isOpen_extChartAt_target (I := 𝓡 d) p₀
  have hU : IsOpen (A ×ˢ (extChartAt (𝓡 d) p₀).target) := hA.prod hT
  have hGk : ∀ k, ContDiffOn ℝ ∞ (fun q : ℝ × EuclideanSpace ℝ (Fin d) =>
      chartGramPi (h k q.1) p₀ q.2) (A ×ˢ (extChartAt (𝓡 d) p₀).target) := fun k =>
    contDiffOn_pi.2 fun a => contDiffOn_pi.2 fun b => hh k p₀ a b
  have hGi : ContDiffOn ℝ ∞ (fun q : ℝ × EuclideanSpace ℝ (Fin d) =>
      chartGramPi (g q.1) p₀ q.2) (A ×ˢ (extChartAt (𝓡 d) p₀).target) :=
    contDiffOn_pi.2 fun a => contDiffOn_pi.2 fun b => hg p₀ a b
  have hGm :=
    RicciFlow.Analysis.Heat.JointConvergence.mapCInfConvergenceOnCompacts_of_ricciFlow_spatial
    (⇑(chartModelBasis (EuclideanSpace ℝ (Fin d)))) hU
    (fun k q => chartGramPi (h k q.1) p₀ q.2) (fun q => chartGramPi (g q.1) p₀ q.2) hGk hGi
    (fun k q hq => det_chartGramPi_ne_zero _ p₀ hq.2)
    (fun q hq => det_chartGramPi_ne_zero _ p₀ hq.2)
    (fun k q hq => hasDerivAt_chartGramPi_of_ricciFlow (h k) p₀ hq.2 (hhrf k q.1 hq.1))
    (fun q hq => hasDerivAt_chartGramPi_of_ricciFlow g p₀ hq.2 (hgrf q.1 hq.1))
    (fun Kq hKq hKqU r => tendstoUniformlyOn_chartGramPi_jets g h hA hg hconv p₀ Kq hKq hKqU r)
  refine RicciFlow.Analysis.mapCInf_bilinear_of_basis_entries
    (chartModelBasis (EuclideanSpace ℝ (Fin d))) hU _ _
    (fun k => lrsmForm_joint_contDiffOn (h k) p₀ (hh k p₀))
    (lrsmForm_joint_contDiffOn g p₀ (hg p₀)) fun i j => ?_
  simp only [lrsmForm_basis]
  have h1 := mapCInf_apply hU hGm hGk hGi i
  exact mapCInf_apply hU h1 (fun k => contDiffOn_pi.2 fun b => hh k p₀ i b)
    (contDiffOn_pi.2 fun b => hg p₀ i b) j

end Assembly

section Chart

variable {I : Option ℕ → Set ℝ} {P : ∀ o, MetricFlowPair.{u} (I o)} {A : Set ℝ}
  {C : MetricFlow.Correspondence.{u, v} (fun o => (P o).flow) A} {J : Set ℝ}

/-- The pulled-back stage metrics solve the Ricci flow equation at interior times of the limit
chart, for large `k` (naturality of `Ric`, `ricciTensor_localPull`). -/
theorem hasDerivAt_ccjmPull (K : ConvergenceChart P C J) {k : ℕ}
    (hk : K.lim.times ⊆ (K.chart k).times ∧ Function.Injective (K.toCarrier k) ∧
      IsLocalDiffeomorph (𝓡 K.lim.dim) (𝓡 (K.chart k).dim) ∞ (K.toCarrier k))
    {σ : ℝ} (hσ : σ ∈ interior K.lim.times) (x : K.lim.Carrier)
    (v w : TangentSpace (𝓡 K.lim.dim) x) :
    HasDerivAt (fun s => (ccjmPull K k s).inner x v w)
      (-2 * ricciTensor (ccjmPull K k σ) x v w) σ := by
  have hpull : ∀ s, ccjmPull K k s =
      localPullMetric ((K.chart k).metric s) (K.toCarrier k) hk.2.2 := fun s =>
    dite_eq_left hk.2.2
  simp only [hpull, localPullMetric_inner, ricciTensor_localPull]
  exact (K.chart k).isRicciFlowOn.hasDerivAt (interior_mono hk.1 hσ) _ _ _

end Chart

/-- **`ConvergenceChartJointFormStatement`**: joint `C^∞` convergence of the coordinate forms of
the pulled-back stage metrics. The finitely many early terms are replaced by the limit, so that
every term is a smooth Ricci flow at interior times; then `mapCInf_lrsmForm_of_ricciFlow`. -/
theorem convergenceChartJointForm : ConvergenceChartJointFormStatement.{u, v} := by
  classical
  intro I P A C J K p₀
  obtain ⟨k₁, hk₁⟩ := eventually_atTop.1 K.eventually_embedding
  set H' : ℕ → ℝ → SmoothRiemannianMetric (𝓡 K.lim.dim) K.lim.Carrier :=
    fun k => if k₁ ≤ k then ccjmPull K k else K.lim.metric with hH'
  have hgram : ∀ (k : ℕ) (x : K.lim.Carrier)
      (i j : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin K.lim.dim)))), ContDiffOn ℝ ∞
        (fun q : ℝ × EuclideanSpace ℝ (Fin K.lim.dim) => chartGramOnE (H' k q.1) x i j q.2)
        (interior K.lim.times ×ˢ (extChartAt (𝓡 K.lim.dim) x).target) := by
    intro k x i j
    by_cases hk : k₁ ≤ k
    · have hpull : ∀ σ, H' k σ = localPullMetric ((K.chart k).metric σ) (K.toCarrier k)
          (hk₁ k hk).2.2 := fun σ => by
        simp only [hH', ite_eq_left hk]
        exact dite_eq_left _
      simp only [hpull]
      exact chartGramOnE_localPullMetric_joint_contDiffOn (K.chart k).metric _
        ((isRicciFlowOn_contMDiffOn_interior (K.chart k).isRicciFlowOn).mono
          (prod_mono (interior_mono (hk₁ k hk).1) subset_rfl)) (K.toCarrier k) _ x i j
    · simp only [hH', ite_eq_right hk]
      exact convergenceChart_lim_chartGram K x i j
  have hrf : ∀ (k : ℕ), ∀ σ ∈ interior K.lim.times, ∀ (x : K.lim.Carrier)
      (v w : TangentSpace (𝓡 K.lim.dim) x),
      HasDerivAt (fun s => (H' k s).inner x v w) (-2 * ricciTensor (H' k σ) x v w) σ := by
    intro k σ hσ x v w
    by_cases hk : k₁ ≤ k
    · simp only [hH', ite_eq_left hk]
      exact hasDerivAt_ccjmPull K (hk₁ k hk) hσ x v w
    · simp only [hH', ite_eq_right hk]
      exact K.lim.isRicciFlowOn.hasDerivAt hσ x v w
  have hconv : ∀ Kc : Set K.lim.Carrier, IsCompact Kc → ∀ a b : ℝ,
      Icc a b ⊆ interior K.lim.times → ∀ m : ℕ, ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
        ∀ t ∈ Icc a b, metricDerivNormSupOn Kc m (H' n t) (K.lim.metric t)
          (K.lim.metric t) < ε := by
    intro Kc hKc a b hab m ε hε
    filter_upwards [convergenceChart_ccjmPull_tendsto K Kc hKc a b hab m ε hε,
      eventually_ge_atTop k₁] with n hn hnk t ht
    simp only [hH', ite_eq_left hnk]
    exact hn t ht
  have hmain := mapCInf_lrsmForm_of_ricciFlow K.lim.metric H' isOpen_interior
    (convergenceChart_lim_chartGram K) hgram (fun σ hσ x v w =>
      K.lim.isRicciFlowOn.hasDerivAt hσ x v w) hrf hconv p₀
  refine hmain.congr_eventually (isOpen_interior.prod (isOpen_extChartAt_target p₀)) ?_
    fun _ _ => rfl
  filter_upwards [eventually_ge_atTop k₁] with k hk q _
  simp only [hH', ite_eq_left hk]

end RicciFlow.Bamler.Structure
