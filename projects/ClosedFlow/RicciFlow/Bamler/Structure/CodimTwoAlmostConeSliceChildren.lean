/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CodimTwoAlmostConeSlice
import RicciFlow.Bamler.Structure.LimitFromStrongSplittingChartFormula
import RicciFlow.Bamler.Structure.ConeLimitRadialWindowBounds
import RicciFlow.Analysis.Heat.EuclideanParabolicInterior
import RicciFlow.Bamler.Entropy.Signs
import RicciFlow.Bamler.Structure.AlmostRadialConstruction
import RicciFlow.Bamler.Structure.StrongSplittingMonotonicity

/-! # Children of the almost-cone slice (`CodimTwoAlmostConeSlice.lean`)

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Thm_limit_from_almost_cone`
(lines 5742–5785), with the radial function `q = 4(T - s)(f - W) - Σ y²` of `eq_qi_def`.
We treat the four open children of `codimTwoAlmostConeSlice_of_open_children`.

## The Hessian defect through the charts (proved)

`almostConeSliceHessDefectChart` proves `AlmostConeSliceHessDefectChartStatement E k`. At a
point `w` where `Ψ : ℝ^d → M` is smooth with invertible pulled back metric matrix `G`, the
defect `|∇²f - 2(h - Σ dy_j ⊗ dy_j)|²` at `Ψ w` is `G^{aa'} G^{bb'} D_ab D_a'b'` with
`D_ab = H_ab(f ∘ Ψ) - 2 (G_ab - Σ ∂_a(y_j ∘ Ψ) ∂_b(y_j ∘ Ψ))`
(`chartRadialHessDefectFormula`, from `hessFun_basis_eq_jetHess` and `normSq0S_two_eq_coord`
of `LimitFromStrongSplittingChartFormula.lean`). This is a continuous function of the
coordinate `2`-jets at an invertible `G` (`tendsto_jetDefectNormSq`), and the row jets
converge to the limit jets (`sliceChart_fun_jet_tendsto`, the proof of
`sliceChart_jet_tendsto` for one function with a `FunctionLimit`).

## Compactness of the radial functions

`almostConeSliceRadialCompactness` (positive dimension) proves
`AlmostConeSliceRadialCompactnessStatement E k` over three existing named children: the heat
and conjugate parabolic interior cores (`ParabolicInteriorChartBound.lean`) and the Shi-type
metric child `RicciFlowChartMetricFamilyBoundStatement`. The conjugate core applied to the
kernel density (`ricci_kernel_adjoint`, mass one) bounds `K(p, T; ·, T + t)` in every `C^r`
through the charts (`SliceConvergence.kernel_chart_uniformlySmooth`); the density floor at
`σ = 0` and Faà di Bruno give the potential (`EventuallySmoothBoundedOn.neg_log`); the
coordinates are bounded by `strongSplittingSliceCoordinateBound_of_children`; `-Y ≤ W ≤ 0`
(`pointedNashEntropy_nonpos`) bounds the constants. Arzelà–Ascoli is
`exists_coordinateLimit_of_bounds`. No mean value inequality is needed: the conjugate core
takes an `L¹` bound. `almostConeSliceRadialCompactness_of_children` is the same theorem with
the sign of `W` as the child `LimitRowNashNonposStatement`, proved in positive dimension.

## Single-time smallness

`LimitRow.eventually_defect_window_integral_le` (proved) is the space-time input:
`almostRadial_homogeneous_estimates` at `max εᵢ δᵢ` and `α = 0` gives that on every window
`[T + t - η, T + t + η]` the time integral of the conjugate integrals of both defects tends
to zero. The passage to one slice is the single shared child
`AlmostConeSliceDefectTransferStatement`; `almostConeSliceHessDefectSmall_of_transfer` and
`almostConeSliceEnergyDefectSmall_of_transfer` close the two smallness children over it, and
`codimTwoAlmostConeSlice_of_cores` assembles `CodimTwoAlmostConeSliceStatement`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.MetricSmoothing
open DifferentialGeometry.CheegerGromovCompactness
open RicciFlow.Analysis.Heat.Evolving
open scoped Manifold ContDiff Topology ENNReal
universe u uE
namespace RicciFlow.Bamler.Structure

/-! ## The defect as a function of coordinate jets -/

section JetDefect

variable {d k : ℕ}

/-- The coordinate defect `D_ab = H_ab - 2 (G_ab - Σ_j ∂_a Y_j ∂_b Y_j)`. -/
def jetDefectEntry (Dq : CoordJet d) (Dy : Fin k → CoordJet d) (a b : Fin d) : ℝ :=
  jetHess Dq a b - 2 * (Dq.1 a b - ∑ j, (Dy j).2.2.1 a * (Dy j).2.2.1 b)

/-- The squared defect norm `G^{aa'} G^{bb'} D_ab D_a'b'`. -/
def jetDefectNormSq (Dq : CoordJet d) (Dy : Fin k → CoordJet d) : ℝ :=
  ∑ a, ∑ b, ∑ a', ∑ b', Dq.1⁻¹ a a' * Dq.1⁻¹ b b' * jetDefectEntry Dq Dy a b *
    jetDefectEntry Dq Dy a' b'

theorem tendsto_jetDefectNormSq {α : Type*} {l : Filter α} {Dq : α → CoordJet d}
    {Dq₀ : CoordJet d} {Dy : α → Fin k → CoordJet d} {Dy₀ : Fin k → CoordJet d}
    (hq : Tendsto Dq l (𝓝 Dq₀)) (hy : ∀ j, Tendsto (fun x => Dy x j) l (𝓝 (Dy₀ j)))
    (h0 : Dq₀.1.det ≠ 0) :
    Tendsto (fun x => jetDefectNormSq (Dq x) (Dy x)) l (𝓝 (jetDefectNormSq Dq₀ Dy₀)) := by
  have hi := tendsto_jet_inv hq h0
  have hE : ∀ a b, Tendsto (fun x => jetDefectEntry (Dq x) (Dy x) a b) l
      (𝓝 (jetDefectEntry Dq₀ Dy₀ a b)) := by
    intro a b
    have hY : ∀ j c, Tendsto (fun x => (Dy x j).2.2.1 c) l (𝓝 ((Dy₀ j).2.2.1 c)) :=
      fun j c => tendsto_pi_nhds.1 (hy j).snd_nhds.snd_nhds.fst_nhds c
    unfold jetDefectEntry
    refine (tendsto_jetHess hq h0 a b).sub (Tendsto.const_mul _ (Tendsto.sub
      (tendsto_matrix_entry hq.fst_nhds a b) (tendsto_finsetSum _ fun j _ => ?_)))
    exact (hY j a).mul (hY j b)
  unfold jetDefectNormSq
  refine tendsto_finsetSum _ fun a _ => tendsto_finsetSum _ fun b _ =>
    tendsto_finsetSum _ fun a' _ => tendsto_finsetSum _ fun b' _ => ?_
  exact (((tendsto_matrix_entry hi a a').mul (tendsto_matrix_entry hi b b')).mul
    (hE a b)).mul (hE a' b')

end JetDefect

/-! ## The coordinate formula -/

section Formula

open ChartFormula

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

/-- The value of a `1`-form product on the pair `(u, v)`. -/
theorem product_differential_apply_vec2 (u₀ : M → ℝ) (x : M) (u v : TangentSpace 𝓘(ℝ, E) x) :
    (differential1FormFun (I := 𝓘(ℝ, E)) u₀ x).product
        (differential1FormFun (I := 𝓘(ℝ, E)) u₀ x) (fun a : Fin 2 => if a = 0 then u else v) =
      mvfderiv (I := 𝓘(ℝ, E)) u₀ x u * mvfderiv (I := 𝓘(ℝ, E)) u₀ x v := by
  rw [Tensor0SSpace.product_apply]
  have hc : (fun a : Fin 2 => if a = 0 then u else v) ∘ (Fin.castAdd 1 : Fin 1 → Fin (1 + 1)) =
      fun _ => u := by
    funext i
    fin_cases i
    rfl
  have hn : (fun a : Fin 2 => if a = 0 then u else v) ∘ (Fin.natAdd 1 : Fin 1 → Fin (1 + 1)) =
      fun _ => v := by
    funext i
    fin_cases i
    rfl
  rw [hc, hn, differential1FormFun_apply_eq_mvfderiv, differential1FormFun_apply_eq_mvfderiv]

/-- **The radial Hessian defect through a local diffeomorphism.** -/
theorem chartRadialHessDefectFormula [NeZero (Module.finrank ℝ E)] [T2Space M]
    [SigmaCompactSpace M] (h : SmoothRiemannianMetric 𝓘(ℝ, E) M) {d k : ℕ}
    {Ψ : EuclideanSpace ℝ (Fin d) → M} {f : M → ℝ} {y : Fin k → M → ℝ}
    {w : EuclideanSpace ℝ (Fin d)} (hd : d = Module.finrank ℝ E)
    (hΨ : ContMDiffAt (𝓡 d) 𝓘(ℝ, E) ∞ Ψ w) (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ f)
    (hy : ∀ j, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (y j))
    (hdet : (coordJet (pullbackMetricCoefficients h Ψ) (fun v => f (Ψ v)) w).1.det ≠ 0) :
    normSq0S h (Ψ w) 2 (hessTensorAt h f (Ψ w) - (2 : ℝ) • (metricTensor0S h (Ψ w) -
        ∑ j : Fin k, (differential1FormFun (I := 𝓘(ℝ, E)) (y j) (Ψ w)).product
          (differential1FormFun (I := 𝓘(ℝ, E)) (y j) (Ψ w)))) =
      jetDefectNormSq (coordJet (pullbackMetricCoefficients h Ψ) (fun v => f (Ψ v)) w)
        (fun j => coordJet (pullbackMetricCoefficients h Ψ) (fun v => y j (Ψ v)) w) := by
  set D := coordJet (pullbackMetricCoefficients h Ψ) (fun v => f (Ψ v)) w with hD
  set Dy := fun j => coordJet (pullbackMetricCoefficients h Ψ) (fun v => y j (Ψ v)) w with hDy
  obtain ⟨b, hb⟩ := exists_basis_of_det (E := E)
    (mfderiv (𝓡 d) 𝓘(ℝ, E) Ψ w : EuclideanSpace ℝ (Fin d) →L[ℝ] E)
    (h.inner (Ψ w) : E →L[ℝ] E →L[ℝ] ℝ) hd hdet
  have hinv := metricInverseInBasis_coordJet h hdet b hb
  have hGb : ∀ i j, h.inner (Ψ w) (b i) (b j) = D.1 i j := fun i j => by
    rw [hb, hb]
    rfl
  have hdY : ∀ j i, mvfderiv (I := 𝓘(ℝ, E)) (y j) (Ψ w) (b i : TangentSpace 𝓘(ℝ, E) (Ψ w)) =
      (Dy j).2.2.1 i := by
    intro j i
    have hc := congrArg (fun T => T (basisVec i)) (mvfderiv_comp (f := Ψ) (g := y j) w
      ((hy j).contMDiffAt.mdifferentiableAt (by simp)) (hΨ.mdifferentiableAt (by simp)))
    rw [mvfderiv_eq_fderiv] at hc
    simp only [hDy, coordJet]
    change _ = (fderiv ℝ (y j ∘ Ψ) w) (basisVec i)
    rw [hb i]
    exact hc.symm
  have key : ∀ i j, (hessTensorAt h f (Ψ w) - (2 : ℝ) • (metricTensor0S h (Ψ w) -
      ∑ m : Fin k, (differential1FormFun (I := 𝓘(ℝ, E)) (y m) (Ψ w)).product
        (differential1FormFun (I := 𝓘(ℝ, E)) (y m) (Ψ w))))
        (fun a : Fin 2 => if a = 0 then b i else b j) = jetDefectEntry D Dy i j := by
    intro i j
    have h1 : hessTensorAt h f (Ψ w) (fun a : Fin 2 => if a = 0 then b i else b j) =
        jetHess D i j :=
      (hessTensorAt_apply h f (Ψ w) (b i) (b j)).trans
        (hessFun_basis_eq_jetHess h hΨ hf hdet b hb i j)
    have h2 : ∀ m, ((differential1FormFun (I := 𝓘(ℝ, E)) (y m) (Ψ w)).product
        (differential1FormFun (I := 𝓘(ℝ, E)) (y m) (Ψ w)))
        (fun a : Fin 2 => if a = 0 then b i else b j) = (Dy m).2.2.1 i * (Dy m).2.2.1 j :=
      fun m => (product_differential_apply_vec2 (y m) (Ψ w) (b i) (b j)).trans
        (by rw [hdY, hdY])
    have e1 : metricTensor0S h (Ψ w) (fun a : Fin 2 => if a = 0 then b i else b j) =
        D.1 i j := by
      rw [metricTensor0S_apply]
      exact hGb i j
    have e2 : (∑ m : Fin k, (differential1FormFun (I := 𝓘(ℝ, E)) (y m) (Ψ w)).product
        (differential1FormFun (I := 𝓘(ℝ, E)) (y m) (Ψ w)) : Tensor0SSpace 2 𝓘(ℝ, E) (Ψ w))
        (fun a : Fin 2 => if a = 0 then b i else b j) =
        ∑ m, (Dy m).2.2.1 i * (Dy m).2.2.1 j := by
      rw [Tensor0SSpace.sum_apply]
      exact Finset.sum_congr rfl fun m _ => h2 m
    rw [Tensor0SSpace.sub_apply, Tensor0SSpace.smul_apply, Tensor0SSpace.sub_apply, h1, e1, e2]
    rfl
  rw [normSq0S_two_eq_coord h (Ψ w) b _ hinv]
  unfold jetDefectNormSq
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun k' _ => Finset.sum_congr rfl fun l _ => ?_
  exact congrArg₂ (fun x y => D.1⁻¹ i k' * D.1⁻¹ j l * x * y) (key i j) (key k' l)

end Formula

/-! ## Convergence of the jets of one function -/

section Jets

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **The coordinate `2`-jets of row functions with a `FunctionLimit` converge**, as in
`sliceChart_jet_tendsto`. -/
theorem sliceChart_fun_jet_tendsto {Y : ℝ} {X : ℕ → LimitRow.{u} E Y} {φ : ℕ → ℕ} {t : ℝ}
    {d : ℕ} {N : Type u} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin d)) N]
    [IsManifold (𝓡 d) ∞ N] {g : SmoothRiemannianMetric (𝓡 d) N}
    (L : SliceConvergence X φ t g) {ψ : ℕ → ℕ} (hψ : StrictMono ψ) (Q : ∀ i, (X i).M → ℝ)
    (hQ : ∀ᶠ i in atTop, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (Q (φ (ψ i)))) {q : N → ℝ}
    (hq : L.FunctionLimit Q ψ q)
    {c : OpenPartialHomeomorph N (EuclideanSpace ℝ (Fin d))}
    (hcA : c ∈ atlas (EuclideanSpace ℝ (Fin d)) N) {w₀ : EuclideanSpace ℝ (Fin d)}
    (hw₀ : w₀ ∈ c.target) :
    Tendsto (fun p : ℕ × EuclideanSpace ℝ (Fin d) => coordJet
        (pullbackMetricCoefficients ((X (φ (ψ p.1))).S.base.metric ((X (φ (ψ p.1))).T + t))
          (L.chart (ψ p.1) ∘ c.symm))
        (fun v => Q (φ (ψ p.1)) ((L.chart (ψ p.1) ∘ c.symm) v)) p.2)
      (atTop ×ˢ 𝓝 w₀)
      (𝓝 (coordJet (pullbackMetricCoefficients g c.symm) (fun v => q (c.symm v)) w₀)) ∧
    ∀ᶠ p in atTop ×ˢ 𝓝 w₀, ContMDiffAt (𝓡 d) 𝓘(ℝ, E) ∞ (L.chart (ψ p.1) ∘ c.symm) p.2 ∧
      ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (Q (φ (ψ p.1))) := by
  set Bi : ℕ → EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ := fun i =>
    pullbackMetricCoefficients ((X (φ (ψ i))).S.base.metric ((X (φ (ψ i))).T + t))
      (L.chart (ψ i) ∘ c.symm) with hBi
  set Binf := pullbackMetricCoefficients g c.symm with hBinf
  set Yi : ℕ → EuclideanSpace ℝ (Fin d) → ℝ := fun i v =>
    Q (φ (ψ i)) ((L.chart (ψ i) ∘ c.symm) v) with hYi
  set Yinf : EuclideanSpace ℝ (Fin d) → ℝ := fun v => q (c.symm v) with hYinf
  obtain ⟨r, hr, hrt⟩ := Metric.isOpen_iff.mp c.open_target w₀ hw₀
  set K := Metric.closedBall w₀ (r / 2) with hK
  have hKt : K ⊆ c.target := (Metric.closedBall_subset_ball (half_lt_self hr)).trans hrt
  have hKc : IsCompact K := isCompact_closedBall _ _
  have hKn : K ∈ 𝓝 w₀ := Metric.closedBall_mem_nhds _ (half_pos hr)
  have hwt : c.target ∈ 𝓝 w₀ := c.open_target.mem_nhds hw₀
  have hψt := hψ.tendsto_atTop
  have hcs : ContMDiffOn (𝓡 d) (𝓡 d) ∞ c.symm c.target :=
    contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas hcA)
  have hdom : ∀ᶠ i in atTop, c.symm '' K ⊆ L.domain (ψ i) :=
    hψt.eventually (L.exhausts _ (hKc.image_of_continuousOn (c.continuousOn_symm.mono hKt)))
  have hrow := hQ
  -- the open sets where the chart compositions are smooth
  set U : ℕ → Set (EuclideanSpace ℝ (Fin d)) := fun i => c.target ∩ c.symm ⁻¹' L.domain (ψ i)
    with hU
  have hUo : ∀ i, IsOpen (U i) := fun i => c.isOpen_inter_preimage_symm (L.domain_open _)
  have hUs : ∀ i, ContMDiffOn (𝓡 d) 𝓘(ℝ, E) ∞ (L.chart (ψ i) ∘ c.symm) (U i) := fun i =>
    (L.chart_smooth (ψ i)).comp (hcs.mono inter_subset_left) fun _ hw => hw.2
  have hKU : ∀ᶠ i in atTop, K ⊆ U i := by
    filter_upwards [hdom] with i hi w hw using ⟨hKt hw, hi ⟨w, hw, rfl⟩⟩
  have hB : ∀ i, ContDiffOn ℝ ∞ (Bi i) (U i) := fun i =>
    contDiffOn_pullback_metric_coefficients _ (hUo i) (hUs i)
  have hBinfs : ContDiffOn ℝ ∞ Binf c.target :=
    contDiffOn_pullback_metric_coefficients g c.open_target hcs
  have hYis : ∀ᶠ i in atTop, ∀ w ∈ K, ContDiffAt ℝ ∞ (Yi i) w := by
    filter_upwards [hrow, hKU] with i hi hiU w hw
    exact contMDiffAt_iff_contDiffAt.mp
      (hi.contMDiffAt.comp w ((hUs i).contMDiffAt ((hUo i).mem_nhds (hiU hw))))
  have hYinfs : ContDiffOn ℝ ∞ Yinf c.target :=
    contMDiffOn_iff_contDiffOn.mp (hq.1.comp_contMDiffOn hcs)
  have hbv : ∀ p : Fin d, basisVec p ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1 :=
    fun p => mem_closedBall_zero_iff.mpr (by simp)
  -- continuity of the limit jet
  have C1 : ∀ p q : Fin d, ContinuousAt (fun w => Binf w (basisVec p) (basisVec q)) w₀ :=
    fun p q => ((hBinfs.continuousOn.continuousAt hwt).clm_apply continuousAt_const).clm_apply
      continuousAt_const
  have C2 : ∀ l p q : Fin d,
      ContinuousAt (fun w => fderiv ℝ Binf w (basisVec l) (basisVec p) (basisVec q)) w₀ :=
    fun l p q => ((((hBinfs.continuousOn_fderiv_of_isOpen c.open_target (by simp)).continuousAt
      hwt).clm_apply continuousAt_const).clm_apply continuousAt_const).clm_apply
      continuousAt_const
  have C3 : ∀ p : Fin d, ContinuousAt (fun w => fderiv ℝ Yinf w (basisVec p)) w₀ :=
    fun p => ((hYinfs.continuousOn_fderiv_of_isOpen c.open_target (by simp)).continuousAt
      hwt).clm_apply continuousAt_const
  have hC2 : ContinuousOn (iteratedFDeriv ℝ 2 Yinf) c.target :=
    (hYinfs.continuousOn_iteratedFDerivWithin (m := 2) (by simp)
      c.open_target.uniqueDiffOn).congr
      fun w hw => (iteratedFDerivWithin_of_isOpen 2 c.open_target hw).symm
  have C4 : ∀ p q : Fin d,
      ContinuousAt (fun w => iteratedFDeriv ℝ 2 Yinf w ![basisVec p, basisVec q]) w₀ :=
    fun p q => (continuous_eval_const _).continuousAt.comp (hC2.continuousAt hwt)
  -- convergence of the row jet, component by component
  have T1 : ∀ p q : Fin d, Tendsto (fun x : ℕ × EuclideanSpace ℝ (Fin d) =>
      Bi x.1 x.2 (basisVec p) (basisVec q)) (atTop ×ˢ 𝓝 w₀)
      (𝓝 (Binf w₀ (basisVec p) (basisVec q))) := by
    intro p q
    refine tendsto_prod_of_eventually_dist_le
      (F := fun i w => Bi i w (basisVec p) (basisVec q)) hKn ?_ (C1 p q)
    intro ε hε
    obtain ⟨k0, hk0⟩ := (L.metric_converges c hcA K hKt hKc 0) ε hε
    filter_upwards [hψt.eventually_ge_atTop k0] with i hi w hw
    have h := hk0 (ψ i) hi 0 le_rfl (w, basisVec p, basisVec q) ⟨hw, hbv p, hbv q⟩
    rw [mapDerivNorm, norm_iteratedFDeriv_zero, Real.norm_eq_abs] at h
    rw [Real.dist_eq]
    exact h
  have T2 : ∀ l p q : Fin d, Tendsto (fun x : ℕ × EuclideanSpace ℝ (Fin d) =>
      fderiv ℝ (Bi x.1) x.2 (basisVec l) (basisVec p) (basisVec q)) (atTop ×ˢ 𝓝 w₀)
      (𝓝 (fderiv ℝ Binf w₀ (basisVec l) (basisVec p) (basisVec q))) := by
    intro l p q
    refine tendsto_prod_of_eventually_dist_le
      (F := fun i w => fderiv ℝ (Bi i) w (basisVec l) (basisVec p) (basisVec q)) hKn ?_
      (C2 l p q)
    intro ε hε
    obtain ⟨k0, hk0⟩ := (L.metric_converges c hcA K hKt hKc 1) ε hε
    filter_upwards [hψt.eventually_ge_atTop k0, hKU] with i hi hiU w hw
    have hd1 : DifferentiableAt ℝ (Bi i) w :=
      ((hB i).contDiffAt ((hUo i).mem_nhds (hiU hw))).differentiableAt (by simp)
    have hd2 : DifferentiableAt ℝ Binf w :=
      (hBinfs.contDiffAt (c.open_target.mem_nhds (hKt hw))).differentiableAt (by simp)
    obtain ⟨hF1, hF1'⟩ := fderiv_bilin_eval_fst hd1 (basisVec p) (basisVec q)
    obtain ⟨hF2, hF2'⟩ := fderiv_bilin_eval_fst hd2 (basisVec p) (basisVec q)
    have h := hk0 (ψ i) hi 1 le_rfl (w, basisVec p, basisVec q) ⟨hw, hbv p, hbv q⟩
    rw [mapDerivNorm, norm_iteratedFDeriv_one] at h
    change ‖fderiv ℝ (fun q' : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ×
      EuclideanSpace ℝ (Fin d) => Bi i q'.1 q'.2.1 q'.2.2 - Binf q'.1 q'.2.1 q'.2.2)
      (w, basisVec p, basisVec q)‖ ≤ ε at h
    rw [fderiv_fun_sub hF1 hF2] at h
    rw [Real.dist_eq, ← hF1' (basisVec l), ← hF2' (basisVec l),
      ← sub_apply, ← Real.norm_eq_abs]
    have hn : ‖((basisVec l, 0, 0) : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ×
        EuclideanSpace ℝ (Fin d))‖ ≤ 1 := by
      simp [Prod.norm_def]
    exact (ContinuousLinearMap.le_opNorm _ _).trans
      ((mul_le_of_le_one_right (norm_nonneg _) hn).trans h)
  have T3 : ∀ p : Fin d, Tendsto (fun x : ℕ × EuclideanSpace ℝ (Fin d) =>
      fderiv ℝ (Yi x.1) x.2 (basisVec p)) (atTop ×ˢ 𝓝 w₀)
      (𝓝 (fderiv ℝ Yinf w₀ (basisVec p))) := by
    intro p
    refine tendsto_prod_of_eventually_dist_le
      (F := fun i w => fderiv ℝ (Yi i) w (basisVec p)) hKn ?_ (C3 p)
    intro ε hε
    obtain ⟨k0, hk0⟩ := hq.2 c hcA K hKc hKt 1 ε hε
    filter_upwards [hYis, eventually_ge_atTop k0] with i hi hik w hw
    have hd1 := (hi w hw).differentiableAt (by simp)
    have hd2 := (hYinfs.contDiffAt (c.open_target.mem_nhds (hKt hw))).differentiableAt
      (by simp)
    have h := hk0 i hik 1 le_rfl w hw
    rw [mapDerivNorm, norm_iteratedFDeriv_one] at h
    change ‖fderiv ℝ (fun v => Yi i v - Yinf v) w‖ ≤ ε at h
    rw [fderiv_fun_sub hd1 hd2] at h
    rw [Real.dist_eq, ← sub_apply, ← Real.norm_eq_abs]
    refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
    simpa using h
  have T4 : ∀ p q : Fin d, Tendsto (fun x : ℕ × EuclideanSpace ℝ (Fin d) =>
      iteratedFDeriv ℝ 2 (Yi x.1) x.2 ![basisVec p, basisVec q]) (atTop ×ˢ 𝓝 w₀)
      (𝓝 (iteratedFDeriv ℝ 2 Yinf w₀ ![basisVec p, basisVec q])) := by
    intro p q
    refine tendsto_prod_of_eventually_dist_le
      (F := fun i w => iteratedFDeriv ℝ 2 (Yi i) w ![basisVec p, basisVec q]) hKn ?_ (C4 p q)
    intro ε hε
    obtain ⟨k0, hk0⟩ := hq.2 c hcA K hKc hKt 2 ε hε
    filter_upwards [hYis, eventually_ge_atTop k0] with i hi hik w hw
    have h := hk0 i hik 2 le_rfl w hw
    rw [mapDerivNorm] at h
    change ‖iteratedFDeriv ℝ 2 (Yi i - Yinf) w‖ ≤ ε at h
    rw [iteratedFDeriv_sub_apply ((hi w hw).of_le (by simp))
      ((hYinfs.contDiffAt (c.open_target.mem_nhds (hKt hw))).of_le (by simp))] at h
    rw [Real.dist_eq, ← sub_apply, ← Real.norm_eq_abs]
    refine (ContinuousMultilinearMap.le_opNorm _ _).trans ?_
    simpa [Fin.prod_univ_two] using h
  refine ⟨?_, ?_⟩
  · unfold coordJet
    refine Tendsto.prodMk_nhds ?_ (Tendsto.prodMk_nhds ?_ (Tendsto.prodMk_nhds ?_ ?_))
    · exact tendsto_pi_nhds.2 fun p => tendsto_pi_nhds.2 fun q => T1 p q
    · exact tendsto_pi_nhds.2 fun l => tendsto_pi_nhds.2 fun p => tendsto_pi_nhds.2 fun q =>
        T2 l p q
    · exact tendsto_pi_nhds.2 T3
    · exact tendsto_pi_nhds.2 fun p => tendsto_pi_nhds.2 fun q => T4 p q
  · filter_upwards [(hKU.and hrow).prod_mk (eventually_mem_set.mpr hKn)] with x hx
    exact ⟨(hUs x.1).contMDiffAt ((hUo x.1).mem_nhds (hx.1.1 hx.2)), hx.1.2⟩


end Jets

/-! ## The Hessian-defect chart child -/

section HessChart

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **`AlmostConeSliceHessDefectChartStatement`, proved.** -/
theorem almostConeSliceHessDefectChart (k : ℕ) :
    AlmostConeSliceHessDefectChartStatement.{u} E k := by
  intro _ Y X y hlim hy φ hφ t ht d N _ _ _ _ _ g hd L χ hχ yinf hyinf q hq z₀ ε hε
  have : NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin d))) :=
    ⟨by rw [finrank_euclideanSpace_fin, hd]; exact NeZero.ne _⟩
  set c := chartAt (EuclideanSpace ℝ (Fin d)) z₀ with hc
  have hcA : c ∈ atlas (EuclideanSpace ℝ (Fin d)) N := chart_mem_atlas _ z₀
  have hz₀ : z₀ ∈ c.source := mem_chart_source _ z₀
  set w₀ : EuclideanSpace ℝ (Fin d) := c z₀ with hw₀def
  have hw₀ : w₀ ∈ c.target := c.map_source hz₀
  have hw₀' : w₀ ∈ (extChartAt (𝓡 d) z₀).target := mem_extChartAt_target z₀
  have hz : c.symm w₀ = z₀ := c.left_inv hz₀
  have hband := (hφ.comp hχ).tendsto_atTop.eventually (LimitRow.eventually_mem_band hlim ht)
  have hQ : ∀ᶠ i in atTop, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞
      ((fun i => (X i).radial (y i) ((X i).T + t)) (φ (χ i))) := by
    filter_upwards [hband] with i hi
    exact (X (φ (χ i))).radial_contMDiff (hy (φ (χ i))) hi
  have hY : ∀ j, ∀ᶠ i in atTop, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞
      ((fun i => y i j ((X i).T + t)) (φ (χ i))) := fun j => by
    filter_upwards [hband] with i hi
    exact splitting_component_contMDiff ((hy (φ (χ i))).smooth j) hi
  have hyF : ∀ j, L.FunctionLimit (fun i => y i j ((X i).T + t)) χ (yinf j) :=
    fun j => ⟨hyinf.1 j, fun c hc => hyinf.2 j c hc⟩
  obtain ⟨hTq, hevq⟩ := sliceChart_fun_jet_tendsto L hχ _ hQ hq hcA hw₀
  have hTy := fun j => (sliceChart_fun_jet_tendsto L hχ _ (hY j) (hyF j) hcA hw₀).1
  have hevy : ∀ᶠ p in atTop ×ˢ 𝓝 w₀, ∀ j, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞
      (y (φ (χ p.1)) j ((X (φ (χ p.1))).T + t)) :=
    eventually_all.mpr fun j =>
      ((sliceChart_fun_jet_tendsto L hχ _ (hY j) (hyF j) hcA hw₀).2.mono fun p hp => hp.2)
  have hdet : (coordJet (pullbackMetricCoefficients g c.symm) (fun v => q (c.symm v))
      w₀).1.det ≠ 0 :=
    coordJet_det_ne_zero fun v hv => chartCoeff_pos g z₀ hw₀' hv
  have hlimF := chartRadialHessDefectFormula g (Ψ := c.symm) (f := q) (y := yinf) (w := w₀)
    finrank_euclideanSpace_fin.symm
    (contMDiffOn_chart_symm.contMDiffAt (c.open_target.mem_nhds hw₀)) hq.1 hyinf.1 hdet
  rw [hz] at hlimF
  have hTn := tendsto_jetDefectNormSq hTq hTy hdet
  have hdetev := ((continuous_id.matrix_det.tendsto _).comp hTq.fst_nhds).eventually_ne hdet
  refine exists_nhds_of_eventually_prod_chart c hz₀
    (Q := fun i z => |(X (φ (χ i))).radialHessDefect (y (φ (χ i))) ((X (φ (χ i))).T + t)
      (L.chart (χ i) z) - sliceRadialHessDefect g q yinf z₀| ≤ ε) ?_
  filter_upwards [hTn.eventually (Metric.closedBall_mem_nhds _ hε), hdetev, hevq, hevy]
    with p hp1 hp2 hp3 hp4
  have hrowF : (X (φ (χ p.1))).radialHessDefect (y (φ (χ p.1))) ((X (φ (χ p.1))).T + t)
      (L.chart (χ p.1) (c.symm p.2)) = _ :=
    chartRadialHessDefectFormula ((X (φ (χ p.1))).S.base.metric ((X (φ (χ p.1))).T + t))
      (Ψ := L.chart (χ p.1) ∘ c.symm) hd hp3.1 hp3.2 hp4 hp2
  rw [hrowF, sliceRadialHessDefect, hlimF, ← Real.dist_eq]
  exact hp1

end HessChart

/-! ## Compactness of the radial functions -/

section Compactness

open RicciFlow.Analysis.Heat.ParabolicInterior RicciFlow.Analysis.Heat.Evolving.Pseudolocality
open RicciFlow.Bamler.Entropy DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Integral.Measure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private local instance {Y : ℝ} (X : LimitRow.{u} E Y) : MeasurableSpace X.M := borel _
private local instance {Y : ℝ} (X : LimitRow.{u} E Y) : BorelSpace X.M := ⟨rfl⟩

/-- Eventually bounded constants are uniformly smooth. -/
theorem eventuallyUniformlySmoothOn_seq_const {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] (W : Set V) (a : ℕ → ℝ) {A : ℝ} (hA : ∀ᶠ n in atTop, |a n| ≤ A) :
    EventuallyUniformlySmoothOn W (fun n _ => a n) := by
  refine ⟨Eventually.of_forall fun _ => contDiffOn_const, fun Q _ _ m => ⟨max A 0, ?_⟩⟩
  filter_upwards [hA] with n hn x _
  change ‖iteratedFDeriv ℝ m (fun _ : V => a n) x‖ ≤ max A 0
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs]
    exact hn.trans (le_max_left _ _)
  · rw [iteratedFDeriv_const_of_ne hm.ne' (a n)]
    simp

variable (E) in
/-- **Child (nonpositive pointed Nash entropy on limit rows).** `𝒩_{p,T}(1) ≤ 0`. Proved for
positive dimension (`limitRowNashNonpos`, from `pointedNashEntropy_nonpos`); it is used only
to bound the constants `Wᵢ` of the radial functions. -/
def LimitRowNashNonposStatement : Prop :=
  ∀ (Y : ℝ) (Z : LimitRow.{u} E Y),
    pointedNashEntropy Z.S.base.metric Z.K (Z.T - 1) Z.T Z.p ≤ 0

/-- **`LimitRowNashNonposStatement` in positive dimension.** -/
theorem limitRowNashNonpos [NeZero (Module.finrank ℝ E)] :
    LimitRowNashNonposStatement.{u} E := by
  intro Y Z
  have h1 : (1 : ℝ) ≤ Z.T - splittingStart Z.T Z.tolerance 1 := by
    have h := Z.tolerance_mem
    simp only [splittingStart, one_pow, mul_one, sub_sub_cancel]
    exact (one_le_inv₀ h.1).mpr h.2.le
  exact pointedNashEntropy_nonpos Z.S Z.isSolutionOn Z.heatKernel Z.locallySmooth le_rfl
    Z.regularSlab Z.window ⟨one_pos, h1⟩ Z.p

variable {Y : ℝ} {X : ℕ → LimitRow.{u} E Y} {φ : ℕ → ℕ} {t : ℝ} {d : ℕ} {N : Type u}
  [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin d)) N] [IsManifold (𝓡 d) ∞ N]
  {g : SmoothRiemannianMetric (𝓡 d) N}

/-- The kernel density has `L¹` norm at most one on every set, at earlier times. -/
theorem LimitRow.kernel_setLIntegral_abs_le (Z : LimitRow.{u} E Y) {τ : ℝ}
    (hτ : τ ∈ Ico (splittingStart Z.T Z.tolerance 1) Z.T) (S : Set Z.M) :
    ∫⁻ x in S, ENNReal.ofReal |Z.K Z.p Z.T x τ| ∂sliceVolume Z.S.base.metric τ ≤
      ENNReal.ofReal 1 := by
  have hK := Z.heatKernel
  have hpos (x : Z.M) : 0 < Z.K Z.p Z.T x τ := hK.positive τ Z.T hτ.1 hτ.2 le_rfl Z.p x
  have hint : Integrable (fun x => Z.K Z.p Z.T x τ) (sliceVolume Z.S.base.metric τ) := by
    simpa using hK.integrableEarlier τ Z.T hτ.1 hτ.2 le_rfl Z.p (fun _ => 1) continuous_const
  calc ∫⁻ x in S, ENNReal.ofReal |Z.K Z.p Z.T x τ| ∂sliceVolume Z.S.base.metric τ
      ≤ ∫⁻ x, ENNReal.ofReal |Z.K Z.p Z.T x τ| ∂sliceVolume Z.S.base.metric τ :=
        setLIntegral_le_lintegral _ _
    _ = ∫⁻ x, ENNReal.ofReal (Z.K Z.p Z.T x τ) ∂sliceVolume Z.S.base.metric τ :=
        lintegral_congr fun x => by rw [abs_of_pos (hpos x)]
    _ = ENNReal.ofReal (∫ x, Z.K Z.p Z.T x τ ∂sliceVolume Z.S.base.metric τ) :=
        (ofReal_integral_eq_lintegral_ofReal hint
          (Eventually.of_forall fun x => (hpos x).le)).symm
    _ = ENNReal.ofReal 1 := by rw [hK.mass τ Z.T hτ.1 hτ.2 le_rfl Z.p]

/-- **The kernel density read through the charts is uniformly smooth**, over the conjugate
parabolic core and the Shi-type metric child. -/
theorem SliceConvergence.kernel_chart_uniformlySmooth
    (hcore : ParabolicInteriorChartBoundConjugateStatement.{u} E)
    (hshi : RicciFlowChartMetricFamilyBoundStatement.{u} E)
    (hlim : Tendsto (fun i => (X i).tolerance) atTop (𝓝 0)) (hφ : StrictMono φ) (ht : t < 0)
    (hd : d = Module.finrank ℝ E) (L : SliceConvergence X φ t g)
    {c : OpenPartialHomeomorph N (EuclideanSpace ℝ (Fin d))}
    (hc : c ∈ atlas (EuclideanSpace ℝ (Fin d)) N) {U : Set (EuclideanSpace ℝ (Fin d))}
    (hUo : IsOpen U) (hUc : IsCompact (closure U)) (hUt : closure U ⊆ c.target) :
    EventuallyUniformlySmoothOn U (fun i w =>
      (X (φ i)).K (X (φ i)).p (X (φ i)).T (L.chart i (c.symm w)) ((X (φ i)).T + t)) := by
  have hlimφ : Tendsto (fun i => (X (φ i)).tolerance) atTop (𝓝 0) :=
    hlim.comp hφ.tendsto_atTop
  set S : Set N := c.symm '' closure U with hSdef
  have hSc : IsCompact S := hUc.image_of_continuousOn (c.continuousOn_symm.mono hUt)
  obtain ⟨r₀, hr₀, hrad⟩ := L.radius_lower S hSc
  set ρ : ℝ := min (r₀ / 2) (min 1 (-t / 2)) with hρdef
  have hρ : 0 < ρ := lt_min (half_pos hr₀) (lt_min one_pos (by linarith))
  have hρ1 : ρ ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  have hρt : ρ ≤ -t / 2 := (min_le_right _ _).trans (min_le_right _ _)
  have hρr : ρ ≤ r₀ / 2 := min_le_left _ _
  have hsq : ρ ^ 2 ≤ ρ := by nlinarith
  have hρ2 : 0 < ρ ^ 2 := by positivity
  have hρsqt : ρ ^ 2 ≤ -t / 2 := hsq.trans hρt
  set Φ : ∀ i, EuclideanSpace ℝ (Fin d) → (X (φ i)).M := fun i w => L.chart i (c.symm w)
    with hΦ
  have hsm : ∀ᶠ i in atTop, ∀ z ∈ closure U,
      ContMDiffAt (𝓡 d) 𝓘(ℝ, E) ∞ (Φ i) z :=
    L.eventually_chart_contMDiffAt hc hUt hUc
  have hinj : ∀ᶠ i in atTop, InjOn (Φ i) (closure U) := L.eventually_chart_injOn hUt hUc
  have hwin := LimitRow.eventually_window_subset_band hlimφ ht hρsqt
  have hD : ∀ᶠ i in atTop, Icc ((X (φ i)).T + t - ρ ^ 2) ((X (φ i)).T + t + ρ ^ 2) ⊆
      (X (φ i)).D.carrier :=
    hwin.mono fun i hi => (hi.trans Ioo_subset_Icc_self).trans
      (X (φ i)).band_subset_carrier
  have hcurv : ∃ A : ℝ, ∀ᶠ i in atTop, ∀ z ∈ closure U,
      ∀ σ ∈ Icc ((X (φ i)).T + t - ρ ^ 2) ((X (φ i)).T + t + ρ ^ 2),
        Real.sqrt (normSq0S ((X (φ i)).S.base.metric σ) (Φ i z) 4
          ((X (φ i)).S.base.rm04 σ (Φ i z))) ≤ A := by
    refine ⟨(r₀ / 2)⁻¹ ^ 2, ?_⟩
    filter_upwards [hrad, hD] with i hi hiD z hz σ hσ
    have hz' : c.symm z ∈ S := ⟨z, hz, rfl⟩
    have hcr : IsCurvatureRadius (X (φ i)).S (L.chart i (c.symm z)) ((X (φ i)).T + t)
        (r₀ / 2) :=
      isCurvatureRadius_of_lt _ (half_pos hr₀)
        (((ENNReal.ofReal_lt_ofReal_iff hr₀).mpr (half_lt_self hr₀)).trans_le (hi _ hz'))
    have hρsqr : ρ ^ 2 ≤ (r₀ / 2) ^ 2 := pow_le_pow_left₀ hρ.le hρr 2
    have hσ2 : |σ - ((X (φ i)).T + t)| ≤ (r₀ / 2) ^ 2 := by
      rw [abs_le]
      constructor <;> linarith [hσ.1, hσ.2]
    exact hcr.2 σ (hiD hσ) hσ2 _ ((le_of_eq (riemannianEDistOf_self _ _)).trans_lt
      (ENNReal.ofReal_pos.mpr (half_pos hr₀)))
  obtain ⟨hmet, hell⟩ := hshi Y (fun i => X (φ i)) (fun i => (X (φ i)).T + t) ρ d Φ U
    c.target (sliceMetricCoord g c) hd hρ hUo hUc c.open_target hUt hD hsm hinj
    (sliceMetricCoord_contDiffOn g hc) (fun z hz v hv => sliceMetricCoord_pos g hc hz hv)
    (fun p => L.metric_converges c hc _ hUt hUc p) hcurv
  -- the conjugate heat equation on the window
  have hconj : ∀ᶠ i in atTop,
      ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞
        (Function.uncurry fun τ x => (X (φ i)).K (X (φ i)).p (X (φ i)).T x τ)
        (Ioo ((X (φ i)).T + t - ρ ^ 2) ((X (φ i)).T + t + ρ ^ 2) ×ˢ univ) ∧
      ∀ σ ∈ Ioo ((X (φ i)).T + t - ρ ^ 2) ((X (φ i)).T + t + ρ ^ 2), ∀ x,
        HasDerivAt (fun τ => (X (φ i)).K (X (φ i)).p (X (φ i)).T x τ)
          (-sliceLaplacian (X (φ i)).S.base.metric σ
              (fun z => (X (φ i)).K (X (φ i)).p (X (φ i)).T z σ) x +
            metricScalarAt ((X (φ i)).S.base.metric σ) x *
              (X (φ i)).K (X (φ i)).p (X (φ i)).T x σ) σ := by
    filter_upwards [hwin] with i hi
    set Z := X (φ i) with hZ
    have ho := splitting_time_order (T := Z.T) Z.tolerance_mem.1 Z.tolerance_mem.2 one_pos
    have hsub : Ioo (Z.T + t - ρ ^ 2) (Z.T + t + ρ ^ 2) ⊆
        Ico (splittingStart Z.T Z.tolerance 1) Z.T := fun σ hσ =>
      ⟨(hi (Ioo_subset_Icc_self hσ)).1.le, (hi (Ioo_subset_Icc_self hσ)).2.trans ho.2⟩
    refine ⟨(Z.heatKernel.smooth.contMDiffOn_fixed_pole le_rfl Z.p).mono
      (prod_mono hsub subset_rfl), fun σ hσ x => ?_⟩
    have hσ' := hsub hσ
    have hσa : splittingStart Z.T Z.tolerance 1 < σ := (hi (Ioo_subset_Icc_self hσ)).1
    have h := ricci_kernel_adjoint Z.S Z.isSolutionOn Z.start_lt Z.window Z.regularSlab
      Z.locallySmooth Z.heatKernel ⟨Z.start_lt, le_rfl⟩ hσ' Z.p x
    exact h.hasDerivAt (Icc_mem_nhds hσa hσ'.2)
  -- the local `L¹` bound
  have hL1 : ∀ K' ⊆ U, IsCompact K' → ∃ B : ℝ, ∀ᶠ i in atTop, ∀ σ ∈ Ioo (-ρ ^ 2) (ρ ^ 2),
      ∫⁻ x in Φ i '' K', ENNReal.ofReal
          |(X (φ i)).K (X (φ i)).p (X (φ i)).T x ((X (φ i)).T + t + σ)|
        ∂riemannianVolumeMeasure 𝓘(ℝ, E) (X (φ i)).M
          ((X (φ i)).S.base.metric ((X (φ i)).T + t + σ)) ≤ ENNReal.ofReal B := by
    intro K' _ _
    refine ⟨1, ?_⟩
    filter_upwards [hwin] with i hi σ hσ
    set Z := X (φ i) with hZ
    have ho := splitting_time_order (T := Z.T) Z.tolerance_mem.1 Z.tolerance_mem.2 one_pos
    have hτw : Z.T + t + σ ∈ Icc (Z.T + t - ρ ^ 2) (Z.T + t + ρ ^ 2) :=
      ⟨by linarith [hσ.1], by linarith [hσ.2]⟩
    exact Z.kernel_setLIntegral_abs_le ⟨(hi hτw).1.le, (hi hτw).2.trans ho.2⟩ _
  obtain ⟨hev, hbd⟩ := hcore (fun i => (X (φ i)).M) (fun i => (X (φ i)).S.base.metric)
    (fun i => (X (φ i)).T + t) (ρ ^ 2)
    (fun i τ x => (X (φ i)).K (X (φ i)).p (X (φ i)).T x τ) d Φ U hd hUo hρ2
    (hsm.mono fun i hi z hz => (hi z (subset_closure hz)).contMDiffWithinAt)
    (fun K' hK'U _ => hinj.mono fun i hi => hi.mono (hK'U.trans subset_closure))
    hmet hell hconj hL1
  -- the slice `σ = 0`
  have hslice : ∀ i, ContDiffOn ℝ ∞ (fun p : ℝ × EuclideanSpace ℝ (Fin d) =>
      (X (φ i)).K (X (φ i)).p (X (φ i)).T (Φ i p.2) ((X (φ i)).T + t + p.1))
        (Ioo (-ρ ^ 2) (ρ ^ 2) ×ˢ U) → ContDiffOn ℝ ∞ (fun w =>
      (X (φ i)).K (X (φ i)).p (X (φ i)).T (L.chart i (c.symm w)) ((X (φ i)).T + t)) U := by
    intro i hi
    have h := hi.comp (contDiff_const.prodMk contDiff_id).contDiffOn
      (fun w hw => show ((0 : ℝ), w) ∈ Ioo (-ρ ^ 2) (ρ ^ 2) ×ˢ U from
        ⟨⟨by linarith, hρ2⟩, hw⟩)
    refine h.congr fun w _ => ?_
    simp [hΦ]
  refine ⟨hev.mono fun i hi => hslice i hi, fun Q hQ hQU m => ?_⟩
  obtain ⟨C, hC⟩ := hbd ({0} ×ˢ Q) (isCompact_singleton.prod hQ)
    (prod_mono (singleton_subset_iff.mpr ⟨by linarith, hρ2⟩) hQU) m
  refine ⟨C, ?_⟩
  filter_upwards [hev, hC] with i hi1 hi2 z hz
  have heq : (fun w => (X (φ i)).K (X (φ i)).p (X (φ i)).T (L.chart i (c.symm w))
      ((X (φ i)).T + t)) = fun w => (fun p : ℝ × EuclideanSpace ℝ (Fin d) =>
        (X (φ i)).K (X (φ i)).p (X (φ i)).T (Φ i p.2) ((X (φ i)).T + t + p.1)) (0, w) := by
    funext w
    simp [hΦ]
  rw [heq]
  exact (norm_iteratedFDeriv_slice_le hUo hρ2 hi1 (hQU hz) m).trans (hi2 (0, z) ⟨rfl, hz⟩)

/-- **The radial functions read through the charts are uniformly smooth**, over the two
parabolic cores, the Shi-type metric child and the Nash entropy sign. -/
theorem SliceConvergence.radial_chart_uniformlySmooth [T2Space N] [SigmaCompactSpace N]
    {k : ℕ} (hheat : ParabolicInteriorChartBoundStatement.{u} E)
    (hcore : ParabolicInteriorChartBoundConjugateStatement.{u} E)
    (hshi : RicciFlowChartMetricFamilyBoundStatement.{u} E)
    (hN : LimitRowNashNonposStatement.{u} E) {y : ∀ i, Fin k → ℝ → (X i).M → ℝ}
    (hlim : Tendsto (fun i => (X i).tolerance) atTop (𝓝 0))
    (hy : ∀ i, IsStrongSplittingMap (X i).S.base.metric (X i).K (X i).T (X i).tolerance 1
      (X i).p (y i)) (hφ : StrictMono φ) (ht : t < 0)
    (hd : d = Module.finrank ℝ E) (L : SliceConvergence X φ t g)
    {c : OpenPartialHomeomorph N (EuclideanSpace ℝ (Fin d))}
    (hc : c ∈ atlas (EuclideanSpace ℝ (Fin d)) N) {U : Set (EuclideanSpace ℝ (Fin d))}
    (hUo : IsOpen U) (hUc : IsCompact (closure U)) (hUt : closure U ⊆ c.target) :
    EventuallyUniformlySmoothOn U (fun i w =>
      (X (φ i)).radial (y (φ i)) ((X (φ i)).T + t) (L.chart i (c.symm w))) := by
  have hB := strongSplittingSliceCoordinateBound_of_children (k := k) hheat hshi
  have hu := L.kernel_chart_uniformlySmooth hcore hshi hlim hφ ht hd hc hUo hUc hUt
  have hSc : IsCompact (c.symm '' closure U) :=
    hUc.image_of_continuousOn (c.continuousOn_symm.mono hUt)
  obtain ⟨ηd, hηd, c₀, hc₀, hdens⟩ := L.density_lower _ hSc
  have hlow : ∀ᶠ i in atTop, ∀ w ∈ U, c₀ ≤
      (X (φ i)).K (X (φ i)).p (X (φ i)).T (L.chart i (c.symm w)) ((X (φ i)).T + t) := by
    filter_upwards [hdens] with i hi w hw
    have h := hi 0 ⟨by linarith, hηd.le⟩ (c.symm w) ⟨w, subset_closure hw, rfl⟩
    simpa using h
  have hf0 := EventuallySmoothBoundedOn.neg_log hUo ⟨hu.1, hu.2⟩ hc₀ hlow
  have hf : EventuallyUniformlySmoothOn U (fun i w => -Real.log
      ((X (φ i)).K (X (φ i)).p (X (φ i)).T (L.chart i (c.symm w)) ((X (φ i)).T + t))) :=
    ⟨hf0.1, hf0.2⟩
  have hTt : ∀ T : ℝ, T - (T + t) = -t := fun T => by ring
  have hκ := eventuallyUniformlySmoothOn_seq_const U
    (fun i => (Module.finrank ℝ E : ℝ) / 2 *
      Real.log (4 * Real.pi * ((X (φ i)).T - ((X (φ i)).T + t))))
    (A := |(Module.finrank ℝ E : ℝ) / 2 * Real.log (4 * Real.pi * (-t))|)
    (Eventually.of_forall fun i => by simp only [hTt, le_refl])
  have hA := eventuallyUniformlySmoothOn_seq_const U
    (fun i => 4 * ((X (φ i)).T - ((X (φ i)).T + t))) (A := |4 * (-t)|)
    (Eventually.of_forall fun i => by simp only [hTt, le_refl])
  have hW := eventuallyUniformlySmoothOn_seq_const U
    (fun i => pointedNashEntropy (X (φ i)).S.base.metric (X (φ i)).K ((X (φ i)).T - 1)
      (X (φ i)).T (X (φ i)).p) (A := |Y|)
    (Eventually.of_forall fun i => by
      have h1 := (X (φ i)).entropy
      have h2 := hN Y (X (φ i))
      rw [abs_le]
      constructor <;> linarith [neg_abs_le Y, le_abs_self Y])
  have hyj : ∀ j, EventuallyUniformlySmoothOn U (fun i w =>
      y (φ i) j ((X (φ i)).T + t) (L.chart i (c.symm w))) := by
    intro j
    refine ⟨?_, fun Q hQ hQU m =>
      hB Y X y hlim hy φ hφ t ht d N g hd L j c hc Q (hQU.trans (subset_closure.trans hUt))
        hQ m⟩
    filter_upwards [L.eventually_contDiffAt hlim hy hφ ht j hc hUt hUc] with i hi
    exact fun w hw => (hi w (subset_closure hw)).contDiffWithinAt
  have hG := EventuallyUniformlySmoothOn.sub hUo
    (EventuallyUniformlySmoothOn.mul hUo hA (EventuallyUniformlySmoothOn.sub hUo
      (EventuallyUniformlySmoothOn.sub hUo hf hκ) hW))
    (EventuallyUniformlySmoothOn.sum hUo Finset.univ fun j _ =>
      EventuallyUniformlySmoothOn.mul hUo (hyj j) (hyj j))
  refine hG.congr fun i w => ?_
  simp only [LimitRow.radial, kernelPotential, sq]

/-- **`AlmostConeSliceRadialCompactnessStatement`**, over the two parabolic interior cores,
the Shi-type metric child and the sign of the Nash entropy. -/
theorem almostConeSliceRadialCompactness_of_children {k : ℕ}
    (hheat : ParabolicInteriorChartBoundStatement.{u} E)
    (hcore : ParabolicInteriorChartBoundConjugateStatement.{u} E)
    (hshi : RicciFlowChartMetricFamilyBoundStatement.{u} E)
    (hN : LimitRowNashNonposStatement.{u} E) :
    AlmostConeSliceRadialCompactnessStatement.{u} E k := by
  intro Y X y hlim hy φ hφ t ht d N _ _ _ _ _ g hd L ψ hψ yinf _
  have hψt := hψ.tendsto_atTop
  have key : ∀ c ∈ atlas (EuclideanSpace ℝ (Fin d)) N, ∀ S ⊆ c.target, IsCompact S →
      ∃ U : Set (EuclideanSpace ℝ (Fin d)), IsOpen U ∧ S ⊆ U ∧
        EventuallyUniformlySmoothOn U (fun i w =>
          (X (φ i)).radial (y (φ i)) ((X (φ i)).T + t) (L.chart i (c.symm w))) := by
    intro c hc S hSt hS
    obtain ⟨U, hUo, hSU, hUt, hUc⟩ :=
      exists_open_between_and_isCompact_closure hS c.open_target hSt
    exact ⟨U, hUo, hSU, L.radial_chart_uniformlySmooth hheat hcore hshi hN hlim hy hφ ht hd
      hc hUo hUc hUt⟩
  obtain ⟨ψ', hψ', qf, hsm, hconv⟩ := exists_coordinateLimit_of_bounds (ι := Unit)
    (fun _ i x => (X (φ (ψ i))).radial (y (φ (ψ i))) ((X (φ (ψ i))).T + t) (L.chart (ψ i) x))
    (fun _ c hc S hSt hS => by
      obtain ⟨U, hUo, hSU, h⟩ := key c hc S hSt hS
      exact hψt.eventually (h.1.mono fun i hi z hz =>
        (hi z (hSU hz)).contDiffAt (hUo.mem_nhds (hSU hz))))
    (fun _ c hc S hSt hS r => by
      obtain ⟨U, -, hSU, h⟩ := key c hc S hSt hS
      obtain ⟨C, hC⟩ := h.2 S hS hSU r
      exact ⟨C, hψt.eventually hC⟩)
  exact ⟨ψ', hψ', qf (), hsm (), fun c hc => hconv () c hc⟩

/-- **`AlmostConeSliceRadialCompactnessStatement` in positive dimension**, over the two
parabolic interior cores and the Shi-type metric child. -/
theorem almostConeSliceRadialCompactness [NeZero (Module.finrank ℝ E)] {k : ℕ}
    (hheat : ParabolicInteriorChartBoundStatement.{u} E)
    (hcore : ParabolicInteriorChartBoundConjugateStatement.{u} E)
    (hshi : RicciFlowChartMetricFamilyBoundStatement.{u} E) :
    AlmostConeSliceRadialCompactnessStatement.{u} E k :=
  almostConeSliceRadialCompactness_of_children hheat hcore hshi limitRowNashNonpos

end Compactness

/-! ## Single-time smallness of the defects -/

section Small

open RicciFlow.Bamler.Entropy DifferentialGeometry.Geometry.Curvature

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private local instance {Y : ℝ} (X : LimitRow.{u} E Y) : MeasurableSpace X.M := borel _
private local instance {Y : ℝ} (X : LimitRow.{u} E Y) : BorelSpace X.M := ⟨rfl⟩

/-- **The space-time smallness of the two defects** (`Prop_construction_almost_radial`,
`eq_almost_radial_1` and `eq_almost_radial_3`, via
`IsStrongSplittingMap.almostRadial_homogeneous_estimates` at `max εᵢ δᵢ` with `α = 0`): on
every window `[T + t - η, T + t + η]`, `η < -t`, the time integrals of the conjugate
integrals of both defects tend to zero. -/
theorem LimitRow.eventually_defect_window_integral_le [NeZero (Module.finrank ℝ E)] {Y : ℝ}
    {X : ℕ → LimitRow.{u} E Y} {k : ℕ} {y : ∀ i, Fin k → ℝ → (X i).M → ℝ} {δ : ℕ → ℝ}
    (hlim : Tendsto (fun i => (X i).tolerance) atTop (𝓝 0)) (hδ : Tendsto δ atTop (𝓝 0))
    (hy : ∀ i, IsStrongSplittingMap (X i).S.base.metric (X i).K (X i).T (X i).tolerance 1
      (X i).p (y i))
    (hstat : ∀ᶠ i in atTop, IsAlmostStatic (X i).S (X i).K (X i).T (δ i) 1 (X i).p)
    (hself : ∀ᶠ i in atTop, IsAlmostSelfsimilar (X i).S (X i).K (X i).T (δ i) 1 (X i).p)
    {t η : ℝ} (hη : 0 < η) (hηt : η < -t) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in atTop,
      (∫ s in ((X i).T + t - η)..((X i).T + t + η), ∫ x, (X i).radialHessDefect (y i) s x
        ∂conjugateKernelMeasure (X i).S.base.metric (X i).K (X i).T (X i).p s) ≤ ε ∧
      (∫ s in ((X i).T + t - η)..((X i).T + t + η), ∫ x, (X i).radialEnergyDefect (y i) s x
        ∂conjugateKernelMeasure (X i).S.base.metric (X i).K (X i).T (X i).p s) ≤ ε := by
  set e : ℝ := min (min ε (-t - η)) (min (η - t)⁻¹ (1 / 2)) with he
  have hηt' : 0 < η - t := by linarith
  have he0 : 0 < e := lt_min (lt_min hε (by linarith)) (lt_min (inv_pos.mpr hηt') (by norm_num))
  have heε : e ≤ ε := (min_le_left _ _).trans (min_le_left _ _)
  have he1 : e ≤ -t - η := (min_le_left _ _).trans (min_le_right _ _)
  have he2 : e ≤ (η - t)⁻¹ := (min_le_right _ _).trans (min_le_left _ _)
  have he2' : η - t ≤ e⁻¹ := by
    have := inv_anti₀ he0 he2
    rwa [inv_inv] at this
  have hthr := (almostRadialThreshold_spec (Module.finrank ℝ E) Y he0).1
  have hmax : Tendsto (fun i => max (X i).tolerance (δ i)) atTop (𝓝 0) := by
    simpa using hlim.max hδ
  filter_upwards [hstat, hself, hmax.eventually (ge_mem_nhds hthr),
    hmax.eventually (gt_mem_nhds one_pos)] with i hst hss hsm hlt
  have htol := (X i).tolerance_mem
  have hy' := (hy i).mono htol.1 (le_max_left (X i).tolerance (δ i))
  have hst' := hst.mono (le_max_right (X i).tolerance (δ i)) hlt
  have hss' := hss.mono (le_max_right (X i).tolerance (δ i)) hlt
  have ha : splittingStart (X i).T (X i).tolerance 1 ≤
      splittingStart (X i).T (max (X i).tolerance (δ i)) 1 :=
    sub_le_sub_left (mul_le_mul_of_nonneg_right
      (inv_anti₀ htol.1 (le_max_left _ _)) (sq_nonneg 1)) (X i).T
  have hanchor : -Y ≤
      pointedNashEntropy (X i).S.base.metric (X i).K ((X i).T - 1 ^ 2) (X i).T (X i).p := by
    simpa using (X i).entropy
  have hR := hy'.almostRadial_homogeneous_estimates hss' hst' (X i).isSolutionOn (X i).heatKernel
    (X i).locallySmooth ha le_rfl (X i).regularSlab he0 hsm (α := 0) ⟨le_rfl, by positivity⟩ hanchor
  dsimp only at hR
  obtain ⟨-, hHi, -, hEi, -, hHb, -, hEb, -, -⟩ := hR
  have hq : ∀ s, almostRadialPotential (X i).S.base.metric (X i).K (X i).T 1 (X i).p (y i) s =
      (X i).radial (y i) s := fun s => by
    funext x
    simp [almostRadialPotential, LimitRow.radial]
  simp only [hq, zero_mul, Real.exp_zero, mul_one, inv_one, one_pow, one_mul] at hHi hHb hEi hEb
  -- the window lies in the band of `e`
  have hs1 : splittingStart (X i).T e 1 ≤ (X i).T + t - η := by
    simp only [splittingStart, one_pow, mul_one]
    linarith
  have hs2 : (X i).T + t + η ≤ splittingEnd (X i).T e 1 := by
    simp only [splittingEnd, one_pow, mul_one]
    linarith
  have hw : (X i).T + t - η ≤ (X i).T + t + η := by linarith
  refine ⟨?_, ?_⟩
  · have hnn : ∀ s, 0 ≤ ∫ x, (X i).radialHessDefect (y i) s x
        ∂conjugateKernelMeasure (X i).S.base.metric (X i).K (X i).T (X i).p s :=
      fun s => integral_nonneg fun x => normSq0S_nonneg _ _ _ _
    refine (intervalIntegral.integral_mono_interval hs1 hw hs2
      (Eventually.of_forall fun s => hnn s) hHi.intervalIntegrable).trans ?_
    exact hHb.trans heε
  · have hnn : ∀ s, 0 ≤ ∫ x, (X i).radialEnergyDefect (y i) s x
        ∂conjugateKernelMeasure (X i).S.base.metric (X i).K (X i).T (X i).p s :=
      fun s => integral_nonneg fun x => abs_nonneg _
    refine (intervalIntegral.integral_mono_interval hs1 hw hs2
      (Eventually.of_forall fun s => hnn s) hEi.intervalIntegrable).trans ?_
    exact hEb.trans heε

variable (E) in
/-- **Child (from space-time to one slice, for the two radial defects).** Bamler III
(arXiv:2009.03243v2), proof of `Thm_limit_from_almost_cone` (line 5785), where the
identities on one slice follow from the space-time estimates of
`Prop_construction_almost_radial`. Let `D` be the row Hessian defect
`|∇²q - 2(g - Σ dy ⊗ dy)|²` or the row energy defect `||∇q|² - 4q|` of
`CodimTwoAlmostConeSlice.lean`. If on every window `[T + t - η, T + t + η]`, `η < -t`, the
time integrals of the conjugate integrals of `Dᵢ` tend to zero, then for every compact
`K ⊆ N` the conjugate integral of `Dᵢ` at the single time `T + t` over the chart image of
`K` tends to zero.

Why true: on the chart cylinder over a compact neighbourhood of `K` the two-sided
curvature-radius floor, the density floor and the parabolic interior estimates (the two
cores of `ParabolicInteriorChartBound.lean`, the Shi-type metric bounds) bound the
space-time `C³` norms of the kernel density, of the coordinates and of the coordinate
metrics uniformly in `i` (as in `SliceConvergence.kernel_chart_uniformlySmooth` and
`SliceConvergence.radial_chart_uniformlySmooth`, but on the space-time window). The weighted
defect `Dᵢ(s, x) K(p, T; x, s)` is then Lipschitz in `s` on the chart image of `K`, uniformly
in `i`, and the Riemannian volumes `dg_s` and `dg_{T + t}` are comparable there. Averaging
over `|s - (T + t)| ≤ η` bounds the single-time local integral by `C η⁻¹` times the
space-time integral plus `C η`. -/
def AlmostConeSliceDefectTransferStatement (k : ℕ) : Prop :=
  ∀ (Y : ℝ) (X : ℕ → LimitRow.{u} E Y) (y : ∀ i, Fin k → ℝ → (X i).M → ℝ),
    Tendsto (fun i => (X i).tolerance) atTop (𝓝 0) →
    (∀ i, IsStrongSplittingMap (X i).S.base.metric (X i).K (X i).T (X i).tolerance 1
      (X i).p (y i)) →
    ∀ φ : ℕ → ℕ, StrictMono φ → ∀ t : ℝ, t < 0 →
    ∀ (d : ℕ) (N : Type u) [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin d)) N]
      [IsManifold (𝓡 d) ∞ N] [T2Space N] [SigmaCompactSpace N]
      (g : SmoothRiemannianMetric (𝓡 d) N), d = Module.finrank ℝ E →
    ∀ L : SliceConvergence X φ t g, ∀ D : ∀ i, ℝ → (X i).M → ℝ,
      (D = (fun i => (X i).radialHessDefect (y i)) ∨
        D = (fun i => (X i).radialEnergyDefect (y i))) →
      (∀ η : ℝ, 0 < η → η < -t → ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop,
        (∫ s in ((X i).T + t - η)..((X i).T + t + η), ∫ x, D i s x
          ∂conjugateKernelMeasure (X i).S.base.metric (X i).K (X i).T (X i).p s) ≤ ε) →
      ∀ K : Set N, IsCompact K → ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop,
        ∫⁻ x in L.chart i '' K, ENNReal.ofReal (D (φ i) ((X (φ i)).T + t) x)
          ∂conjugateKernelMeasure (X (φ i)).S.base.metric (X (φ i)).K (X (φ i)).T
            (X (φ i)).p ((X (φ i)).T + t) ≤ ENNReal.ofReal ε

/-- **`AlmostConeSliceHessDefectSmallStatement`, over the transfer child.** -/
theorem almostConeSliceHessDefectSmall_of_transfer (k : ℕ)
    (hT : AlmostConeSliceDefectTransferStatement.{u} E k) :
    AlmostConeSliceHessDefectSmallStatement.{u} E k := by
  intro _ Y X y δ hlim hδ hy hstat hself φ hφ t ht d N _ _ _ _ _ g hd L K hK ε hε
  exact hT Y X y hlim hy φ hφ t ht d N g hd L _ (Or.inl rfl)
    (fun η hη hηt ε' hε' => (LimitRow.eventually_defect_window_integral_le hlim hδ hy hstat
      hself hη hηt hε').mono fun _ hi => hi.1) K hK ε hε

/-- **`AlmostConeSliceEnergyDefectSmallStatement`, over the transfer child.** -/
theorem almostConeSliceEnergyDefectSmall_of_transfer (k : ℕ)
    (hT : AlmostConeSliceDefectTransferStatement.{u} E k) :
    AlmostConeSliceEnergyDefectSmallStatement.{u} E k := by
  intro _ Y X y δ hlim hδ hy hstat hself φ hφ t ht d N _ _ _ _ _ g hd L K hK ε hε
  exact hT Y X y hlim hy φ hφ t ht d N g hd L _ (Or.inr rfl)
    (fun η hη hηt ε' hε' => (LimitRow.eventually_defect_window_integral_le hlim hδ hy hstat
      hself hη hηt hε').mono fun _ hi => hi.2) K hK ε hε

end Small

/-! ## The almost-cone slice over the remaining children -/

/-- **`CodimTwoAlmostConeSliceStatement` over the two parabolic interior cores, the
Shi-type metric child and the space-time-to-slice transfer child.** -/
theorem codimTwoAlmostConeSlice_of_cores {E : Type uE} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {n : ℕ}
    (hheat : RicciFlow.Analysis.Heat.ParabolicInterior.ParabolicInteriorChartBoundStatement.{u} E)
    (hcore :
      RicciFlow.Analysis.Heat.ParabolicInterior.ParabolicInteriorChartBoundConjugateStatement.{u}
        E)
    (hshi : RicciFlowChartMetricFamilyBoundStatement.{u} E)
    (hT : AlmostConeSliceDefectTransferStatement.{u} E (codimTwoSplitDim n)) :
    CodimTwoAlmostConeSliceStatement.{u} E n := by
  intro _
  exact codimTwoAlmostConeSlice_of_open_children
    (almostConeSliceRadialCompactness hheat hcore hshi) (almostConeSliceHessDefectChart _)
    (almostConeSliceHessDefectSmall_of_transfer _ hT)
    (almostConeSliceEnergyDefectSmall_of_transfer _ hT)

end RicciFlow.Bamler.Structure
