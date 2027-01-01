/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.LimitFromStrongSplittingHessian
import RicciFlow.Bamler.Structure.LimitFromStrongSplittingTime
import RicciFlow.Bamler.Structure.LimitFromStrongSplittingGramChart
import DifferentialGeometry.Geometry.Metric.Pullback.Coefficients

/-! # Second-order convergence through the slice charts

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of Theorem
`Thm_limit_from_strong_splitting` (line 5331): the coordinates converge in `C^∞_loc` and
the pulled back metrics converge in `C^∞` in every chart, so the row Hessian norms and the
row Laplacians, read through the slice charts, converge locally uniformly.

We prove `SliceHessianChartConvergenceStatement` (child of
`RicciFlow.Bamler.Structure.LimitFromStrongSplittingHessian`) and
`SliceLaplacianChartConvergenceStatement` (child of
`RicciFlow.Bamler.Structure.LimitFromStrongSplittingTime`) over two pointwise coordinate
formulas:

* `SliceChartHessianFormulaStatement E`: at a point `w` where `Ψ : ℝ^d → M` is smooth and
  the pulled back metric `G = Ψ^* h` is invertible (`d = dim M`), the squared Hessian norm
  of `f` at `Ψ w` is `G^{aa'} G^{bb'} H_ab H_a'b'`, where
  `H_ab = ∂_a∂_b (f ∘ Ψ) - Γ^k_ab ∂_k (f ∘ Ψ)` and `Γ` are the Christoffel symbols of `G`.
* `SliceChartLaplacianFormulaStatement E`: in the same situation `Δ f (Ψ w) = G^{ab} H_ab`.

Both are the classical coordinate formulas through a local diffeomorphism; the library
has them only in the charts of `M` itself.

The proved part (`sliceChart_jet_tendsto`): the coordinate `2`-jet
`(G_ab, ∂_l G_ab, ∂_a Y, ∂_a∂_b Y)` of the rows converges along `atTop ×ˢ 𝓝 w₀` to that of
the limit (from `metric_converges` with `p = 0, 1`, `CoordinateLimit` with `r = 1, 2`, and
the smoothness of the pulled back coefficients), and the formulas are continuous at an
invertible metric matrix (`tendsto_jetHessNormSq`, `tendsto_jetLaplacian`).
-/

set_option autoImplicit false
noncomputable section
open Set Filter Manifold DifferentialGeometry
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.MetricSmoothing
open DifferentialGeometry.CheegerGromovCompactness
open RicciFlow.Analysis.Heat.Evolving
open scoped Manifold ContDiff Topology
universe u uE
namespace RicciFlow.Bamler.Structure

/-! ## Coordinate jets -/

/-- The `a`-th standard basis vector of `ℝ^d`. -/
abbrev basisVec {d : ℕ} (a : Fin d) : EuclideanSpace ℝ (Fin d) :=
  EuclideanSpace.single a 1

/-- A coordinate `2`-jet: the metric matrix `G_ab`, its derivatives `∂_l G_ab` (indexed
`l a b`), and the first and second partial derivatives of a function. -/
abbrev CoordJet (d : ℕ) : Type :=
  Matrix (Fin d) (Fin d) ℝ × (Fin d → Fin d → Fin d → ℝ) × (Fin d → ℝ) × (Fin d → Fin d → ℝ)

/-- The coordinate `2`-jet of a bilinear field `B` and a function `Y` at `w`. -/
def coordJet {d : ℕ}
    (B : EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)
    (Y : EuclideanSpace ℝ (Fin d) → ℝ) (w : EuclideanSpace ℝ (Fin d)) : CoordJet d :=
  (Matrix.of fun a b => B w (basisVec a) (basisVec b),
    fun l a b => fderiv ℝ B w (basisVec l) (basisVec a) (basisVec b),
    fun a => fderiv ℝ Y w (basisVec a),
    fun a b => iteratedFDeriv ℝ 2 Y w ![basisVec a, basisVec b])

/-- The Christoffel symbols `Γ^k_ab = G^{kl} (∂_a G_bl + ∂_b G_al - ∂_l G_ab) / 2`. -/
def jetChristoffel {d : ℕ} (D : CoordJet d) (k a b : Fin d) : ℝ :=
  ∑ l, D.1⁻¹ k l * ((D.2.1 a b l + D.2.1 b a l - D.2.1 l a b) / 2)

/-- The coordinate Hessian `H_ab = ∂_a∂_b Y - Γ^k_ab ∂_k Y`. -/
def jetHess {d : ℕ} (D : CoordJet d) (a b : Fin d) : ℝ :=
  D.2.2.2 a b - ∑ k, D.2.2.1 k * jetChristoffel D k a b

/-- The squared Hessian norm `G^{aa'} G^{bb'} H_ab H_a'b'`. -/
def jetHessNormSq {d : ℕ} (D : CoordJet d) : ℝ :=
  ∑ a, ∑ b, ∑ a', ∑ b', D.1⁻¹ a a' * D.1⁻¹ b b' * jetHess D a b * jetHess D a' b'

/-- The Laplacian `G^{ab} H_ab`. -/
def jetLaplacian {d : ℕ} (D : CoordJet d) : ℝ :=
  ∑ a, ∑ b, D.1⁻¹ a b * jetHess D a b

/-! ## Continuity of the formulas at an invertible metric -/

section JetContinuity

variable {α : Type*} {l : Filter α} {d : ℕ} {D : α → CoordJet d} {D₀ : CoordJet d}

theorem tendsto_jet_inv (hD : Tendsto D l (𝓝 D₀)) (h0 : D₀.1.det ≠ 0) :
    Tendsto (fun x => (D x).1⁻¹) l (𝓝 D₀.1⁻¹) := by
  have hc : ContinuousAt Inv.inv D₀.1 := by
    refine continuousAt_matrix_inv _ ?_
    rw [Ring.inverse_eq_inv']
    exact continuousAt_inv₀ h0
  exact hc.tendsto.comp hD.fst_nhds

theorem tendsto_matrix_entry {M : α → Matrix (Fin d) (Fin d) ℝ} {M₀ : Matrix (Fin d) (Fin d) ℝ}
    (h : Tendsto M l (𝓝 M₀)) (i j : Fin d) : Tendsto (fun x => M x i j) l (𝓝 (M₀ i j)) :=
  ((continuous_id.matrix_elem i j).tendsto M₀).comp h

theorem tendsto_jetHess (hD : Tendsto D l (𝓝 D₀)) (h0 : D₀.1.det ≠ 0) (a b : Fin d) :
    Tendsto (fun x => jetHess (D x) a b) l (𝓝 (jetHess D₀ a b)) := by
  have hi := tendsto_jet_inv hD h0
  have h2 := hD.snd_nhds
  have hdG := h2.fst_nhds
  have hdY := h2.snd_nhds.fst_nhds
  have hd2 := h2.snd_nhds.snd_nhds
  have F : ∀ p q r : Fin d, Tendsto (fun x => (D x).2.1 p q r) l (𝓝 (D₀.2.1 p q r)) :=
    fun p q r => tendsto_pi_nhds.1 (tendsto_pi_nhds.1 (tendsto_pi_nhds.1 hdG p) q) r
  unfold jetHess jetChristoffel
  refine Tendsto.sub (tendsto_pi_nhds.1 (tendsto_pi_nhds.1 hd2 a) b)
    (tendsto_finsetSum _ fun k _ => ?_)
  refine (tendsto_pi_nhds.1 hdY k).mul (tendsto_finsetSum _ fun m _ => ?_)
  exact (tendsto_matrix_entry hi k m).mul ((((F a b m).add (F b a m)).sub (F m a b)).div_const 2)

theorem tendsto_jetHessNormSq (hD : Tendsto D l (𝓝 D₀)) (h0 : D₀.1.det ≠ 0) :
    Tendsto (fun x => jetHessNormSq (D x)) l (𝓝 (jetHessNormSq D₀)) := by
  have hi := tendsto_jet_inv hD h0
  unfold jetHessNormSq
  refine tendsto_finsetSum _ fun a _ => tendsto_finsetSum _ fun b _ =>
    tendsto_finsetSum _ fun a' _ => tendsto_finsetSum _ fun b' _ => ?_
  exact (((tendsto_matrix_entry hi a a').mul (tendsto_matrix_entry hi b b')).mul
    (tendsto_jetHess hD h0 a b)).mul (tendsto_jetHess hD h0 a' b')

theorem tendsto_jetLaplacian (hD : Tendsto D l (𝓝 D₀)) (h0 : D₀.1.det ≠ 0) :
    Tendsto (fun x => jetLaplacian (D x)) l (𝓝 (jetLaplacian D₀)) := by
  have hi := tendsto_jet_inv hD h0
  unfold jetLaplacian
  exact tendsto_finsetSum _ fun a _ => tendsto_finsetSum _ fun b _ =>
    (tendsto_matrix_entry hi a b).mul (tendsto_jetHess hD h0 a b)

end JetContinuity

/-! ## Analysis helpers -/

/-- The derivative of `(w, u, v) ↦ B w u v` in the first slot. -/
theorem fderiv_bilin_eval_fst {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {B : V → V →L[ℝ] V →L[ℝ] ℝ} {w : V} (hB : DifferentiableAt ℝ B w) (u v : V) :
    DifferentiableAt ℝ (fun q : V × V × V => B q.1 q.2.1 q.2.2) (w, u, v) ∧
      ∀ x : V, fderiv ℝ (fun q : V × V × V => B q.1 q.2.1 q.2.2) (w, u, v) (x, 0, 0) =
        fderiv ℝ B w x u v := by
  have h1 : HasFDerivAt (fun q : V × V × V => B q.1)
      ((fderiv ℝ B w).comp (ContinuousLinearMap.fst ℝ V (V × V))) (w, u, v) :=
    hB.hasFDerivAt.comp (w, u, v) hasFDerivAt_fst
  have h3 := (h1.clm_apply hasFDerivAt_snd.fst).clm_apply hasFDerivAt_snd.snd
  refine ⟨h3.differentiableAt, fun x => ?_⟩
  rw [h3.fderiv]
  simp

/-- A positive definite coordinate metric matrix is invertible. -/
theorem coordJet_det_ne_zero {d : ℕ}
    {B : EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ}
    {Y : EuclideanSpace ℝ (Fin d) → ℝ} {w : EuclideanSpace ℝ (Fin d)}
    (hpos : ∀ v : EuclideanSpace ℝ (Fin d), v ≠ 0 → 0 < B w v v) :
    (coordJet B Y w).1.det ≠ 0 := by
  intro h0
  obtain ⟨x, hx0, hx⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
  set u : EuclideanSpace ℝ (Fin d) := ∑ j, x j • basisVec j with hu
  have hrow : ∀ i, ∑ j, B w (basisVec i) (basisVec j) * x j = 0 := fun i => by
    have := congrFun hx i
    simpa [Matrix.mulVec, dotProduct, coordJet] using this
  have hu0 : u ≠ 0 := by
    intro h
    apply hx0
    funext i
    have := congrArg (fun z : EuclideanSpace ℝ (Fin d) => z i) h
    simpa [hu, Finset.sum_apply, Pi.single_apply] using this
  have hBu : B w u u = 0 := by
    simp only [hu, map_sum, map_smul, FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul,
      Pi.smul_apply, smul_eq_mul]
    calc _ = ∑ j, x j * ∑ i, B w (basisVec j) (basisVec i) * x i := by
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
      _ = 0 := by simp [hrow]
  exact (hpos u hu0).ne' hBu

/-- A local version of a property on a compact set, from a neighbourhood version at each
point. -/
theorem eventually_forall_of_local {N : Type*} [TopologicalSpace N] {K : Set N}
    (hK : IsCompact K) {P : ℕ → N → Prop}
    (h : ∀ z ∈ K, ∃ V ∈ 𝓝 z, ∀ᶠ i in atTop, ∀ z' ∈ V, P i z') :
    ∀ᶠ i in atTop, ∀ z ∈ K, P i z := by
  refine hK.induction_on (p := fun S => ∀ᶠ i in atTop, ∀ z ∈ S, P i z) ?_ ?_ ?_ ?_
  · simp
  · intro s t hst ht
    filter_upwards [ht] with i hi z hz using hi z (hst hz)
  · intro s t hs ht
    filter_upwards [hs, ht] with i h1 h2 z hz
    rcases hz with hz | hz
    exacts [h1 z hz, h2 z hz]
  · intro z hz
    obtain ⟨V, hV, hev⟩ := h z hz
    exact ⟨V, nhdsWithin_le_nhds hV, hev⟩

/-- From an eventual property along `atTop ×ˢ 𝓝 (c z₀)` read through `c.symm`, a
neighbourhood of `z₀`. -/
theorem exists_nhds_of_eventually_prod_chart {N H : Type*} [TopologicalSpace N]
    [TopologicalSpace H] (c : OpenPartialHomeomorph N H) {z₀ : N} (hz₀ : z₀ ∈ c.source)
    {Q : ℕ → N → Prop} (h : ∀ᶠ p in atTop ×ˢ 𝓝 (c z₀), Q p.1 (c.symm p.2)) :
    ∃ V ∈ 𝓝 z₀, ∀ᶠ i in atTop, ∀ z ∈ V, Q i z := by
  obtain ⟨pa, hpa, pb, hpb, hall⟩ := eventually_prod_iff.mp h
  refine ⟨c.source ∩ c ⁻¹' {w | pb w}, inter_mem (c.open_source.mem_nhds hz₀)
    ((c.continuousAt hz₀).preimage_mem_nhds hpb), ?_⟩
  filter_upwards [hpa] with i hi z hz
  have h := hall hi hz.2
  rwa [c.left_inv hz.1] at h

/-! ## The coordinate formulas (children) -/

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

variable (E) in
/-- **Child (the Hessian norm through a local diffeomorphism).** Bamler III
(arXiv:2009.03243v2), proof of `Thm_limit_from_strong_splitting` (line 5331 of
`RF-30-arxiv-2.tex`), where the row Hessians are read through the slice charts. Let
`Ψ : ℝ^d → M` be smooth at `w`, `d = dim M`, with invertible pulled back metric matrix
`G_ab = h(dΨ e_a, dΨ e_b)` at `w` (so `dΨ_w` is bijective and `Ψ` is a local
diffeomorphism near `w`), and let `Y = f ∘ Ψ`. Then
`|∇²f|²(Ψ w) = G^{aa'} G^{bb'} H_ab H_a'b'` with `H_ab = ∂_a∂_b Y - Γ^k_ab ∂_k Y` and
`Γ^k_ab = G^{kl} (∂_a G_bl + ∂_b G_al - ∂_l G_ab) / 2`: the Levi-Civita connection is
natural under local isometries, so `Hess f (dΨ u, dΨ v)` is the Hessian of `Y` for the
metric `G`, whose coordinate expression is the classical one. -/
def SliceChartHessianFormulaStatement [NeZero (Module.finrank ℝ E)] : Prop :=
  ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    [T2Space M] [SigmaCompactSpace M] (h : SmoothRiemannianMetric 𝓘(ℝ, E) M) (d : ℕ)
    (Ψ : EuclideanSpace ℝ (Fin d) → M) (f : M → ℝ) (w : EuclideanSpace ℝ (Fin d)),
    d = Module.finrank ℝ E → ContMDiffAt (𝓡 d) 𝓘(ℝ, E) ∞ Ψ w →
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ f →
    (coordJet (pullbackMetricCoefficients h Ψ) (fun v => f (Ψ v)) w).1.det ≠ 0 →
    normSq0S h (Ψ w) 2 (hessTensorAt h f (Ψ w)) =
      jetHessNormSq (coordJet (pullbackMetricCoefficients h Ψ) (fun v => f (Ψ v)) w)

variable (E) in
/-- **Child (the Laplacian through a local diffeomorphism).** Bamler III
(arXiv:2009.03243v2), proof of `Thm_limit_from_strong_splitting` (line 5331 of
`RF-30-arxiv-2.tex`), where `∂_t yⁱ = Δ yⁱ` is read through the slice charts. In the
situation of `SliceChartHessianFormulaStatement`, `Δ f (Ψ w) = G^{ab} H_ab`, the metric
trace of the coordinate Hessian. -/
def SliceChartLaplacianFormulaStatement : Prop :=
  ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    [T2Space M] [SigmaCompactSpace M] (h : SmoothRiemannianMetric 𝓘(ℝ, E) M) (d : ℕ)
    (Ψ : EuclideanSpace ℝ (Fin d) → M) (f : M → ℝ) (w : EuclideanSpace ℝ (Fin d)),
    d = Module.finrank ℝ E → ContMDiffAt (𝓡 d) 𝓘(ℝ, E) ∞ Ψ w →
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ f →
    (coordJet (pullbackMetricCoefficients h Ψ) (fun v => f (Ψ v)) w).1.det ≠ 0 →
    laplacian (LeviCivita h) h f (Ψ w) =
      jetLaplacian (coordJet (pullbackMetricCoefficients h Ψ) (fun v => f (Ψ v)) w)

/-! ## Convergence of the coordinate jets -/

/-- **The coordinate `2`-jets of the rows converge to that of the limit** along
`atTop ×ˢ 𝓝 w₀` in a chart `c` of `N`; the limit jet is continuous at `w₀`; and
eventually the row charts are smooth at the point and the row coordinate is smooth. -/
theorem sliceChart_jet_tendsto {k : ℕ} {Y : ℝ} {X : ℕ → LimitRow.{u} E Y}
    {y : ∀ i, Fin k → ℝ → (X i).M → ℝ}
    (hlim : Tendsto (fun i => (X i).tolerance) atTop (𝓝 0))
    (hy : ∀ i, IsStrongSplittingMap (X i).S.base.metric (X i).K (X i).T (X i).tolerance 1
      (X i).p (y i)) {φ : ℕ → ℕ} (hφ : StrictMono φ) {t : ℝ} (ht : t < 0) {d : ℕ}
    {N : Type u} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin d)) N]
    [IsManifold (𝓡 d) ∞ N] {g : SmoothRiemannianMetric (𝓡 d) N}
    (L : SliceConvergence X φ t g) {ψ : ℕ → ℕ} (hψ : StrictMono ψ) {yinf : Fin k → N → ℝ}
    (hyinf : L.CoordinateLimit y ψ yinf) (a : Fin k)
    {c : OpenPartialHomeomorph N (EuclideanSpace ℝ (Fin d))}
    (hcA : c ∈ atlas (EuclideanSpace ℝ (Fin d)) N) {w₀ : EuclideanSpace ℝ (Fin d)}
    (hw₀ : w₀ ∈ c.target) :
    Tendsto (fun p : ℕ × EuclideanSpace ℝ (Fin d) => coordJet
        (pullbackMetricCoefficients ((X (φ (ψ p.1))).S.base.metric ((X (φ (ψ p.1))).T + t))
          (L.chart (ψ p.1) ∘ c.symm))
        (fun v => y (φ (ψ p.1)) a ((X (φ (ψ p.1))).T + t) ((L.chart (ψ p.1) ∘ c.symm) v)) p.2)
      (atTop ×ˢ 𝓝 w₀)
      (𝓝 (coordJet (pullbackMetricCoefficients g c.symm) (fun v => yinf a (c.symm v)) w₀)) ∧
    ContinuousAt (coordJet (pullbackMetricCoefficients g c.symm) (fun v => yinf a (c.symm v)))
      w₀ ∧
    ∀ᶠ p in atTop ×ˢ 𝓝 w₀, ContMDiffAt (𝓡 d) 𝓘(ℝ, E) ∞ (L.chart (ψ p.1) ∘ c.symm) p.2 ∧
      ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (y (φ (ψ p.1)) a ((X (φ (ψ p.1))).T + t)) := by
  set Bi : ℕ → EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ := fun i =>
    pullbackMetricCoefficients ((X (φ (ψ i))).S.base.metric ((X (φ (ψ i))).T + t))
      (L.chart (ψ i) ∘ c.symm) with hBi
  set Binf := pullbackMetricCoefficients g c.symm with hBinf
  set Yi : ℕ → EuclideanSpace ℝ (Fin d) → ℝ := fun i v =>
    y (φ (ψ i)) a ((X (φ (ψ i))).T + t) ((L.chart (ψ i) ∘ c.symm) v) with hYi
  set Yinf : EuclideanSpace ℝ (Fin d) → ℝ := fun v => yinf a (c.symm v) with hYinf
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
  have hband := (hφ.comp hψ).tendsto_atTop.eventually (LimitRow.eventually_mem_band hlim ht)
  have hrow : ∀ᶠ i in atTop,
      ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (y (φ (ψ i)) a ((X (φ (ψ i))).T + t)) := by
    filter_upwards [hband] with i hi
    exact splitting_component_contMDiff ((hy (φ (ψ i))).smooth a) hi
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
    contMDiffOn_iff_contDiffOn.mp ((hyinf.1 a).comp_contMDiffOn hcs)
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
    obtain ⟨k0, hk0⟩ := hyinf.2 a c hcA K hKc hKt 1 ε hε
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
    obtain ⟨k0, hk0⟩ := hyinf.2 a c hcA K hKc hKt 2 ε hε
    filter_upwards [hYis, eventually_ge_atTop k0] with i hi hik w hw
    have h := hk0 i hik 2 le_rfl w hw
    rw [mapDerivNorm] at h
    change ‖iteratedFDeriv ℝ 2 (Yi i - Yinf) w‖ ≤ ε at h
    rw [iteratedFDeriv_sub_apply ((hi w hw).of_le (by simp))
      ((hYinfs.contDiffAt (c.open_target.mem_nhds (hKt hw))).of_le (by simp))] at h
    rw [Real.dist_eq, ← sub_apply, ← Real.norm_eq_abs]
    refine (ContinuousMultilinearMap.le_opNorm _ _).trans ?_
    simpa [Fin.prod_univ_two] using h
  refine ⟨?_, ?_, ?_⟩
  · unfold coordJet
    refine Tendsto.prodMk_nhds ?_ (Tendsto.prodMk_nhds ?_ (Tendsto.prodMk_nhds ?_ ?_))
    · exact tendsto_pi_nhds.2 fun p => tendsto_pi_nhds.2 fun q => T1 p q
    · exact tendsto_pi_nhds.2 fun l => tendsto_pi_nhds.2 fun p => tendsto_pi_nhds.2 fun q =>
        T2 l p q
    · exact tendsto_pi_nhds.2 T3
    · exact tendsto_pi_nhds.2 fun p => tendsto_pi_nhds.2 fun q => T4 p q
  · unfold coordJet
    refine ContinuousAt.prodMk ?_ (ContinuousAt.prodMk ?_ (ContinuousAt.prodMk ?_ ?_))
    · exact continuousAt_pi.2 fun p => continuousAt_pi.2 fun q => C1 p q
    · exact continuousAt_pi.2 fun l => continuousAt_pi.2 fun p => continuousAt_pi.2 fun q =>
        C2 l p q
    · exact continuousAt_pi.2 C3
    · exact continuousAt_pi.2 fun p => continuousAt_pi.2 fun q => C4 p q
  · filter_upwards [(hKU.and hrow).prod_mk (eventually_mem_set.mpr hKn)] with x hx
    exact ⟨(hUs x.1).contMDiffAt ((hUo x.1).mem_nhds (hx.1.1 hx.2)), hx.1.2⟩

/-! ## The two chart children -/

/-- **Hessian convergence through the charts** (`SliceHessianChartConvergenceStatement`),
over the coordinate formula for the Hessian norm on the rows and on the limit. -/
theorem sliceHessianChartConvergence_of_formula [NeZero (Module.finrank ℝ E)] (k : ℕ)
    (hF : SliceChartHessianFormulaStatement.{u} E)
    (hF₀ : ∀ (d : ℕ) [NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin d)))],
      SliceChartHessianFormulaStatement.{u} (EuclideanSpace ℝ (Fin d))) :
    SliceHessianChartConvergenceStatement.{u} E k := by
  intro Y X y hlim hy φ hφ t ht d _ N _ _ _ _ _ g hd L ψ hψ yinf hyinf a z₀ ε hε
  set c := chartAt (EuclideanSpace ℝ (Fin d)) z₀ with hc
  have hcA : c ∈ atlas (EuclideanSpace ℝ (Fin d)) N := chart_mem_atlas _ z₀
  have hz₀ : z₀ ∈ c.source := mem_chart_source _ z₀
  set w₀ : EuclideanSpace ℝ (Fin d) := c z₀ with hw₀def
  have hw₀ : w₀ ∈ c.target := c.map_source hz₀
  have hw₀' : w₀ ∈ (extChartAt (𝓡 d) z₀).target := mem_extChartAt_target z₀
  have hz : c.symm w₀ = z₀ := c.left_inv hz₀
  obtain ⟨hT, -, hev⟩ := sliceChart_jet_tendsto hlim hy hφ ht L hψ hyinf a hcA hw₀
  have hdet : (coordJet (pullbackMetricCoefficients g c.symm) (fun v => yinf a (c.symm v))
      w₀).1.det ≠ 0 :=
    coordJet_det_ne_zero fun v hv => chartCoeff_pos g z₀ hw₀' hv
  have hlimF := hF₀ d N g d c.symm (yinf a) w₀ finrank_euclideanSpace_fin.symm
    (contMDiffOn_chart_symm.contMDiffAt (c.open_target.mem_nhds hw₀)) (hyinf.1 a) hdet
  rw [hz] at hlimF
  have hTn := tendsto_jetHessNormSq hT hdet
  have hdetev := ((continuous_id.matrix_det.tendsto _).comp hT.fst_nhds).eventually_ne hdet
  refine exists_nhds_of_eventually_prod_chart c hz₀
    (Q := fun i z => |rowHessNormSq (X (φ (ψ i))) (y (φ (ψ i))) t a (L.chart (ψ i) z) -
      normSq0S g z₀ 2 (hessTensorAt g (yinf a) z₀)| ≤ ε) ?_
  filter_upwards [hTn.eventually (Metric.closedBall_mem_nhds _ hε), hdetev, hev]
    with p hp1 hp2 hp3
  have hrowF : rowHessNormSq (X (φ (ψ p.1))) (y (φ (ψ p.1))) t a
      (L.chart (ψ p.1) (c.symm p.2)) = _ :=
    hF (X (φ (ψ p.1))).M _ d (L.chart (ψ p.1) ∘ c.symm)
      (y (φ (ψ p.1)) a ((X (φ (ψ p.1))).T + t)) p.2 hd hp3.1 hp3.2 hp2
  rw [hrowF, hlimF, ← Real.dist_eq]
  exact hp1

/-- **Laplacian convergence through the charts** (`SliceLaplacianChartConvergenceStatement`),
over the coordinate formula for the Laplacian on the rows and on the limit. -/
theorem sliceLaplacianChartConvergence_of_formula (k : ℕ)
    (hF : SliceChartLaplacianFormulaStatement.{u} E)
    (hF₀ : ∀ d : ℕ, SliceChartLaplacianFormulaStatement.{u} (EuclideanSpace ℝ (Fin d))) :
    SliceLaplacianChartConvergenceStatement.{u} E k := by
  intro Y X y hlim hy φ hφ t ht d N _ _ _ _ _ g hd L ψ hψ yinf hyinf a K hK ε hε
  refine eventually_forall_of_local hK fun z₀ _ => ?_
  set c := chartAt (EuclideanSpace ℝ (Fin d)) z₀ with hc
  have hcA : c ∈ atlas (EuclideanSpace ℝ (Fin d)) N := chart_mem_atlas _ z₀
  have hz₀ : z₀ ∈ c.source := mem_chart_source _ z₀
  set w₀ : EuclideanSpace ℝ (Fin d) := c z₀ with hw₀def
  have hw₀ : w₀ ∈ c.target := c.map_source hz₀
  have hw₀' : w₀ ∈ (extChartAt (𝓡 d) z₀).target := mem_extChartAt_target z₀
  obtain ⟨hT, hC, hev⟩ := sliceChart_jet_tendsto hlim hy hφ ht L hψ hyinf a hcA hw₀
  have hdet : (coordJet (pullbackMetricCoefficients g c.symm) (fun v => yinf a (c.symm v))
      w₀).1.det ≠ 0 :=
    coordJet_det_ne_zero fun v hv => chartCoeff_pos g z₀ hw₀' hv
  have hT2 : Tendsto (fun p : ℕ × EuclideanSpace ℝ (Fin d) =>
      coordJet (pullbackMetricCoefficients g c.symm) (fun v => yinf a (c.symm v)) p.2)
      (atTop ×ˢ 𝓝 w₀)
      (𝓝 (coordJet (pullbackMetricCoefficients g c.symm) (fun v => yinf a (c.symm v)) w₀)) :=
    hC.tendsto.comp tendsto_snd
  have h1 := tendsto_jetLaplacian hT hdet
  have h2 := tendsto_jetLaplacian hT2 hdet
  have hdetev := ((continuous_id.matrix_det.tendsto _).comp hT.fst_nhds).eventually_ne hdet
  have hloc : ∀ᶠ p : ℕ × EuclideanSpace ℝ (Fin d) in atTop ×ˢ 𝓝 w₀,
      p.2 ∈ c.target ∧ p.2 ∈ (extChartAt (𝓡 d) z₀).target :=
    tendsto_snd.eventually ((c.open_target.eventually_mem hw₀).and
      ((isOpen_extChartAt_target z₀).eventually_mem hw₀'))
  refine exists_nhds_of_eventually_prod_chart c hz₀
    (Q := fun i z => |sliceLaplacian (X (φ (ψ i))).S.base.metric ((X (φ (ψ i))).T + t)
      (y (φ (ψ i)) a ((X (φ (ψ i))).T + t)) (L.chart (ψ i) z) -
      laplacian (LeviCivita g) g (yinf a) z| ≤ ε) ?_
  filter_upwards [h1.eventually (Metric.closedBall_mem_nhds _ (half_pos hε)),
    h2.eventually (Metric.closedBall_mem_nhds _ (half_pos hε)), hdetev, hev, hloc]
    with p hp1 hp2 hp3 hp4 hp5
  have hrowF : sliceLaplacian (X (φ (ψ p.1))).S.base.metric ((X (φ (ψ p.1))).T + t)
      (y (φ (ψ p.1)) a ((X (φ (ψ p.1))).T + t)) (L.chart (ψ p.1) (c.symm p.2)) = _ :=
    hF (X (φ (ψ p.1))).M _ d (L.chart (ψ p.1) ∘ c.symm)
      (y (φ (ψ p.1)) a ((X (φ (ψ p.1))).T + t)) p.2 hd hp4.1 hp4.2 hp3
  have hlimF := hF₀ d N g d c.symm (yinf a) p.2 finrank_euclideanSpace_fin.symm
    (contMDiffOn_chart_symm.contMDiffAt (c.open_target.mem_nhds hp5.1)) (hyinf.1 a)
    (coordJet_det_ne_zero fun v hv => chartCoeff_pos g z₀ hp5.2 hv)
  rw [hrowF, hlimF]
  rw [Real.dist_eq] at hp1 hp2
  have key : ∀ A C L₀ : ℝ, |A - L₀| ≤ ε / 2 → |C - L₀| ≤ ε / 2 → |A - C| ≤ ε :=
    fun A C L₀ h1 h2 => by
      have := abs_sub_le A L₀ C
      rw [abs_sub_comm L₀ C] at this
      linarith
  exact key _ _ _ hp1 hp2

/-! ## Composites with the row-side Hessian smallness -/

/-- **`∇²y∞ = 0`** over the single-time Hessian smallness of the rows and the two
coordinate Hessian-norm formulas. -/
theorem strongSplittingSliceHessian_of_rowSmall [NeZero (Module.finrank ℝ E)] {k : ℕ}
    (hF : SliceChartHessianFormulaStatement.{u} E)
    (hF₀ : ∀ (d : ℕ) [NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin d)))],
      SliceChartHessianFormulaStatement.{u} (EuclideanSpace ℝ (Fin d)))
    (hS : SliceRowHessianSmallStatement.{u} E k) :
    StrongSplittingSliceHessianStatement.{u} E k :=
  strongSplittingSliceHessian_of_children (sliceHessianChartConvergence_of_formula k hF hF₀) hS

/-- **`∂_t yⁱ → 0` on chart images of compacta** over the single-time Hessian smallness of
the rows and the coordinate formulas for the Hessian norm and the Laplacian. -/
theorem strongSplittingSliceTime_of_rowSmall [NeZero (Module.finrank ℝ E)] {k : ℕ}
    (hFH : SliceChartHessianFormulaStatement.{u} E)
    (hFH₀ : ∀ (d : ℕ) [NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin d)))],
      SliceChartHessianFormulaStatement.{u} (EuclideanSpace ℝ (Fin d)))
    (hFL : SliceChartLaplacianFormulaStatement.{u} E)
    (hFL₀ : ∀ d : ℕ, SliceChartLaplacianFormulaStatement.{u} (EuclideanSpace ℝ (Fin d)))
    (hS : SliceRowHessianSmallStatement.{u} E k) :
    StrongSplittingSliceTimeStatement.{u} E k :=
  strongSplittingSliceTime_of_children (strongSplittingSliceHessian_of_rowSmall hFH hFH₀ hS)
    (sliceLaplacianChartConvergence_of_formula k hFL hFL₀)

end RicciFlow.Bamler.Structure
