/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CentredSplitStaticLimitGenSplit
import RicciFlow.Bamler.Structure.CentredForwardCompactnessProof
import RicciFlow.Bamler.Structure.HLimGenForwardWindowCompactness

/-! # Forward compactness in the charts of the limit, dimension `n` (hLim-Gen child AA)

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, lines 7141–7150 (pseudolocality at
line 7147). This file proves `CentredForwardCompactnessStatementGen E n`
(`CentredSplitStaticLimitGenSplit.lean`, child AA of `centredSplitStaticLimitGen_of_coreChildren`)
for every `n`, with no further input. It is the dimension-`n` port of the proved
dimension-four `centredForwardCompactness` (`CentredForwardCompactnessProof.lean`), by the same
direct estimate in place of the paper's subsequence argument:

* **`C⁰` closeness** (`centredForwardGen_C0`). Write `h_i(σ, z, v, w)` for the coordinate
  expression of the row metric at time `sᵢ + σ` through `chart i ∘ c.symm`. On `[0, τ]` the
  uniform `C¹` bound bounds `|∂_σ h_i|`. On `[τ, η]` the Ricci flow equation and
  `|Ric(V, W)| ≤ N |Rm| |V| |W|` (`N = dim E`) bound `|∂_σ h_i|` by `2 N C₀ |Rm|`, and the
  pseudolocality bound with `a = τ δ`, `b = δ` gives `|Rm| ≤ 2δ` there. Integrating from
  `σ = 0`, where the past convergence gives `h_i → h∞`, and since `h∞` does not depend on `σ`,
  `sup |h_i - h∞| → 0` on `[0, η] × K' × B̄ × B̄`.
* **Interpolation** (`eventually_norm_iteratedFDeriv_le_of_convex`, generic). On each convex box
  `[0, η] × B̄(x, ρ) × B̄ × B̄`, `C⁰` convergence and uniform bounds of every derivative give
  convergence of every derivative; finitely many boxes cover `[0, η] × K × B̄ × B̄`.

The only dimension-dependent constant is `2 N` (it was `8` at `N = 4`); the hypothesis
`Module.finrank ℝ E = n` is not used. The edge cases `n = 0, 1, 2` need no separate argument
(at `n = 2`, `k = 0` in the consumer; the chart dimension `n` enters only through the types).

Also: `centredSplitStaticLimitGen_of_asmCore`, hLim-Gen child 1 with child AA discharged.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry Metric
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry
open RicciFlow.Analysis.Calculus
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## The time derivative of the coordinate coefficients in a chart -/

/-- **`|∂_σ h| ≤ 2 N |Rm| |v|_h |w|_h` in a chart, dimension `n`.** At a regular time `t + s`,
the coordinate coefficient `σ ↦ h(σ, x, v, w) = g(t + σ)(d(φ ∘ c⁻¹) v, d(φ ∘ c⁻¹) w)` has a
derivative bounded by the curvature norm at `φ (c⁻¹ x)`. Port of
`rowMetricCoord_hasDerivAt_bound`. -/
theorem rowMetricCoord_hasDerivAt_boundGen {n : ℕ} (X : ClosedUnitRicciSource.{u} E) (t : ℝ)
    {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
    (φ : N → X.data.M) (c : OpenPartialHomeomorph N (EuclideanSpace ℝ (Fin n))) {s : ℝ}
    (hs : t + s ∈ X.domain.regular) (x v w : EuclideanSpace ℝ (Fin n)) :
    ∃ d : ℝ, HasDerivAt (fun σ => rowMetricCoord X.data.S.base.metric t φ c (σ, x, v, w)) d s ∧
      |d| ≤ 2 * (Module.finrank ℝ E : ℝ) *
        RicciFlow.Pseudolocality.curvatureNorm (X.data.S.base.metric (t + s)) (φ (c.symm x)) *
        Real.sqrt (rowMetricCoord X.data.S.base.metric t φ c (s, x, v, v)) *
        Real.sqrt (rowMetricCoord X.data.S.base.metric t φ c (s, x, w, w)) := by
  set V := mfderiv (𝓡 n) 𝓘(ℝ, E) (φ ∘ c.symm) x v
  set W := mfderiv (𝓡 n) 𝓘(ℝ, E) (φ ∘ c.symm) x w
  refine ⟨-2 * ricciTensor (X.data.S.base.metric (t + s)) (φ (c.symm x)) V W, ?_, ?_⟩
  · have h := X.hasDerivAt_inner hs (φ (c.symm x)) V W
    have hl : HasDerivAt (fun σ : ℝ => t + σ) 1 s := (hasDerivAt_id s).const_add t
    exact (h.comp s hl).congr_deriv (mul_one _)
  · have hR := abs_ricciTensor_le_curvatureNorm (X.data.S.base.metric (t + s)) (φ (c.symm x))
      V W
    rw [abs_mul, abs_neg, abs_two]
    calc 2 * |ricciTensor (X.data.S.base.metric (t + s)) (φ (c.symm x)) V W|
        ≤ 2 * ((Module.finrank ℝ E : ℝ) *
          RicciFlow.Pseudolocality.curvatureNorm (X.data.S.base.metric (t + s))
            (φ (c.symm x)) *
          Real.sqrt ((X.data.S.base.metric (t + s)).inner (φ (c.symm x)) V V) *
          Real.sqrt ((X.data.S.base.metric (t + s)).inner (φ (c.symm x)) W W)) := by gcongr
      _ = _ := by
        have e1 : rowMetricCoord X.data.S.base.metric t φ c (s, x, v, v) =
            (X.data.S.base.metric (t + s)).inner (φ (c.symm x)) V V := rfl
        have e2 : rowMetricCoord X.data.S.base.metric t φ c (s, x, w, w) =
            (X.data.S.base.metric (t + s)).inner (φ (c.symm x)) W W := rfl
        rw [e1, e2]
        ring

/-! ## Smoothness of the coordinate expressions -/

/-- Eventually the row coordinate expressions are smooth at every `(σ, z, v, w)` with
`|σ| < 1` and `z` in a compact subset of the chart target (dimension `n`). -/
theorem centredRow_eventually_contDiffAtGen {n : ℕ} {X : ℕ → ClosedUnitRicciSource.{u} E}
    {s : ℕ → ℝ} {Limit : Type u} [TopologicalSpace Limit]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) Limit] [IsManifold (𝓡 n) ∞ Limit]
    {domain : ℕ → Set Limit} {chart : ∀ i, Limit → (X i).data.M}
    (hreg : ∀ i, Icc (s i - 1) (s i + 1) ⊆ (X i).domain.regular)
    (hopen : ∀ i, IsOpen (domain i))
    (hexh : ∀ K : Set Limit, IsCompact K → ∀ᶠ i in atTop, K ⊆ domain i)
    (hsm : ∀ i, ContMDiffOn (𝓡 n) 𝓘(ℝ, E) ∞ (chart i) (domain i))
    {c : OpenPartialHomeomorph Limit (EuclideanSpace ℝ (Fin n))}
    (hc : c ∈ atlas (EuclideanSpace ℝ (Fin n)) Limit) {L : Set (EuclideanSpace ℝ (Fin n))}
    (hLt : L ⊆ c.target) (hL : IsCompact L) :
    ∀ᶠ i in atTop, ∀ y : ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ×
      EuclideanSpace ℝ (Fin n), y.1 ∈ Ioo (-1 : ℝ) 1 → y.2.1 ∈ L →
      ContDiffAt ℝ ∞ (rowMetricCoord (X i).data.S.base.metric (s i) (chart i) c) y := by
  have hcs : ContMDiffOn (𝓡 n) (𝓡 n) ∞ c.symm c.target :=
    contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas hc)
  have hLimg : IsCompact (c.symm '' L) :=
    hL.image_of_continuousOn (c.continuousOn_symm.mono hLt)
  filter_upwards [hexh _ hLimg] with i hi y hy1 hy2
  have hz : y.2.1 ∈ c.target := hLt hy2
  have hd : c.symm y.2.1 ∈ domain i := hi ⟨y.2.1, hy2, rfl⟩
  have hcx : ContMDiffAt (𝓡 n) (𝓡 n) ∞ c.symm y.2.1 :=
    (hcs _ hz).contMDiffAt (c.open_target.mem_nhds hz)
  have hch : ContMDiffAt (𝓡 n) 𝓘(ℝ, E) ∞ (chart i) (c.symm y.2.1) :=
    (hsm i _ hd).contMDiffAt ((hopen i).mem_nhds hd)
  exact ClosedUnitRicciSource.rowMetricCoord_contDiffAt_hlimGen (X i) (hreg i) (chart i) c hy1
    (hch.comp _ hcx)

/-- The coordinate expression of the limit metric is smooth at every `(σ, z, v, w)` with `z` in
the chart target (dimension `n`). -/
theorem limitMetricCoord_contDiffAt_of_mem_targetGen {n : ℕ} {Limit : Type u}
    [TopologicalSpace Limit] [ChartedSpace (EuclideanSpace ℝ (Fin n)) Limit]
    [IsManifold (𝓡 n) ∞ Limit] (metric : SmoothRiemannianMetric (𝓡 n) Limit)
    {c : OpenPartialHomeomorph Limit (EuclideanSpace ℝ (Fin n))}
    (hc : c ∈ atlas (EuclideanSpace ℝ (Fin n)) Limit)
    {y : ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)}
    (hy : y.2.1 ∈ c.target) :
    ContDiffAt ℝ ∞ (limitMetricCoord metric c) y := by
  have hcs : ContMDiffOn (𝓡 n) (𝓡 n) ∞ c.symm c.target :=
    contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas hc)
  have hB₀ : ContDiffOn ℝ ∞ (pullbackMetricCoefficients metric c.symm) c.target :=
    contDiffOn_pullback_metric_coefficients _ c.open_target hcs
  have hB : ContDiffAt ℝ ∞ (pullbackMetricCoefficients metric c.symm) y.2.1 :=
    hB₀.contDiffAt (c.open_target.mem_nhds hy)
  have hpr : ContDiffAt ℝ ∞ (fun q : ℝ × EuclideanSpace ℝ (Fin n) ×
      EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) => q.2.1) y :=
    (contDiff_fst.comp contDiff_snd).contDiffAt
  have hR := ((hB.comp y hpr).clm_apply
    (contDiff_fst.comp (contDiff_snd.comp contDiff_snd)).contDiffAt).clm_apply
    (contDiff_snd.comp (contDiff_snd.comp contDiff_snd)).contDiffAt
  exact hR.congr_of_eventuallyEq (Eventually.of_forall fun q => rfl)

/-! ## `C⁰` closeness on the forward window -/

/-- **`C⁰` closeness to the static limit on `[0, η]`, dimension `n`.** For a compact `L` in the
chart target, with the past convergence at `σ = 0`, the pseudolocality bounds, and uniform `C⁰`
and `C¹` bounds on `[0, θ] × L × B̄ × B̄`, for `η ≤ min θ (1/2)` and every `ε > 0`, eventually
`|h_i - h∞| ≤ ε` on `[0, η] × L × B̄ × B̄`. Port of `centredForward_C0` with the constant
`2 dim E` in place of `8`. -/
theorem centredForwardGen_C0 {n : ℕ} {X : ℕ → ClosedUnitRicciSource.{u} E}
    {s : ℕ → ℝ} {Limit : Type u} [TopologicalSpace Limit]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) Limit] [IsManifold (𝓡 n) ∞ Limit]
    (metric : SmoothRiemannianMetric (𝓡 n) Limit) {domain : ℕ → Set Limit}
    {chart : ∀ i, Limit → (X i).data.M}
    (hreg : ∀ i, Icc (s i - 1) (s i + 1) ⊆ (X i).domain.regular)
    (hopen : ∀ i, IsOpen (domain i))
    (hexh : ∀ K : Set Limit, IsCompact K → ∀ᶠ i in atTop, K ⊆ domain i)
    (hsm : ∀ i, ContMDiffOn (𝓡 n) 𝓘(ℝ, E) ∞ (chart i) (domain i))
    {c : OpenPartialHomeomorph Limit (EuclideanSpace ℝ (Fin n))}
    (hc : c ∈ atlas (EuclideanSpace ℝ (Fin n)) Limit) {L : Set (EuclideanSpace ℝ (Fin n))}
    (hLt : L ⊆ c.target) (hL : IsCompact L) {η₀ : ℝ} (hη₀ : 0 ≤ η₀)
    (hpast : MapCPConvergenceOn
        (Icc (-η₀) 0 ×ˢ (L ×ˢ (Metric.closedBall 0 1 ×ˢ Metric.closedBall 0 1))) 0
        (fun i => rowMetricCoord (X i).data.S.base.metric (s i) (chart i) c)
        (limitMetricCoord metric c))
    (hPL : ∀ a : ℝ, 0 < a → ∀ b : ℝ, 0 < b → b ≤ 1 → ∀ K : Set Limit, IsCompact K →
      ∀ᶠ i in atTop, ∀ x ∈ K, ∀ t ∈ Ioc (0 : ℝ) 1,
        RicciFlow.Pseudolocality.curvatureNorm ((X i).data.S.base.metric (s i + t))
          (chart i x) ≤ a / t + b)
    {θ η : ℝ} (hηθ : η ≤ θ) (hη1 : η ≤ 1 / 2)
    (hbd : ∀ q : ℕ, ∃ C : ℝ, ∀ᶠ i in atTop,
      ∀ v ∈ Icc 0 θ ×ˢ (L ×ˢ (Metric.closedBall 0 1 ×ˢ Metric.closedBall 0 1)),
        ‖iteratedFDeriv ℝ q (rowMetricCoord (X i).data.S.base.metric (s i) (chart i) c) v‖ ≤
          C)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ i in atTop, ∀ y ∈ Icc 0 η ×ˢ (L ×ˢ (Metric.closedBall 0 1 ×ˢ Metric.closedBall 0 1)),
      ‖rowMetricCoord (X i).data.S.base.metric (s i) (chart i) c y -
        limitMetricCoord metric c y‖ ≤ ε := by
  set Nd : ℝ := (Module.finrank ℝ E : ℝ) with hNd
  have hNd0 : 0 ≤ Nd := Nat.cast_nonneg _
  obtain ⟨C0, hC0⟩ := hbd 0
  obtain ⟨C1, hC1⟩ := hbd 1
  set A := max C0 0 with hA
  set D := max C1 0 with hD
  have hA0 : 0 ≤ A := le_max_right _ _
  have hD0 : 0 ≤ D := le_max_right _ _
  set τ := min (1 / 2 : ℝ) (ε / (4 * (D + 1))) with hτ
  have hτ0 : 0 < τ := lt_min (by norm_num) (div_pos hε (by linarith))
  set δ := min (1 : ℝ) (ε / (16 * ((Nd + 1) * (A + 1)))) with hδ
  have hδ0 : 0 < δ := lt_min one_pos (div_pos hε (by positivity))
  have hLimg : IsCompact (c.symm '' L) :=
    hL.image_of_continuousOn (c.continuousOn_symm.mono hLt)
  obtain ⟨k0, hk0⟩ := hpast (ε / 2) (by positivity)
  filter_upwards [eventually_ge_atTop k0, hC0, hC1,
    hPL (τ * δ) (mul_pos hτ0 hδ0) δ hδ0 (min_le_left _ _) _ hLimg,
    centredRow_eventually_contDiffAtGen hreg hopen hexh hsm hc hLt hL]
    with i hi hC0i hC1i hpsi hsmi y hy
  obtain ⟨σ, x, v, w⟩ := y
  obtain ⟨hσ, hx, hv, hw⟩ := hy
  set h := rowMetricCoord (X i).data.S.base.metric (s i) (chart i) c with hh
  -- the past slice
  have hpast0 : |h (0, x, v, w) - limitMetricCoord metric c (0, x, v, w)| ≤ ε / 2 := by
    have := hk0 i hi 0 le_rfl (0, x, v, w) ⟨⟨neg_nonpos.2 hη₀, le_rfl⟩, hx, hv, hw⟩
    unfold mapDerivNorm at this
    rwa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at this
  -- the `C⁰` bound of the coefficients
  have hcoef : ∀ t ∈ Icc (0 : ℝ) η, ∀ u ∈ Metric.closedBall
      (0 : EuclideanSpace ℝ (Fin n)) 1, Real.sqrt (h (t, x, u, u)) ≤ Real.sqrt A := by
    intro t ht u hu
    have := hC0i (t, x, u, u) ⟨⟨ht.1, ht.2.trans hηθ⟩, hx, hu, hu⟩
    rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at this
    exact Real.sqrt_le_sqrt ((le_abs_self _).trans (this.trans (le_max_left _ _)))
  -- the derivative bounds
  have hd : ∀ t ∈ Icc (0 : ℝ) σ, ∃ d : ℝ,
      HasDerivAt (fun t' => h (t', x, v, w)) d t ∧ |d| ≤ D ∧
        (0 + τ ≤ t → |d| ≤ 2 * Nd * (2 * δ) * A) := by
    intro t ht
    have ht' : t ∈ Icc (0 : ℝ) η := ⟨ht.1, ht.2.trans hσ.2⟩
    have htreg : s i + t ∈ (X i).domain.regular :=
      hreg i ⟨by linarith [ht'.1], by linarith [ht'.2]⟩
    obtain ⟨d, hdd, hdb⟩ :=
      rowMetricCoord_hasDerivAt_boundGen (X i) (s i) (chart i) c htreg x v w
    rw [← hh] at hdb hdd
    refine ⟨d, hdd, ?_, fun hτt => ?_⟩
    · -- the `C¹` bound
      have htI : t ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [ht'.1], by linarith [ht'.2]⟩
      have hdiff : DifferentiableAt ℝ h (t, x, v, w) :=
        (hsmi (t, x, v, w) htI hx).differentiableAt (by simp)
      have hline : HasDerivAt (fun r : ℝ => (r, (x, v, w))) ((1 : ℝ),
          (0 : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ×
            EuclideanSpace ℝ (Fin n))) t :=
        (hasDerivAt_id t).prodMk (hasDerivAt_const t (x, v, w))
      have hcomp := hdiff.hasFDerivAt.comp_hasDerivAt t hline
      have he : d = fderiv ℝ h (t, x, v, w) ((1 : ℝ),
          (0 : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ×
            EuclideanSpace ℝ (Fin n))) := hdd.unique hcomp
      have hn : ‖((1 : ℝ), (0 : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ×
          EuclideanSpace ℝ (Fin n)))‖ ≤ 1 := by simp [Prod.norm_def]
      have h1 := hC1i (t, x, v, w) ⟨⟨ht'.1, ht'.2.trans hηθ⟩, hx, hv, hw⟩
      rw [norm_iteratedFDeriv_one] at h1
      rw [he, ← Real.norm_eq_abs]
      calc _ ≤ ‖fderiv ℝ h (t, x, v, w)‖ * ‖((1 : ℝ), (0 : EuclideanSpace ℝ (Fin n) ×
            EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)))‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ ≤ ‖fderiv ℝ h (t, x, v, w)‖ * 1 :=
            mul_le_mul_of_nonneg_left hn (norm_nonneg _)
        _ ≤ D := by rw [mul_one]; exact h1.trans (le_max_left _ _)
    · -- the curvature bound after time `τ`
      have hRm0 : 0 ≤ RicciFlow.Pseudolocality.curvatureNorm
          ((X i).data.S.base.metric (s i + t)) (chart i (c.symm x)) := Real.sqrt_nonneg _
      have hsq : Real.sqrt (h (t, x, v, v)) * Real.sqrt (h (t, x, w, w)) ≤ A := by
        calc _ ≤ Real.sqrt A * Real.sqrt A :=
              mul_le_mul (hcoef t ht' v hv) (hcoef t ht' w hw) (Real.sqrt_nonneg _)
                (Real.sqrt_nonneg _)
          _ = A := Real.mul_self_sqrt hA0
      have hdb' : |d| ≤ 2 * Nd * RicciFlow.Pseudolocality.curvatureNorm
          ((X i).data.S.base.metric (s i + t)) (chart i (c.symm x)) * A := by
        refine hdb.trans ?_
        have e : 2 * Nd * RicciFlow.Pseudolocality.curvatureNorm
            ((X i).data.S.base.metric (s i + t)) (chart i (c.symm x)) *
            Real.sqrt (h (t, x, v, v)) * Real.sqrt (h (t, x, w, w)) =
            2 * Nd * RicciFlow.Pseudolocality.curvatureNorm
            ((X i).data.S.base.metric (s i + t)) (chart i (c.symm x)) *
            (Real.sqrt (h (t, x, v, v)) * Real.sqrt (h (t, x, w, w))) := by ring
        rw [e]
        exact mul_le_mul_of_nonneg_left hsq (mul_nonneg (by positivity) hRm0)
      refine hdb'.trans ?_
      have hτt' : τ ≤ t := by linarith
      have ht1 : t ∈ Ioc (0 : ℝ) 1 := ⟨by linarith, by linarith [ht'.2]⟩
      have hRm := hpsi (c.symm x) ⟨x, hx, rfl⟩ t ht1
      have hτd : τ * δ / t ≤ δ := by
        rw [div_le_iff₀ (by linarith)]
        nlinarith
      have : RicciFlow.Pseudolocality.curvatureNorm
          ((X i).data.S.base.metric (s i + t)) (chart i (c.symm x)) ≤ 2 * δ := by linarith
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left this (by positivity)) hA0
  have hσ0 : (0 : ℝ) ≤ σ := hσ.1
  have hmv : |h (σ, x, v, w) - h (0, x, v, w)| ≤ D * τ + 2 * Nd * (2 * δ) * A * (σ - 0) :=
    abs_sub_le_of_hasDerivAt_split (f := fun t' => h (t', x, v, w)) hτ0.le hσ0
      (by positivity) hd
  -- the arithmetic
  have hτle : τ ≤ ε / (4 * (D + 1)) := min_le_right _ _
  have hδle : δ ≤ ε / (16 * ((Nd + 1) * (A + 1))) := min_le_right _ _
  have h1 : D * τ ≤ ε / 4 := by
    rw [le_div_iff₀ (by positivity)] at hτle
    nlinarith
  have h2 : 2 * Nd * (2 * δ) * A * (σ - 0) ≤ ε / 4 := by
    have hσl : σ ≤ 1 / 2 := hσ.2.trans hη1
    have hNA : Nd * A ≤ (Nd + 1) * (A + 1) := by nlinarith [mul_nonneg hNd0 hA0]
    have hPδ : δ * ((Nd + 1) * (A + 1)) ≤ ε / 16 := by
      rw [le_div_iff₀ (by positivity)] at hδle
      linarith
    have hP0 : 0 ≤ δ * (Nd * A) := mul_nonneg hδ0.le (mul_nonneg hNd0 hA0)
    have hP : δ * (Nd * A) ≤ ε / 16 :=
      (mul_le_mul_of_nonneg_left hNA hδ0.le).trans hPδ
    have e : 2 * Nd * (2 * δ) * A * (σ - 0) = 4 * σ * (δ * (Nd * A)) := by ring
    rw [e]
    nlinarith [mul_le_mul_of_nonneg_right hσl hP0]
  rw [Real.norm_eq_abs]
  have hlim : limitMetricCoord metric c (σ, x, v, w) = limitMetricCoord metric c (0, x, v, w) :=
    rfl
  change |h (σ, x, v, w) - limitMetricCoord metric c (σ, x, v, w)| ≤ ε
  rw [hlim]
  have e : h (σ, x, v, w) - limitMetricCoord metric c (0, x, v, w) =
      (h (σ, x, v, w) - h (0, x, v, w)) +
        (h (0, x, v, w) - limitMetricCoord metric c (0, x, v, w)) := by ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  linarith

/-! ## The child -/

/-- **`CentredForwardCompactnessStatementGen` (hLim-Gen child AA, row 21, lines 7141–7150).**
With `K' = cthickening ρ K ⊆ c.target`, `C⁰` closeness on `[0, η] × K' × B̄ × B̄`
(`centredForwardGen_C0`) and the uniform derivative bounds interpolate to convergence of every
derivative on each convex box `[0, η] × B̄(x, ρ) × B̄ × B̄`, `x ∈ K`
(`eventually_norm_iteratedFDeriv_le_of_convex`); finitely many boxes cover
`[0, η] × K × B̄ × B̄`. Port of `centredForwardCompactness`; holds for every `n`. -/
theorem centredForwardCompactnessGen (n : ℕ) : CentredForwardCompactnessStatementGen.{u} E n := by
  intro _ X s Limit _ _ _ _ _ metric domain chart hreg hopen hexh hsm hpast hPL hbd
    c hc K hKt hK
  obtain ⟨ρ, hρ, hρt⟩ := hK.exists_cthickening_subset_open c.open_target hKt
  set L := cthickening ρ K with hLdef
  have hL : IsCompact L := hK.cthickening
  obtain ⟨θ, hθ, hbdL⟩ := hbd c hc L hρt hL
  obtain ⟨η₀, hη₀, hpL⟩ := hpast c hc L hρt hL
  set η := min θ (1 / 2) with hηdef
  have hη : 0 < η := lt_min hθ (by norm_num)
  have hηθ : η ≤ θ := min_le_left _ _
  have hη1 : η ≤ 1 / 2 := min_le_right _ _
  refine ⟨η, hη, fun q => ?_⟩
  have hrowsm := centredRow_eventually_contDiffAtGen hreg hopen hexh hsm hc hρt hL
  have h0 : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop,
      ∀ y ∈ Icc 0 η ×ˢ (L ×ˢ (Metric.closedBall 0 1 ×ˢ Metric.closedBall 0 1)),
      ‖rowMetricCoord (X i).data.S.base.metric (s i) (chart i) c y -
        limitMetricCoord metric c y‖ ≤ ε := fun ε hε =>
    centredForwardGen_C0 metric hreg hopen hexh hsm hc hρt hL hη₀.le (hpL 0) hPL hηθ hη1
      hbdL ε hε
  -- convergence on each local box
  have hloc : ∀ x ∈ K, ∀ k : ℕ, ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop,
      ∀ y ∈ Icc 0 η ×ˢ (closedBall x ρ ×ˢ (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1
        ×ˢ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)),
      ‖iteratedFDeriv ℝ k (fun y => rowMetricCoord (X i).data.S.base.metric (s i) (chart i) c y
        - limitMetricCoord metric c y) y‖ ≤ ε := by
    intro x hx
    set B := Icc 0 η ×ˢ (closedBall x ρ ×ˢ
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 ×ˢ
        Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)) with hBdef
    have hxL : closedBall x ρ ⊆ L := closedBall_subset_cthickening hx ρ
    have hBL : B ⊆ Icc 0 η ×ˢ (L ×ˢ (Metric.closedBall 0 1 ×ˢ Metric.closedBall 0 1)) :=
      prod_mono subset_rfl (prod_mono hxL subset_rfl)
    have hBθ : B ⊆ Icc 0 θ ×ˢ (L ×ˢ (Metric.closedBall 0 1 ×ˢ Metric.closedBall 0 1)) :=
      prod_mono (Icc_subset_Icc le_rfl hηθ) (prod_mono hxL subset_rfl)
    have hBconv : Convex ℝ B := (convex_Icc _ _).prod ((convex_closedBall _ _).prod
      ((convex_closedBall _ _).prod (convex_closedBall _ _)))
    have hBc : IsCompact B := isCompact_Icc.prod ((isCompact_closedBall _ _).prod
      ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _)))
    have hBb : Bornology.IsBounded B := hBc.isBounded
    set r := min (η / 2) (min ρ 1) with hr
    have hr0 : 0 < r := lt_min (by linarith) (lt_min hρ one_pos)
    have hrη : r ≤ η / 2 := min_le_left _ _
    have hrρ : r ≤ ρ := (min_le_right _ _).trans (min_le_left _ _)
    have hr1 : r ≤ 1 := (min_le_right _ _).trans (min_le_right _ _)
    have hball : ball ((η / 2, x, (0 : EuclideanSpace ℝ (Fin n)),
        (0 : EuclideanSpace ℝ (Fin n))) :
        ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))
        r ⊆ B := by
      rw [← ball_prod_same, ← ball_prod_same, ← ball_prod_same]
      refine prod_mono ?_ (prod_mono ?_ (prod_mono ?_ ?_))
      · rw [Real.ball_eq_Ioo]
        exact Ioo_subset_Icc_self.trans (Icc_subset_Icc (by linarith) (by linarith))
      · exact ball_subset_closedBall.trans (closedBall_subset_closedBall hrρ)
      · exact ball_subset_closedBall.trans (closedBall_subset_closedBall hr1)
      · exact ball_subset_closedBall.trans (closedBall_subset_closedBall hr1)
    have hlimB : ∀ y ∈ B, ContDiffAt ℝ ∞ (limitMetricCoord metric c) y := fun y hy =>
      limitMetricCoord_contDiffAt_of_mem_targetGen metric hc (hρt (hxL hy.2.1))
    have hsmB : ∀ᶠ i in atTop, ∀ y ∈ B, ContDiffAt ℝ ∞
        (fun y => rowMetricCoord (X i).data.S.base.metric (s i) (chart i) c y -
          limitMetricCoord metric c y) y := by
      filter_upwards [hrowsm] with i hi y hy
      exact (hi y ⟨by linarith [hy.1.1], by linarith [hy.1.2]⟩ (hxL hy.2.1)).sub (hlimB y hy)
    have hb : ∀ k : ℕ, ∃ M : ℝ, ∀ᶠ i in atTop, ∀ y ∈ B, ‖iteratedFDeriv ℝ k
        (fun y => rowMetricCoord (X i).data.S.base.metric (s i) (chart i) c y -
          limitMetricCoord metric c y) y‖ ≤ M := by
      intro k
      obtain ⟨C, hC⟩ := hbdL k
      obtain ⟨C', hC'⟩ := hBc.exists_bound_of_continuousOn (f := fun y =>
        iteratedFDeriv ℝ k (limitMetricCoord metric c) y) fun y hy =>
          ((hlimB y hy).continuousAt_iteratedFDeriv (by exact_mod_cast le_top)).continuousWithinAt
      refine ⟨C + C', ?_⟩
      filter_upwards [hC, hsmB] with i hi hsi y hy
      have hh : ContDiffAt ℝ ∞ (rowMetricCoord (X i).data.S.base.metric (s i) (chart i) c) y := by
        have := (hsi y hy).add (hlimB y hy)
        simpa only [sub_add_cancel] using this
      have e := iteratedFDeriv_sub_apply (i := k) (hh.of_le (by exact_mod_cast le_top))
        ((hlimB y hy).of_le (by exact_mod_cast le_top))
      have e' : iteratedFDeriv ℝ k
          (fun y => rowMetricCoord (X i).data.S.base.metric (s i) (chart i) c y -
            limitMetricCoord metric c y) y =
          iteratedFDeriv ℝ k (rowMetricCoord (X i).data.S.base.metric (s i) (chart i) c) y -
          iteratedFDeriv ℝ k (limitMetricCoord metric c) y := e
      rw [e']
      exact (norm_sub_le _ _).trans (add_le_add (hi y (hBθ hy)) (hC' y hy))
    exact eventually_norm_iteratedFDeriv_le_of_convex hBconv hBb hr0 hball hsmB hb
      (fun ε hε => (h0 ε hε).mono fun i hi y hy => hi y (hBL hy))
  -- finitely many boxes
  obtain ⟨T, hTK, hcov⟩ := hK.elim_nhds_subcover (fun x => ball x ρ)
    (fun x _ => ball_mem_nhds x hρ)
  intro ε hε
  have hev : ∀ᶠ i in atTop, ∀ x ∈ T, ∀ k ∈ Finset.range (q + 1),
      ∀ y ∈ Icc 0 η ×ˢ (closedBall x ρ ×ˢ (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1
        ×ˢ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)),
      ‖iteratedFDeriv ℝ k (fun y => rowMetricCoord (X i).data.S.base.metric (s i) (chart i) c y
        - limitMetricCoord metric c y) y‖ ≤ ε := by
    rw [eventually_all_finset]
    intro x hx
    rw [eventually_all_finset]
    intro k _
    exact hloc x (hTK x hx) k ε hε
  obtain ⟨k0, hk0⟩ := eventually_atTop.1 hev
  refine ⟨k0, fun k hk r hr y hy => ?_⟩
  obtain ⟨x, hxT, hyx⟩ : ∃ x ∈ T, y.2.1 ∈ ball x ρ := by
    simpa only [mem_iUnion, exists_prop] using hcov hy.2.1
  exact hk0 k hk x hxT r (Finset.mem_range.2 (by omega)) y
    ⟨hy.1, ball_subset_closedBall hyx, hy.2.2⟩

/-! ## The consumer with child AA discharged -/

/-- **hLim-Gen child 1 over the remaining core children**:
`centredSplitStaticLimitGen_of_coreChildren` with child AA (forward compactness) discharged by
`centredForwardCompactnessGen`. -/
theorem centredSplitStaticLimitGen_of_asmCore {n : ℕ}
    (hAsm : CentredSplitStaticFiberLimitAssemblyStatementGen.{u} E n)
    (hCore : CentredFlatCoreStatementGen.{u} E n)
    (hBlow : CentredBlowDownEntropyStatementGen.{u} E n) :
    CentredSplitStaticLimitStatementGen.{u} E n :=
  centredSplitStaticLimitGen_of_coreChildren hAsm hCore (centredForwardCompactnessGen n) hBlow

end RicciFlow.Bamler.Structure
