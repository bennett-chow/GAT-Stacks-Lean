/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.ConeLimitGenRadialWindow
import RicciFlow.Bamler.Structure.ConeLimitGenRadialCharts
import RicciFlow.Bamler.Structure.ConeLimitRadialWindowBounds
import RicciFlow.Bamler.Structure.ChartCoresAssembly

/-! # The time-window convergence child in dimension `n`, proved

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of
`Thm_limit_from_almost_cone` (Theorem 15.80, lines 5742–5856). The dimension-`n` mirror of
`ConeLimitRadialWindowConvergence` and `ConeLimitRadialWindowBounds`:
`radialWindowConvergenceGen_proved` proves `RadialWindowConvergenceStatementGen` for every
`n` and `k`, through

* `radialWindowConvergenceGen_of_children` (the common Arzelà–Ascoli extraction
  `exists_common_smooth_limits_of_bounds` and the identification at `σ = 0`), over
* `radialWindowPotentialBoundsGen_of_core` and `radialWindowCoordinateBoundsGen_of_core`,
  over Lane A's proved setting-free cores `parabolicInteriorChartBound` and
  `parabolicInteriorChartBoundConjugate`, which take the chart dimension as a parameter.

The setting-free lemmas of the four-dimensional files (extraction, logarithms, time
factors, lower bounds, the row time bookkeeping, kernel mass and the local `L²` bound of
the coordinates) are dimension generic and are reused. The only numerical change is the
kernel floor at `σ = 0`: `u = (4πτ)^{-n/2} e^{-f}` with `τ ∈ [1, 2]` gives
`u ≥ exp(-(sup |f| + 1) - (n/2) log 8π)` in place of the exponent `2 log 8π`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry Metric
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Integral.Measure DifferentialGeometry.CheegerGromovCompactness
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open RicciFlow.Analysis.Calculus.Compactness
open RicciFlow.Analysis.Heat.ParabolicInterior RicciFlow.Analysis.Heat.Evolving.Pseudolocality
open RicciFlow.Bamler.Structure.ChartScalar
open scoped Manifold ContDiff Topology ENNReal BigOperators NNReal Nat
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private local instance (X : ClosedUnitRicciSource.{u} E) : MeasurableSpace X.data.M := borel _
private local instance (X : ClosedUnitRicciSource.{u} E) : BorelSpace X.data.M := ⟨rfl⟩

/-! ## The window sequences and the two analytic children -/

/-- The pulled back conjugate kernel potential `f_i(t_i + σ)` of a static split limit in
dimension `n`, read in a chart `c` of the limit: `(σ, z) ↦ f_i(t_i + σ, φ_i(c⁻¹ z))`. -/
def radialWindowPotentialSeqGen {n k : ℕ} {X : ℕ → ClosedUnitRicciSource.{u} E}
    {y : ∀ i, Fin k → ℝ → (X i).data.M → ℝ} {t : ℕ → ℝ} (L : SplitStaticLimitGen n k X y t)
    (c : OpenPartialHomeomorph L.Limit (EuclideanSpace ℝ (Fin n))) (i : ℕ)
    (p : ℝ × EuclideanSpace ℝ (Fin n)) : ℝ :=
  kernelPotential (X (L.subsequence i)).data.S.base.metric (X (L.subsequence i)).kernel
    (t (L.subsequence i) + p.1) (X (L.subsequence i)).time
    (X (L.subsequence i)).data.basepoint (L.chart i (c.symm p.2))

/-- The pulled back splitting coordinate `y_i(t_i + σ)` read in a chart of the limit. -/
def radialWindowCoordinateSeqGen {n k : ℕ} {X : ℕ → ClosedUnitRicciSource.{u} E}
    {y : ∀ i, Fin k → ℝ → (X i).data.M → ℝ} {t : ℕ → ℝ} (L : SplitStaticLimitGen n k X y t)
    (c : OpenPartialHomeomorph L.Limit (EuclideanSpace ℝ (Fin n))) (a : Fin k) (i : ℕ)
    (p : ℝ × EuclideanSpace ℝ (Fin n)) : ℝ :=
  y (L.subsequence i) a (t (L.subsequence i) + p.1) (L.chart i (c.symm p.2))

/-- **Child (potential estimates).** Around every relatively compact open set `U` of a
chart of a static split limit there is a time window on which the pulled back conjugate
kernel potentials are eventually smooth with uniform bounds for every derivative on every
compact set. (The window lies in the regular kernel slab and the splitting band; the
density `(4πτ)^{-2} e^{-f}` solves the conjugate heat equation with mass one on a
cylinder of converging geometry; the mean value inequality bounds it above, its
positive limit at `σ = 0` and the time derivative bound give a lower bound for small
`η`; parabolic interior estimates bound every derivative.) -/
def RadialWindowPotentialBoundsStatementGen (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (n k : ℕ) : Prop :=
  Module.finrank ℝ E = n → k < n →
  ∀ (A : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E) (δ : ℕ → ℝ)
    (y : ∀ i, Fin k → ℝ → (X i).data.M → ℝ), SplitStaticRows k A X δ y →
  (∀ i, IsAlmostSelfsimilar (X i).data.S (X i).kernel (X i).time (δ i) 1
    (X i).data.basepoint) →
  ∀ t : ℕ → ℝ, (∀ i, (X i).time - t i ∈ Icc (1 : ℝ) 2) →
  ∀ (L : SplitStaticLimitGen n k X y t)
    (c : OpenPartialHomeomorph L.Limit (EuclideanSpace ℝ (Fin n))),
    c ∈ atlas (EuclideanSpace ℝ (Fin n)) L.Limit →
  ∀ U : Set (EuclideanSpace ℝ (Fin n)), IsOpen U → IsCompact (closure U) →
    closure U ⊆ c.target →
  ∃ η : ℝ, 0 < η ∧
    EventuallySmoothBoundedOn (Ioo (-η) η ×ˢ U) (radialWindowPotentialSeqGen L c)

/-- **Child (coordinate estimates).** The same for the splitting coordinates. (The
window lies in the splitting band, where each `y_a` solves the heat equation; the Gram
bound and the conjugate Poincaré inequality bound `∫∫ |∇y|² dν` and `∫∫ y² dν`; the
local lower density bound turns these into local `L²` bounds; parabolic interior
estimates bound every derivative.) -/
def RadialWindowCoordinateBoundsStatementGen (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (n k : ℕ) : Prop :=
  Module.finrank ℝ E = n → k < n →
  ∀ (A : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E) (δ : ℕ → ℝ)
    (y : ∀ i, Fin k → ℝ → (X i).data.M → ℝ), SplitStaticRows k A X δ y →
  (∀ i, IsAlmostSelfsimilar (X i).data.S (X i).kernel (X i).time (δ i) 1
    (X i).data.basepoint) →
  ∀ t : ℕ → ℝ, (∀ i, (X i).time - t i ∈ Icc (1 : ℝ) 2) →
  ∀ (L : SplitStaticLimitGen n k X y t)
    (c : OpenPartialHomeomorph L.Limit (EuclideanSpace ℝ (Fin n))),
    c ∈ atlas (EuclideanSpace ℝ (Fin n)) L.Limit →
  ∀ U : Set (EuclideanSpace ℝ (Fin n)), IsOpen U → IsCompact (closure U) →
    closure U ⊆ c.target →
  ∃ η : ℝ, 0 < η ∧ ∀ a : Fin k,
    EventuallySmoothBoundedOn (Ioo (-η) η ×ˢ U) (radialWindowCoordinateSeqGen L c a)

/-! ## Assembly -/

/-- **Time-window convergence**, closed over the two analytic children. -/
theorem radialWindowConvergenceGen_of_children {n k : ℕ}
    (hP : RadialWindowPotentialBoundsStatementGen.{u} E n k)
    (hY : RadialWindowCoordinateBoundsStatementGen.{u} E n k) :
    RadialWindowConvergenceStatementGen.{u} E n k := by
  intro hdim hk A X δ y hrows hself t hage L c hc K hK hKc
  obtain ⟨U, hUo, hKU, hUc, hUcpt⟩ :=
    exists_open_between_and_isCompact_closure hK c.open_target hKc
  have hUt : U ⊆ c.target := subset_closure.trans hUc
  obtain ⟨η₀, hη₀, hmet⟩ := L.metric_converges c hc (closure U) hUc hUcpt
  obtain ⟨ηf, hηf, hPf⟩ := hP hdim hk A X δ y hrows hself t hage L c hc U hUo hUcpt hUc
  obtain ⟨ηy, hηy, hYy⟩ := hY hdim hk A X δ y hrows hself t hage L c hc U hUo hUcpt hUc
  let η : ℝ := min (min ηf ηy) (min η₀ (1 / 2))
  have hη : 0 < η := lt_min (lt_min hηf hηy) (lt_min hη₀ (by norm_num))
  have hηf' : η ≤ ηf := (min_le_left _ _).trans (min_le_left _ _)
  have hηy' : η ≤ ηy := (min_le_left _ _).trans (min_le_right _ _)
  have hη₀' : η ≤ η₀ := (min_le_right _ _).trans (min_le_left _ _)
  have hηh : η ≤ 1 / 2 := (min_le_right _ _).trans (min_le_right _ _)
  let W : Set (ℝ × EuclideanSpace ℝ (Fin n)) := Ioo (-η) η ×ˢ U
  have hW : IsOpen W := isOpen_Ioo.prod hUo
  have hWsub {η' : ℝ} (h : η ≤ η') : W ⊆ Ioo (-η') η' ×ˢ U :=
    prod_mono (Ioo_subset_Ioo (neg_le_neg h) h) Subset.rfl
  let F : Option (Fin k) → ℕ → ℝ × EuclideanSpace ℝ (Fin n) → ℝ := fun o =>
    o.elim (radialWindowPotentialSeqGen L c) (fun a => radialWindowCoordinateSeqGen L c a)
  have hFb (o : Option (Fin k)) : EventuallySmoothBoundedOn W (F o) := by
    cases o with
    | none => exact hPf.mono (hWsub hηf')
    | some a => exact (hYy a).mono (hWsub hηy')
  obtain ⟨sφ, hssφ, g, hg⟩ := exists_common_smooth_limits_of_bounds hW F
    (fun o => (hFb o).1) (fun o => (hFb o).2)
  have h0W {z : EuclideanSpace ℝ (Fin n)} (hz : z ∈ U) : ((0 : ℝ), z) ∈ W :=
    ⟨⟨neg_lt_zero.mpr hη, hη⟩, hz⟩
  have hidP {z : EuclideanSpace ℝ (Fin n)} (hz : z ∈ U) :
      g none (0, z) = L.potential (c.symm z) := by
    have h1 := tendsto_of_mapCInfConvergenceOnCompacts (hg none).2 (h0W hz)
    have h2 := (tendsto_of_mapCInfConvergenceOnCompacts (L.potential_converges c hc)
      (hUt hz)).comp hssφ.tendsto_atTop
    refine tendsto_nhds_unique h1 ?_
    simpa only [F, Option.elim, radialWindowPotentialSeqGen, add_zero, Function.comp_def]
      using h2
  have hidY (a : Fin k) {z : EuclideanSpace ℝ (Fin n)} (hz : z ∈ U) :
      g (some a) (0, z) = L.coordinate a (c.symm z) := by
    have h1 := tendsto_of_mapCInfConvergenceOnCompacts (hg (some a)).2 (h0W hz)
    have h2 := (tendsto_of_mapCInfConvergenceOnCompacts (L.coordinate_converges a c hc)
      (hUt hz)).comp hssφ.tendsto_atTop
    refine tendsto_nhds_unique h1 ?_
    simpa only [F, Option.elim, radialWindowCoordinateSeqGen, add_zero, Function.comp_def]
      using h2
  let P : ℝ → L.Limit → ℝ := fun σ x => if σ = 0 then L.potential x else g none (σ, c x)
  let Y : Fin k → ℝ → L.Limit → ℝ := fun a σ x =>
    if σ = 0 then L.coordinate a x else g (some a) (σ, c x)
  have heqP : EqOn (fun p : ℝ × EuclideanSpace ℝ (Fin n) => P p.1 (c.symm p.2)) (g none) W := by
    rintro ⟨σ, z⟩ ⟨-, hz⟩
    by_cases h0 : σ = 0
    · subst h0
      simp only [P, ite_true]
      exact (hidP hz).symm
    · simp only [P, h0, ite_false, c.right_inv (hUt hz)]
  have heqY (a : Fin k) : EqOn (fun p : ℝ × EuclideanSpace ℝ (Fin n) => Y a p.1 (c.symm p.2))
      (g (some a)) W := by
    rintro ⟨σ, z⟩ ⟨-, hz⟩
    by_cases h0 : σ = 0
    · subst h0
      simp only [Y, ite_true]
      exact (hidY a hz).symm
    · simp only [Y, h0, ite_false, c.right_inv (hUt hz)]
  refine ⟨{
    subsequence := sφ
    strictMono := hssφ
    width := η
    width_pos := hη
    width_le := hηh
    nbhd := U
    nbhd_open := hUo
    subset_nbhd := hKU
    nbhd_subset := hUt
    potential := P
    coordinate := Y
    potential_zero := by funext x; simp only [P, ite_true]
    coordinate_zero := fun a => by funext x; simp only [Y, ite_true]
    potential_smooth := (hg none).1.congr heqP
    coordinate_smooth := fun a => (hg (some a)).1.congr (heqY a)
    metric_converges := fun K' hK'U _ p => ((hmet p).mono_set (prod_mono
      (Icc_subset_Icc (neg_le_neg hη₀') hη₀') (prod_mono (hK'U.trans subset_closure)
        Subset.rfl))).comp_subseq hssφ
    potential_converges := mapCInfConvergenceOnCompacts_congr_limit hW (hg none).2 heqP
    coordinate_converges := fun a =>
      mapCInfConvergenceOnCompacts_congr_limit hW (hg (some a)).2 (heqY a) }⟩

/-! ## The setting -/

omit [FiniteDimensional ℝ E] in
/-- The chart metric family is bilinear in the two vector slots. -/
theorem chartMetricFamily_smulGen {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ, E) ∞ M] (g : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) M) (s : ℝ)
    (Φ : EuclideanSpace ℝ (Fin n) → M) (σ : ℝ) (z v w : EuclideanSpace ℝ (Fin n)) (a b : ℝ) :
    chartMetricFamily g s Φ (σ, z, a • v, b • w) =
      a * b * chartMetricFamily g s Φ (σ, z, v, w) := by
  have hD (r : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
      mfderiv (𝓡 n) 𝓘(ℝ, E) Φ z (r • x) = r • mfderiv (𝓡 n) 𝓘(ℝ, E) Φ z x :=
    (mfderiv (𝓡 n) 𝓘(ℝ, E) Φ z).map_smul r x
  simp only [chartMetricFamily]
  rw [hD, hD]
  simp [map_smul]
  ring

/-- The pulled back kernel density `u_i(t_i + σ, Φ_i z) = K(x_i, T_i; Φ_i z, t_i + σ)`. -/
def radialWindowKernelSeqGen {n k : ℕ} {X : ℕ → ClosedUnitRicciSource.{u} E}
    {y : ∀ i, Fin k → ℝ → (X i).data.M → ℝ} {t : ℕ → ℝ} (L : SplitStaticLimitGen n k X y t)
    (c : OpenPartialHomeomorph L.Limit (EuclideanSpace ℝ (Fin n))) (i : ℕ)
    (p : ℝ × EuclideanSpace ℝ (Fin n)) : ℝ :=
  (X (L.subsequence i)).kernel (X (L.subsequence i)).data.basepoint (X (L.subsequence i)).time
    (L.chart i (c.symm p.2)) (t (L.subsequence i) + p.1)

section Rows

variable {n k : ℕ} {A : ℝ} {X : ℕ → ClosedUnitRicciSource.{u} E} {δ : ℕ → ℝ}
  {y : ∀ i, Fin k → ℝ → (X i).data.M → ℝ} {t : ℕ → ℝ}

local notation "En" => EuclideanSpace ℝ (Fin n)


/-- **The chart metric hypotheses of the core, directly from the static limit.** On a
window inside the one of `metric_converges` (and of half-width at most `1/2`), the chart
metric family of `Φ_i = chart i ∘ c.symm` is eventually smooth on `(-η, η) × U × ℝⁿ × ℝⁿ`
with eventual bounds for every derivative on compacta (rescaling the vector slots into the
unit balls of `metric_converges`), and eventually uniformly elliptic on compacta of
`(-η, η) × U` (the static limit is positive definite). -/
theorem SplitStaticLimitGen.chartMetric_window [NeZero n] (hrows : SplitStaticRows k A X δ y)
    (hage : ∀ i, (X i).time - t i ∈ Icc (1 : ℝ) 2) (L : SplitStaticLimitGen n k X y t)
    {c : OpenPartialHomeomorph L.Limit En} (hc : c ∈ atlas En L.Limit) {U : Set En}
    (hUo : IsOpen U) (hUc : IsCompact (closure U)) (hUt : closure U ⊆ c.target) :
    ∃ η₀ : ℝ, 0 < η₀ ∧ η₀ ≤ 1 / 2 ∧ ∀ η : ℝ, 0 < η → η ≤ η₀ →
      EventuallyUniformlySmoothOn (Ioo (-η) η ×ˢ (U ×ˢ univ))
        (fun i => chartMetricFamily (X (L.subsequence i)).data.S.base.metric
          (t (L.subsequence i)) (L.chart i ∘ c.symm)) ∧
      ∀ Q, IsCompact Q → Q ⊆ Ioo (-η) η ×ˢ U → ∃ lam : ℝ, 0 < lam ∧ ∀ᶠ i in atTop,
        ∀ p ∈ Q, ∀ v, lam * ‖v‖ ^ 2 ≤ chartMetricFamily
          (X (L.subsequence i)).data.S.base.metric (t (L.subsequence i))
          (L.chart i ∘ c.symm) (p.1, p.2, v, v) := by
  obtain ⟨η₁, hη₁, hconv⟩ := L.metric_converges c hc (closure U) hUt hUc
  refine ⟨min η₁ (1 / 2), lt_min hη₁ (by norm_num), min_le_right _ _, fun η hη hηle => ?_⟩
  have hηη₁ : η ≤ η₁ := hηle.trans (min_le_left _ _)
  have hη2 : η ≤ 1 / 2 := hηle.trans (min_le_right _ _)
  let F : ℕ → ℝ × En × En × En → ℝ := fun i =>
    chartMetricFamily (X (L.subsequence i)).data.S.base.metric (t (L.subsequence i))
      (L.chart i ∘ c.symm)
  let F₀ := limitMetricCoord L.metric c
  let S : Set (ℝ × En × En × En) :=
    Icc (-η₁) η₁ ×ˢ (closure U ×ˢ (closedBall 0 1 ×ˢ closedBall 0 1))
  have hconv' : ∀ p : ℕ, MapCPConvergenceOn S p F F₀ := hconv
  let O : Set (ℝ × En × En × En) := Ioo (-η) η ×ˢ (U ×ˢ univ)
  have hO : IsOpen O := isOpen_Ioo.prod (hUo.prod isOpen_univ)
  have hcs : ContMDiffOn (𝓡 n) (𝓡 n) ∞ c.symm c.target :=
    contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas hc)
  have hFs : ∀ᶠ i in atTop, ContDiffOn ℝ ∞ (F i) O := by
    filter_upwards [L.eventually_chart_comp_symm (E := E) hc hUc hUt] with i hi
    have hψ := hi.2.2.2 U subset_closure hUo
    let n := L.subsequence i
    have hJ := contDiffOn_joint_pullbackMetricCoefficients
      (X n).data.isSolution.smoothMetric isOpen_Ioo (hrows.Ioo_subset_regular hage n) hUo hψ
    have hmap : ContDiffOn ℝ ∞ (fun q : ℝ × En × En × En => (t n + q.1, q.2.1)) O :=
      ((contDiff_const.add contDiff_fst).prodMk (contDiff_fst.comp contDiff_snd)).contDiffOn
    have hm2 : MapsTo (fun q : ℝ × En × En × En => (t n + q.1, q.2.1)) O
        (Ioo (t n - 1) (t n + 1) ×ˢ U) := fun q hq =>
      ⟨⟨by linarith [hq.1.1], by linarith [hq.1.2]⟩, hq.2.1⟩
    have h1 := (hJ.comp hmap hm2).clm_apply
      ((contDiff_fst.comp (contDiff_snd.comp contDiff_snd)).contDiffOn (s := O))
    have h2 := h1.clm_apply
      ((contDiff_snd.comp (contDiff_snd.comp contDiff_snd)).contDiffOn (s := O))
    exact h2.congr fun q _ => rfl
  have hF₀ : ContDiffOn ℝ ∞ F₀ O := by
    have hB₀ := DifferentialGeometry.Geometry.contDiffOn_pullback_metric_coefficients
      L.metric c.open_target hcs
    have hmap : ContDiffOn ℝ ∞ (fun q : ℝ × En × En × En => q.2.1) O :=
      (contDiff_fst.comp contDiff_snd).contDiffOn
    have h1 := (hB₀.comp hmap fun q hq => hUt (subset_closure hq.2.1)).clm_apply
      ((contDiff_fst.comp (contDiff_snd.comp contDiff_snd)).contDiffOn (s := O))
    have h2 := h1.clm_apply
      ((contDiff_snd.comp (contDiff_snd.comp contDiff_snd)).contDiffOn (s := O))
    exact h2.congr fun q _ => rfl
  refine ⟨⟨hFs, fun Q hQ hQO m => ?_⟩, fun Q hQ hQO => ?_⟩
  · -- derivative bounds: rescale the vector slots into the unit balls
    obtain ⟨Cq, hCq⟩ := hQ.exists_bound_of_continuousOn continuous_norm.continuousOn
    let R : ℝ := |Cq| + 1
    have hR1 : 1 ≤ R := le_add_of_nonneg_left (abs_nonneg _)
    have hR : 0 < R := zero_lt_one.trans_le hR1
    let Λ : (ℝ × En × En × En) →L[ℝ] (ℝ × En × En × En) :=
      (ContinuousLinearMap.fst ℝ ℝ (En × En × En)).prod
        (((ContinuousLinearMap.fst ℝ En (En × En)).comp
            (ContinuousLinearMap.snd ℝ ℝ (En × En × En))).prod
          (R⁻¹ • ((ContinuousLinearMap.snd ℝ En (En × En)).comp
            (ContinuousLinearMap.snd ℝ ℝ (En × En × En)))))
    have hΛq (q : ℝ × En × En × En) : Λ q = (q.1, q.2.1, R⁻¹ • q.2.2) := rfl
    have hRinv : R⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hR1
    have hΛ : ‖Λ‖ ≤ 1 := by
      refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun q => ?_
      rw [hΛq, one_mul]
      refine norm_prod_le_iff.mpr ⟨norm_fst_le q, norm_prod_le_iff.mpr
        ⟨(norm_fst_le q.2).trans (norm_snd_le q), ?_⟩⟩
      change ‖R⁻¹ • q.2.2‖ ≤ ‖q‖
      rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hR]
      exact (mul_le_of_le_one_left (norm_nonneg _) hRinv).trans
        ((norm_snd_le q.2).trans (norm_snd_le q))
    have hRR : R * R * (R⁻¹ * R⁻¹) = 1 := by field_simp
    have hhom (i : ℕ) : F i = fun q => (R * R) • F i (Λ q) := by
      funext q
      obtain ⟨σ, z, v, w⟩ := q
      change chartMetricFamily _ _ _ (σ, z, v, w) =
        (R * R) * chartMetricFamily _ _ _ (σ, z, R⁻¹ • v, R⁻¹ • w)
      rw [chartMetricFamily_smulGen, ← mul_assoc, hRR, one_mul]
    have hΛO : ∀ q ∈ O, Λ q ∈ O := fun q hq => ⟨hq.1, hq.2.1, mem_univ _⟩
    have hQ' : IsCompact (Λ '' Q) := hQ.image Λ.continuous
    have hQ'O : Λ '' Q ⊆ O := by
      rintro _ ⟨q, hq, rfl⟩
      exact hΛO q (hQO hq)
    have hQ'S : Λ '' Q ⊆ S := by
      rintro _ ⟨q, hq, rfl⟩
      have hqO := hQO hq
      have hqR : ‖q‖ ≤ R := by
        have h := hCq q hq
        rw [norm_norm] at h
        exact h.trans ((le_abs_self _).trans (le_add_of_nonneg_right zero_le_one))
      have hv : ‖R⁻¹ • q.2.2.1‖ ≤ 1 := by
        rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hR, inv_mul_le_iff₀ hR, mul_one]
        exact (norm_fst_le q.2.2).trans ((norm_snd_le q.2).trans ((norm_snd_le q).trans hqR))
      have hw : ‖R⁻¹ • q.2.2.2‖ ≤ 1 := by
        rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hR, inv_mul_le_iff₀ hR, mul_one]
        exact (norm_snd_le q.2.2).trans ((norm_snd_le q.2).trans ((norm_snd_le q).trans hqR))
      rw [hΛq]
      exact ⟨⟨by linarith [hqO.1.1], by linarith [hqO.1.2]⟩, subset_closure hqO.2.1,
        mem_closedBall_zero_iff.mpr hv, mem_closedBall_zero_iff.mpr hw⟩
    obtain ⟨C, hC⟩ := exists_eventually_norm_iteratedFDeriv_le_of_mapCP hO hQ' hQ'O hFs hF₀
      ((hconv' m).mono_set hQ'S)
    refine ⟨R * R * C, ?_⟩
    filter_upwards [hFs, hC] with i hi hiC q hq
    have hqO := hQO hq
    have hcomp : ContDiffAt ℝ ∞ (fun x => F i (Λ x)) q :=
      ((hi.comp Λ.contDiff.contDiffOn hΛO) q hqO).contDiffAt (hO.mem_nhds hqO)
    have h1 : iteratedFDeriv ℝ m (F i) q =
        (R * R) • iteratedFDeriv ℝ m (fun x => F i (Λ x)) q := by
      conv_lhs => rw [hhom i]
      exact iteratedFDeriv_const_smul_apply' (f := fun x => F i (Λ x))
        (hcomp.of_le (by exact_mod_cast le_top))
    have h2 := norm_iteratedFDeriv_comp_clm_le hO hi Λ hΛ (hΛO q hqO) m
    have h3 := hiC (Λ q) ⟨q, hq, rfl⟩
    change ‖iteratedFDeriv ℝ m (F i) q‖ ≤ R * R * C
    rw [h1, norm_smul, Real.norm_eq_abs, abs_of_pos (mul_pos hR hR)]
    exact mul_le_mul_of_nonneg_left (h2.trans h3) (mul_pos hR hR).le
  · -- ellipticity: the limit is positive definite, and `C⁰` convergence on unit vectors
    let Z := Prod.snd '' Q
    have hZ : IsCompact Z := hQ.image continuous_snd
    have hZU : Z ⊆ U := by
      rintro _ ⟨p, hp, rfl⟩
      exact (hQO hp).2
    let P' : Set (En × En) := Z ×ˢ sphere (0 : En) 1
    have hP' : IsCompact P' := hZ.prod (isCompact_sphere 0 1)
    let f : En × En → ℝ := fun q => sliceMetricCoord L.metric c (q.1, q.2, q.2)
    have hfc : ContinuousOn f P' :=
      (sliceMetricCoord_contDiffOn L.metric hc).continuousOn.comp
        (continuous_fst.prodMk (continuous_snd.prodMk continuous_snd)).continuousOn
        fun q hq => ⟨hUt (subset_closure (hZU hq.1)), mem_univ _⟩
    have hfpos : ∀ q ∈ P', 0 < f q := fun q hq => by
      have h1 : ‖q.2‖ = 1 := mem_sphere_zero_iff_norm.mp hq.2
      exact sliceMetricCoord_pos L.metric hc (hUt (subset_closure (hZU hq.1)))
        (norm_ne_zero_iff.mp (by rw [h1]; exact one_ne_zero))
    obtain ⟨m₀, hm₀, hm₀le⟩ := hP'.exists_forall_le' hfc hfpos
    refine ⟨m₀ / 2, half_pos hm₀, ?_⟩
    obtain ⟨k0, hk0⟩ := hconv' 0 (m₀ / 2) (half_pos hm₀)
    filter_upwards [eventually_ge_atTop k0] with i hi p hp v
    have hpO := hQO hp
    have hunit : ∀ w : En, ‖w‖ = 1 → m₀ / 2 ≤ chartMetricFamily
        (X (L.subsequence i)).data.S.base.metric (t (L.subsequence i))
        (L.chart i ∘ c.symm) (p.1, p.2, w, w) := by
      intro w hw
      have hmem : (p.1, p.2, w, w) ∈ S :=
        ⟨⟨by linarith [hpO.1.1], by linarith [hpO.1.2]⟩, subset_closure hpO.2,
          mem_closedBall_zero_iff.mpr hw.le, mem_closedBall_zero_iff.mpr hw.le⟩
      have hd := hk0 i hi 0 le_rfl _ hmem
      rw [mapDerivNorm, norm_iteratedFDeriv_zero, Real.norm_eq_abs] at hd
      have hf0 : m₀ ≤ F₀ (p.1, p.2, w, w) :=
        hm₀le (p.2, w) ⟨⟨p, hp, rfl⟩, mem_sphere_zero_iff_norm.mpr hw⟩
      have h3 := neg_abs_le (F i (p.1, p.2, w, w) - F₀ (p.1, p.2, w, w))
      change m₀ / 2 ≤ F i (p.1, p.2, w, w)
      linarith
    by_cases hv : v = 0
    · subst hv
      have h0 := chartMetricFamily_smulGen (X (L.subsequence i)).data.S.base.metric
        (t (L.subsequence i)) (L.chart i ∘ c.symm) p.1 p.2 0 0 0 0
      rw [smul_zero, zero_mul, zero_mul] at h0
      rw [h0, norm_zero]
      norm_num
    · have hn : 0 < ‖v‖ := norm_pos_iff.mpr hv
      have hu : ‖‖v‖⁻¹ • v‖ = 1 := by
        rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne']
      have h1 := hunit _ hu
      rw [chartMetricFamily_smulGen] at h1
      calc m₀ / 2 * ‖v‖ ^ 2
          ≤ ‖v‖⁻¹ * ‖v‖⁻¹ * chartMetricFamily (X (L.subsequence i)).data.S.base.metric
              (t (L.subsequence i)) (L.chart i ∘ c.symm) (p.1, p.2, v, v) * ‖v‖ ^ 2 := by
            gcongr
        _ = _ := by field_simp

/-- **The kernel density on a window, with a floor.** From the conjugate core: on a window
around the slice the pulled back kernel densities are eventually smooth with bounds for
every derivative on compacta of `(-η, η) × U`, and eventually bounded below by a positive
constant on `[-η, η] × closure U`. -/
theorem SplitStaticLimitGen.kernel_window_floor [NeZero n]
    (hcore : ParabolicInteriorChartBoundConjugateStatement.{u} E)
    (hdim : Module.finrank ℝ E = n) (hrows : SplitStaticRows k A X δ y)
    (hage : ∀ i, (X i).time - t i ∈ Icc (1 : ℝ) 2) (L : SplitStaticLimitGen n k X y t)
    {c : OpenPartialHomeomorph L.Limit En} (hc : c ∈ atlas En L.Limit) {U : Set En}
    (hUc : IsCompact (closure U)) (hUt : closure U ⊆ c.target) :
    ∃ η c₀ : ℝ, 0 < η ∧ η ≤ 1 / 2 ∧ 0 < c₀ ∧
      EventuallySmoothBoundedOn (Ioo (-η) η ×ˢ U) (radialWindowKernelSeqGen L c) ∧
      ∀ᶠ i in atTop, ∀ σ ∈ Icc (-η) η, ∀ z ∈ closure U,
        c₀ ≤ radialWindowKernelSeqGen L c i (σ, z) := by
  obtain ⟨U₁, hU₁o, hUU₁, hU₁t, hU₁c⟩ :=
    exists_open_between_and_isCompact_closure hUc c.open_target hUt
  obtain ⟨η₁, hη₁, hη₁h, hmet⟩ := L.chartMetric_window hrows hage hc hU₁o hU₁c hU₁t
  obtain ⟨hsm, hell⟩ := hmet η₁ hη₁ le_rfl
  have hchart := L.eventually_chart_comp_symm (E := E) hc hU₁c hU₁t
  have hu := hcore (fun i => (X (L.subsequence i)).data.M)
    (fun i => (X (L.subsequence i)).data.S.base.metric) (fun i => t (L.subsequence i)) η₁
    (fun i τ x => (X (L.subsequence i)).kernel (X (L.subsequence i)).data.basepoint
      (X (L.subsequence i)).time x τ) n (fun i => L.chart i ∘ c.symm) U₁ hdim.symm hU₁o hη₁
    (hchart.mono fun i hi => hi.2.2.2 U₁ subset_closure hU₁o)
    (fun K hKU hK => (L.eventually_chart_comp_symm (E := E) hc hK
      (hKU.trans (subset_closure.trans hU₁t))).mono fun i hi => hi.2.1)
    hsm hell
    (Eventually.of_forall fun i => hrows.kernel_conjugate_window hage (L.subsequence i) hη₁h)
    (fun K _ _ => ⟨1, Eventually.of_forall fun i σ hσ => by
      obtain ⟨h1, -, -, h4, h5⟩ := hrows.time_bounds hage (L.subsequence i)
      exact kernel_setLIntegral_abs_le _ ⟨by linarith [hσ.1], by linarith [hσ.2]⟩ _⟩)
  have hu' : EventuallySmoothBoundedOn (Ioo (-η₁) η₁ ×ˢ U₁) (radialWindowKernelSeqGen L c) :=
    ⟨hu.1, hu.2⟩
  -- the floor at `σ = 0`, from the `C⁰` convergence of the potentials
  have hpc : ContinuousOn (fun z => L.potential (c.symm z)) (closure U) :=
    L.potential_smooth.continuous.comp_continuousOn (c.continuousOn_symm.mono hUt)
  obtain ⟨Mf, hMf⟩ := hUc.exists_bound_of_continuousOn hpc
  have hunif := tendstoUniformlyOn_of_cPConvergence
    (L.potential_converges c hc (closure U) hUc hUt 0)
  have hev := Metric.tendstoUniformlyOn_iff.mp hunif 1 one_pos
  let c₁ : ℝ := Real.exp (-(Mf + 1) - (n : ℝ) / 2 * Real.log (8 * Real.pi))
  have hc₁ : 0 < c₁ := Real.exp_pos _
  have h0 : ∀ᶠ i in atTop, ∀ z ∈ closure U, c₁ ≤ radialWindowKernelSeqGen L c i (0, z) := by
    filter_upwards [hev] with i hi z hz
    have hd := hi z hz
    have hb := hMf z hz
    simp only [Real.norm_eq_abs] at hb
    simp only [Real.dist_eq, kernelPotential, hdim] at hd
    obtain ⟨h1, -, -, h4, h5⟩ := hrows.time_bounds hage (L.subsequence i)
    have hKpos : 0 < (X (L.subsequence i)).kernel (X (L.subsequence i)).data.basepoint
        (X (L.subsequence i)).time (L.chart i (c.symm z)) (t (L.subsequence i)) :=
      (X (L.subsequence i)).isKernel.positive _ _ (by linarith) (by linarith) le_rfl _ _
    have hpi := Real.pi_pos
    have hlog : Real.log (4 * Real.pi * ((X (L.subsequence i)).time - t (L.subsequence i))) ≤
        Real.log (8 * Real.pi) :=
      Real.log_le_log (mul_pos (by positivity) (by linarith)) (by nlinarith)
    have hlog' := mul_le_mul_of_nonneg_left hlog (show (0 : ℝ) ≤ (n : ℝ) / 2 by positivity)
    have hlb : -(Mf + 1) - (n : ℝ) / 2 * Real.log (8 * Real.pi) ≤
        Real.log ((X (L.subsequence i)).kernel (X (L.subsequence i)).data.basepoint
          (X (L.subsequence i)).time (L.chart i (c.symm z)) (t (L.subsequence i))) := by
      linarith [(abs_lt.mp hd).1, le_abs_self (L.potential (c.symm z))]
    change c₁ ≤ (X (L.subsequence i)).kernel (X (L.subsequence i)).data.basepoint
      (X (L.subsequence i)).time (L.chart i (c.symm z)) (t (L.subsequence i) + 0)
    rw [add_zero, ← Real.exp_log hKpos]
    exact Real.exp_le_exp.mpr hlb
  obtain ⟨η₂, hη₂, hη₂₁, hfloor⟩ :=
    exists_eventually_half_le_of_slice hU₁o hη₁ hu' hUc hUU₁ hc₁ h0
  exact ⟨η₂, c₁ / 2, hη₂, by linarith, half_pos hc₁,
    hu'.mono (prod_mono (Ioo_subset_Ioo (neg_le_neg hη₂₁.le) hη₂₁.le)
      (subset_closure.trans hUU₁)), hfloor⟩

end Rows

/-! ## The two children -/

/-- **`RadialWindowPotentialBoundsStatement`, over the conjugate core.** The potential is
`f_i = -log u_i - 2 log(4π(T_i - t_i - σ))`; the kernel density `u_i` is bounded in every
`C^m` and below on a window (`SplitStaticLimitGen.kernel_window_floor`), and the time factor
is smooth and bounded since `T_i - t_i ∈ [1, 2]`. -/
theorem radialWindowPotentialBoundsGen_of_core {n k : ℕ}
    (hcore : ParabolicInteriorChartBoundConjugateStatement.{u} E) :
    RadialWindowPotentialBoundsStatementGen.{u} E n k := by
  intro hdim hk A X δ y hrows _ t hage L c hc U hUo hUc hUt
  have _ : NeZero n := ⟨by omega⟩
  obtain ⟨η, c₀, hη, hηh, hc₀, hu, hlow⟩ :=
    L.kernel_window_floor hcore hdim hrows hage hc hUc hUt
  refine ⟨η, hη, ?_⟩
  have hW : IsOpen (Ioo (-η) η ×ˢ U) := isOpen_Ioo.prod hUo
  have hlow' : ∀ᶠ i in atTop, ∀ p ∈ Ioo (-η) η ×ˢ U, c₀ ≤ radialWindowKernelSeqGen L c i p :=
    hlow.mono fun i hi p hp => hi p.1 (Ioo_subset_Icc_self hp.1) p.2 (subset_closure hp.2)
  have hH : ContDiffOn ℝ ∞
      (fun r : ℝ => (Module.finrank ℝ E : ℝ) / 2 * Real.log (4 * Real.pi * r)) (Ioi 0) :=
    contDiffOn_const.mul ((contDiffOn_const.mul contDiffOn_id).log fun r hr =>
      (mul_pos (by positivity) hr).ne')
  have htime := eventuallySmoothBoundedOn_time_comp (U := U) hH
    (a := fun i => (X (L.subsequence i)).time - t (L.subsequence i)) (fun i => hage _) hηh
  have hres := (hu.neg_log hW hc₀ hlow').sub hW htime
  have heq : radialWindowPotentialSeqGen L c = fun i p =>
      -Real.log (radialWindowKernelSeqGen L c i p) - (Module.finrank ℝ E : ℝ) / 2 *
        Real.log (4 * Real.pi * ((X (L.subsequence i)).time - t (L.subsequence i) - p.1)) := by
    funext i p
    simp only [radialWindowPotentialSeqGen, kernelPotential, radialWindowKernelSeqGen,
      sub_add_eq_sub_sub]
  rw [heq]
  exact hres

/-- **`RadialWindowCoordinateBoundsStatement`, over the heat core.** The coordinates solve
the heat equation inside the splitting band; their local `L²` norms are bounded at every time
of the window by Prop 12.21's second moment and the kernel density floor of
`SplitStaticLimitGen.kernel_window_floor`, which is where the conjugate core enters. -/
theorem radialWindowCoordinateBoundsGen_of_core {n k : ℕ}
    (hcore : ParabolicInteriorChartBoundStatement.{u} E)
    (hconj : ParabolicInteriorChartBoundConjugateStatement.{u} E) :
    RadialWindowCoordinateBoundsStatementGen.{u} E n k := by
  intro hdim hk A X δ y hrows _ t hage L c hc U hUo hUc hUt
  have _ : NeZero n := ⟨by omega⟩
  obtain ⟨ηd, c₀, hηd, -, hc₀, -, hlow⟩ :=
    L.kernel_window_floor hconj hdim hrows hage hc hUc hUt
  obtain ⟨η₀, hη₀, hη₀h, hmet⟩ := L.chartMetric_window hrows hage hc hUo hUc hUt
  let η := min ηd η₀
  have hη : 0 < η := lt_min hηd hη₀
  have hηd' : η ≤ ηd := min_le_left _ _
  have hη₀' : η ≤ η₀ := min_le_right _ _
  have hηh : η ≤ 1 / 2 := hη₀'.trans hη₀h
  obtain ⟨hsm, hell⟩ := hmet η hη hη₀'
  have hchart := L.eventually_chart_comp_symm (E := E) hc hUc hUt
  have hδ : ∀ᶠ i in atTop, δ (L.subsequence i) ≤ 1 / 18 :=
    (hrows.tolerance_tendsto.comp L.strictMono.tendsto_atTop).eventually
      (ge_mem_nhds (by norm_num))
  refine ⟨η, hη, fun a => ?_⟩
  have hres := hcore (fun i => (X (L.subsequence i)).data.M)
    (fun i => (X (L.subsequence i)).data.S.base.metric) (fun i => t (L.subsequence i)) η
    (fun i => y (L.subsequence i) a) n (fun i => L.chart i ∘ c.symm) U hdim.symm hUo hη
    (hchart.mono fun i hi => hi.2.2.2 U subset_closure hUo)
    (fun K hKU hK => (L.eventually_chart_comp_symm (E := E) hc hK
      (hKU.trans (subset_closure.trans hUt))).mono fun i hi => hi.2.1)
    hsm hell
    (Eventually.of_forall fun i => hrows.coordinate_heat_window hage (L.subsequence i) a hηh)
    (fun K hKU hK => ⟨c₀⁻¹ * 12, by
      filter_upwards [hlow, hδ, hchart] with i hi hiδ hic σ hσ
      obtain ⟨-, -, -, h4, h5⟩ := hrows.time_bounds hage (L.subsequence i)
      have hcont : ContinuousOn (L.chart i ∘ c.symm) K :=
        (hic.2.2.2 U subset_closure hUo).continuousOn.mono hKU
      have hA : MeasurableSet ((L.chart i ∘ c.symm) '' K) :=
        (hK.image_of_continuousOn hcont).isClosed.measurableSet
      exact hrows.setLIntegral_sq_le hage (L.subsequence i) a hiδ
        ⟨by linarith [hσ.1], by linarith [hσ.2]⟩ hA hc₀ (by
          rintro _ ⟨z, hz, rfl⟩
          exact hi σ ⟨by linarith [hσ.1], by linarith [hσ.2]⟩ z (subset_closure (hKU hz)))⟩)
  exact ⟨hres.1, hres.2⟩

/-- **The time-window convergence child in dimension `n`, proved.** -/
theorem radialWindowConvergenceGen_proved {n k : ℕ} :
    RadialWindowConvergenceStatementGen.{u} E n k :=
  radialWindowConvergenceGen_of_children
    (radialWindowPotentialBoundsGen_of_core (parabolicInteriorChartBoundConjugate (E := E)))
    (radialWindowCoordinateBoundsGen_of_core (parabolicInteriorChartBound (E := E))
      (parabolicInteriorChartBoundConjugate (E := E)))

end RicciFlow.Bamler.Structure
