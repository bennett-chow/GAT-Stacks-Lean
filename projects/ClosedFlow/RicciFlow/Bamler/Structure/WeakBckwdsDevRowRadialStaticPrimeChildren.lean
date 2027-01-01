/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.WeakBckwdsDevRowRadialRadiusFloorPrime
import RicciFlow.Bamler.Structure.ConeLimitStaticPropagation

/-! # (St′) over two children: the end scalar mean and the gap kernel comparison

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`: the staticity input of the Claim
`eq_tdrrm_q_bound` (l.5812) and of `Cl_eps_static` (l.5900), by
`Prop_inheriting_bounds` (l.2586, with `α₁ = 0`), Cauchy–Schwarz and `Prop_improved_L2`
(l.2176).

**The criterion (proved here).** For the conjugate kernel `ν` based at `(x, t₁)`,
`d/dt ∫ R dν_t = 2 ∫ |Ric|² dν_t`. So the scalar means increase in time, and the Ricci
energy over the band `[t₁ - η⁻¹r², t₁ - ηr²]` is half the increase of the scalar mean across
it. A pointwise floor `R ≥ -η r⁻²` on the band and the bound `r² ∫ R dν_{t₁ - ηr²} ≤ η` at the
end of the band therefore give scale-normalized `(η, r)`-staticity at `(x, t₁)`
(`isScaleNormalizedAlmostStatic_of_end_scalar`). This is the pole-scalar criterion
`isScaleNormalizedAlmostStatic_of_pole_scalar` with the end of the band in place of `t₁`.

**The children.**

* `WeakBckwdsDevRowRadialEndScalarStatement` (Sc): at band points the end scalar mean is small,
  `r² ∫ R dν_{x, Tⱼ+s; Tⱼ+s-ηr²} ≤ η`, eventually.
* `SourceGapWeightedComparisonStatement` (K): the kernel layer. On a closed source, the conjugate
  kernel of a point `(x, t₁)` with `T - t₁ ≤ 4` and `W₁(ν_{p,T;w}, ν_{x,t₁;w}) ≤ B` at all
  earlier `w` is dominated, at every time gap in `[λ, Λ]`, by `C e^{α f_{p,T}} ν_{p,T}`.
  `C` depends only on `(n, Y, B, λ, Λ, α)`. (Sc) is proved over (K) in
  `WeakBckwdsDevRowRadialStaticPrimeProof.lean`.

**Proved here.** `weakBckwdsDevRowRadialStatic_of_endScalar` (the unprimed (St) over (Sc)) and
`weakBckwdsDevRowRadialStatic'_of_children` (St′ over (Sc)). The floor comes from the pole
staticity, `R ≥ -εⱼ` on `[Tⱼ - εⱼ⁻¹, Tⱼ - εⱼ]`.

No regularity of the limit, `hCharts`, Prop 17.3, `Unif`, Nash transfer, `ℛ = ℛ*`, `hBoot`,
worldline persistence, `SurvivalFloorExit*`, endpoint floor or mass statement is a binder.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open RicciFlow.Geometry
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure

section Criterion

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [I.Boundaryless]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- **The end-scalar criterion.** A pointwise scalar floor `-ε r⁻²` on the band and the bound
`r² ∫ R dν ≤ ε` at the end `T - ε r²` of the band give scale-normalized almost staticity at
`(p, T)` and radius `r`. -/
theorem isScaleNormalizedAlmostStatic_of_end_scalar
    {J : RealTimeInterval} (S : SolutionOn (I := I) (M := M) J) (hS : IsSolutionOn S)
    {a b T ε r : ℝ} {K : KernelFunction M}
    (hK : IsEvolvingHeatKernel S.base.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.base.metric a b)
    (hflow : Ioo a T ⊆ J.regular)
    (has : a ≤ splittingStart T ε r) (hTb : T ≤ b)
    (hcarrier : Icc (splittingStart T ε r) T ⊆ J.carrier)
    (hε : ε ∈ Ioo (0 : ℝ) 1) (hr : 0 < r) (p : M)
    (hlower : ∀ t ∈ Icc (splittingStart T ε r) (splittingEnd T ε r), ∀ x,
      -ε * r⁻¹ ^ 2 ≤ metricScalarAt (S.base.metric t) x)
    (hend : r ^ 2 * (∫ x, metricScalarAt (S.base.metric (splittingEnd T ε r)) x
      ∂conjugateKernelMeasure S.base.metric K T p (splittingEnd T ε r)) ≤ ε) :
    IsScaleNormalizedAlmostStatic S K T ε r p := by
  let u := splittingStart T ε r
  let v := splittingEnd T ε r
  let F := fun t => ∫ x, metricScalarAt (S.base.metric t) x
    ∂conjugateKernelMeasure S.base.metric K T p t
  obtain ⟨huv, hvT⟩ := splitting_time_order (T := T) hε.1 hε.2 hr
  have hband : Icc u v ⊆ J.carrier := (Icc_subset_Icc le_rfl hvT.le).trans hcarrier
  have hFu : -ε * r⁻¹ ^ 2 ≤ F u := by
    let := hK.isProbabilityMeasure_conjugate has (huv.trans hvT).le hTb p
    have hi : Integrable (fun x => metricScalarAt (S.base.metric u) x)
        (conjugateKernelMeasure S.base.metric K T p u) :=
      (metricScalar_smooth (S.base.metric u)).continuous.integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hh := integral_mono (integrable_const (-ε * r⁻¹ ^ 2)) hi
      (hlower u ⟨le_rfl, huv.le⟩)
    simpa only [integral_const, Measure.real, measure_univ, ENNReal.toReal_one, one_smul]
      using hh
  have hmono (t : ℝ) (ht : u ≤ t) (htv : t ≤ v) : F t ≤ F v :=
    integral_conjugate_scalar_mono S hS hflow hg hK (has.trans ht) htv hvT.le hTb
      ((Icc_subset_Icc ht le_rfl).trans hband) p
  have heq := (integral_conjugate_ricciSq_integrable_and_eq S hS hflow hg hK
    has huv.le hvT.le hTb hband p).2
  have hr2 : 0 < r ^ 2 := pow_pos hr 2
  have hinv : r ^ 2 * r⁻¹ ^ 2 = 1 := by
    rw [← mul_pow, mul_inv_cancel₀ hr.ne', one_pow]
  have hFv : r ^ 2 * F v ≤ ε := hend
  have henergy : r ^ 2 * (∫ t in u..v, ∫ x,
      normSq0S (S.base.metric t) x 2 (metricRicciAt (S.base.metric t) x)
        ∂conjugateKernelMeasure S.base.metric K T p t) ≤ ε := by
    have h2 : 2 * (∫ t in u..v, ∫ x,
        normSq0S (S.base.metric t) x 2 (metricRicciAt (S.base.metric t) x)
          ∂conjugateKernelMeasure S.base.metric K T p t) ≤ F v + ε * r⁻¹ ^ 2 := by
      change _ = F v - F u at heq
      linarith only [heq, hFu]
    have h3 := mul_le_mul_of_nonneg_left h2 hr2.le
    have h4 : r ^ 2 * (ε * r⁻¹ ^ 2) = ε := by rw [mul_left_comm, hinv, mul_one]
    rw [mul_add, h4] at h3
    linarith only [h3, hFv]
  refine ⟨hε.1, hε.2, hr, hcarrier, ?_, ?_, hlower⟩
  · rw [staticRicciEnergy_eq_ofReal_integral S hS hK hg hflow has hTb hband
      hε.1 hε.2 hr p]
    exact ENNReal.ofReal_le_ofReal henergy
  · intro t ht
    have hh' := mul_le_mul_of_nonneg_left (hmono t ht.1 ht.2) hr2.le
    exact hh'.trans hFv

end Criterion

attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## The children -/

variable (E) in
/-- **Child (Sc): the end scalar mean at band points is small** (Bamler III, l.5812 and
`Cl_eps_static`, l.5900; `Prop_inheriting_bounds`, l.2586, and `Prop_improved_L2`, l.2176).
For rows satisfying (i)–(v), `q₀ > 0`, `G`, `t₂ < 0`, every `η ∈ (0, 1)` and `r ∈ (0, 1]`,
eventually in `j`, every band point `(x, Tⱼ + s)` has
`r² ∫ R dν_{x, Tⱼ+s; Tⱼ+s-ηr²} ≤ η`.

*Why true (route).* Put `t₁ = Tⱼ + s`, `v = t₁ - ηr²`, `w = t₁ - ηr²/2`. The scalar mean `F`
of `ν_{x,t₁}` is nondecreasing, so `(w - v) F(v) ≤ ∫_v^w F`. Pointwise
`R ≤ |R| ≤ √n |Ric| ≤ n |Ric|²/(2θ) + θ/2`. By (K) at gaps in `[ηr²/2, ηr²]`, with the
transport bound `B` of band points (`wassersteinOne_le_of_band`, proved) and the pole entropy
(selfsimilarity), `∫ |Ric|² dν_{x,t₁;t} ≤ C ∫ |Ric|² e^{α f₀} dν_{pⱼ,Tⱼ;t}`. Since
`Tⱼ - t ≥ ηr²/2`, the right side is `≤ 4C(ηr²)⁻² ∫ (Tⱼ - t)² |Ric|² e^{αf₀} dν_{pⱼ,Tⱼ;t}`, whose
time integral over the pole band tends to `0` with `εⱼ`
(`IsAlmostSelfsimilar.weighted_static_ricci_sq_time_integrable_and_le`, the use of
`Prop_improved_L2`). Choose `θ = ηr⁻²/2`.

*Size.* About 300 lines over (K). Proved:
`weakBckwdsDevRowRadialEndScalar` (`WeakBckwdsDevRowRadialStaticPrimeProof.lean`).

*Refute verdict.* Survives. On static flat rows `R ≡ 0`. A row with a curvature bump of fixed
size near a band point is not `εⱼ`-static at the pole with weight on `P*`, by (K). The bound is
only at the end of the band, at scale `r ≤ 1`, with `η` fixed before `j → ∞`. -/
def WeakBckwdsDevRowRadialEndScalarStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], ∀ n : ℕ, Module.finrank ℝ E = n → 2 ≤ n →
  ∀ (Y : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E) (D ε : ℕ → ℝ)
    (y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ)
    (U : ℕ → Set (EuclideanSpace ℝ (Fin n)))
    (ψ : ∀ i, EuclideanSpace ℝ (Fin n) → (X i).data.M)
    (h : WeakBckwdsRowHyps n Y X D ε y U ψ),
  ∀ t : ℕ → ℝ, ∀ L : SplitConeLimitGen n (n - 2) 1 X y t,
  ∀ ξ : ℕ → ℕ, ∀ hξ : StrictMono ξ, ∀ hD : ∀ j, 1 < D (L.subsequence (ξ j)),
  ∀ q₀ G t₂ : ℝ, 0 < q₀ → t₂ < 0 →
  ∀ η ∈ Ioo (0 : ℝ) 1, ∀ r ∈ Ioc (0 : ℝ) 1, ∀ᶠ j in atTop,
    ∀ (x : (weakBckwdsDevSlabRows h L hξ hD j).M) (s : ℝ),
      WeakBckwdsDevRowBand h L hξ hD q₀ G t₂ j x s →
      r ^ 2 * (∫ x', metricScalarAt ((X (L.subsequence (ξ j))).data.S.base.metric
          (splittingEnd ((X (L.subsequence (ξ j))).time + s) η r)) x'
        ∂conjugateKernelMeasure (X (L.subsequence (ξ j))).data.S.base.metric
          (X (L.subsequence (ξ j))).kernel ((X (L.subsequence (ξ j))).time + s) x
          (splittingEnd ((X (L.subsequence (ξ j))).time + s) η r)) ≤ η

variable (E) in
/-- **Child (K): the conjugate-kernel comparison over a full gap range** (Bamler III,
`Prop_inheriting_bounds`, l.2586, at `α₁ = 0`; Bamler I, the weighted kernel comparison).
For `Y`, `B`, `0 < λ ≤ Λ` and `α ∈ (0, 1)` there is `C > 0` such that on every closed source
`X` with regular kernel slab, for a point `(x, t₁)` with `t₁ ≤ T ≤ t₁ + 4`, kernel slab
reaching `t₁ - Λ`, scalar floor `R ≥ -1` and pole entropy `𝒩_{p,T}(T - s) ≥ -Y` at the times
`s ∈ [t₁ - Λ, t₁ - λ]`, and `W₁(ν_{p,T;w}, ν_{x,t₁;w}) ≤ B` at every earlier slab time `w`:
for every `s ∈ [t₁ - Λ, t₁ - λ]`, `ν_{x,t₁;s} ≤ C e^{α f_{p,T}(·, s)} ν_{p,T;s}`.

*Why true (route).* `weighted_kernel_measure_comparison_bound` with `α₁ = 0 < α₀ = α`, the
first kernel at `(p, T)`, the second at `(x, t₁)`, and the intermediate time
`r' = t₁ - L₁(t₁ - s)/(1 + L₁)`, with `L₁ > 0` the threshold of its smallness condition. Then
`t₁ - r' = L₁(r' - s)`, `T - r' ≤ (4 + Λ)(1 + L₁)λ⁻¹ (r' - s)`,
`W₁ ≤ B ≤ B √((1 + L₁)/λ) √(r' - s)` and `R(s) ≥ -1 ≥ -Λ/(r' - s)`. The existing near
misses: the retained-pole version is limited to gaps `≤ 1/10`, and the long-band version
needs selfsimilarity at the dominated base.

*Size.* About 100 lines. Proved: `sourceGapWeightedComparison`
(`WeakBckwdsDevRowRadialStaticPrimeKernelProof.lean`).

*Refute verdict.* Survives. On static flat `ℝⁿ` (flat tori) both kernels are Gaussians with
centres at distance `≤ B`, and the ratio `ν_x / (e^{αf₀} ν₀)` is
`≤ C exp(-(|y - x|² - (1 - α)|y - p|²)/4τ)` up to normalization, bounded since `α > 0` and
`τ ≥ λ`. `λ > 0` is needed (`ν_{x,t₁;s} → δ_x`), and so is `α > 0` (unweighted domination fails
in the tails). -/
def SourceGapWeightedComparisonStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], ∀ (Y B lam Lam α : ℝ), 0 < lam → lam ≤ Lam →
  α ∈ Ioo (0 : ℝ) 1 → ∃ C : ℝ, 0 < C ∧
  ∀ (X : ClosedUnitRicciSource.{u} E) (x : X.data.M) (t₁ : ℝ),
    Icc X.kernelStart X.time ⊆ X.domain.regular →
    X.kernelStart ≤ t₁ - Lam → ∀ ht₁T : t₁ ≤ X.time, X.time ≤ t₁ + 4 →
    (∀ s ∈ Icc (t₁ - Lam) (t₁ - lam), ∀ z,
      (-1 : ℝ) ≤ metricScalarAt (X.data.S.base.metric s) z) →
    (∀ s ∈ Icc (t₁ - Lam) (t₁ - lam),
      -Y ≤ pointedNashEntropy X.data.S.base.metric X.kernel s X.time X.data.basepoint) →
    (∀ (w : ℝ) (hw : X.kernelStart ≤ w) (hwt : w ≤ t₁),
      (riemannianWassersteinOne (X.data.S.base.metric w)
        (conjugateKernelProbability X.data.S.base.metric X.kernel X.isKernel hw
          (hwt.trans ht₁T) le_rfl X.data.basepoint)
        (conjugateKernelProbability X.data.S.base.metric X.kernel X.isKernel hw hwt
          ht₁T x)).toReal ≤ B) →
    ∀ s ∈ Icc (t₁ - Lam) (t₁ - lam),
      conjugateKernelMeasure X.data.S.base.metric X.kernel t₁ x s ≤
        ENNReal.ofReal C • (conjugateKernelMeasure X.data.S.base.metric X.kernel X.time
          X.data.basepoint s).withDensity (fun y => ENNReal.ofReal (Real.exp (α *
            kernelPotential X.data.S.base.metric X.kernel s X.time X.data.basepoint y)))

/-! ## The assembly -/

/-- **(St) over (Sc).** On late rows (`Dⱼ ≥ 4 + η⁻¹`, `εⱼ ≤ min(η, -t₂, (4 + η⁻¹)⁻¹)`) the band
`[t₁ - η⁻¹r², t₁ - ηr²]` of a band point `(x, t₁)` lies in the pole band
`[Tⱼ - εⱼ⁻¹, Tⱼ - εⱼ]`, where `R ≥ -εⱼ ≥ -ηr⁻²`. The end-scalar criterion then applies. -/
theorem weakBckwdsDevRowRadialStatic_of_endScalar
    (hsc : WeakBckwdsDevRowRadialEndScalarStatement.{u} E) :
    WeakBckwdsDevRowRadialStaticStatement.{u} E := by
  intro _ n hn hn2 Y X D ε y U ψ h t L ξ hξ hD q₀ G t₂ hq₀ ht₂ η hη r hr
  have hσ : Tendsto (fun j => L.subsequence (ξ j)) atTop atTop :=
    (L.strictMono.comp hξ).tendsto_atTop
  have hηinv : 0 < η⁻¹ := inv_pos.2 hη.1
  have hc : (0 : ℝ) < min (min η (-t₂)) (4 + η⁻¹)⁻¹ :=
    lt_min (lt_min hη.1 (by linarith)) (inv_pos.2 (by linarith))
  filter_upwards [hsc n hn hn2 Y X D ε y U ψ h t L ξ hξ hD q₀ G t₂ hq₀ ht₂ η hη r hr,
    (h.window_tendsto.comp hσ).eventually_ge_atTop (4 + η⁻¹),
    (h.tolerance_tendsto.comp hσ).eventually (gt_mem_nhds hc)] with j hE hDj hεj
  intro x s hb
  set Xj := X (L.subsequence (ξ j)) with hXj
  have hDj' : 4 + η⁻¹ ≤ D (L.subsequence (ξ j)) := hDj
  have hεj' : ε (L.subsequence (ξ j)) < min (min η (-t₂)) (4 + η⁻¹)⁻¹ := hεj
  have hεpos := h.tolerance_pos (L.subsequence (ξ j))
  have hεη : ε (L.subsequence (ξ j)) ≤ η :=
    (hεj'.trans_le ((min_le_left _ _).trans (min_le_left _ _))).le
  have hεt : ε (L.subsequence (ξ j)) ≤ -t₂ :=
    (hεj'.trans_le ((min_le_left _ _).trans (min_le_right _ _))).le
  have hεinv : 4 + η⁻¹ ≤ (ε (L.subsequence (ξ j)))⁻¹ := by
    rw [le_inv_comm₀ (by linarith) hεpos]
    exact (hεj'.trans_le (min_le_right _ _)).le
  have hks := h.kernel_start (L.subsequence (ξ j))
  have hJ := h.regular (L.subsequence (ξ j))
  have hs := hb.1
  have hr2 : r ^ 2 ≤ 1 := by nlinarith [hr.1, hr.2]
  have hr2pos : 0 < r ^ 2 := pow_pos hr.1 2
  have hηr : η⁻¹ * r ^ 2 ≤ η⁻¹ := by nlinarith
  have hηr' : 0 ≤ η * r ^ 2 := by nlinarith [hη.1]
  have hst := h.static (L.subsequence (ξ j))
  have hg := Xj.data.isSolution.smoothMetric.locallySmoothOn_of_subset_regular hJ
  have ht₁T : Xj.time + s ≤ Xj.time := by linarith [hs.2]
  have has : Xj.kernelStart ≤ splittingStart (Xj.time + s) η r := by
    simp only [splittingStart]
    linarith [hs.1]
  have hflow : Ioo Xj.kernelStart (Xj.time + s) ⊆ Xj.domain.regular :=
    fun w hw => hJ ⟨hw.1.le, hw.2.le.trans ht₁T⟩
  have hcarrier : Icc (splittingStart (Xj.time + s) η r) (Xj.time + s) ⊆
      Xj.domain.carrier :=
    fun w hw => Xj.domain.regular_subset (hJ ⟨has.trans hw.1, hw.2.trans ht₁T⟩)
  refine isScaleNormalizedAlmostStatic_of_end_scalar Xj.data.S Xj.data.isSolution Xj.isKernel
    hg hflow has ht₁T hcarrier hη hr.1 x ?_ (hE x s hb)
  intro w hw z
  have hw' : w ∈ Icc (splittingStart Xj.time (ε (L.subsequence (ξ j))) 1)
      (splittingEnd Xj.time (ε (L.subsequence (ξ j))) 1) := by
    simp only [splittingStart, splittingEnd, one_pow, mul_one] at hw ⊢
    constructor <;> linarith [hw.1, hw.2, hs.1, hs.2]
  have hh := hst.scalar_lower w hw' z
  simp only [inv_one, one_pow, mul_one] at hh
  have hinv1 : 1 ≤ r⁻¹ ^ 2 := one_le_pow₀ ((one_le_inv₀ hr.1).mpr hr.2)
  have hb' := mul_le_mul_of_nonneg_left hinv1 hη.1.le
  linarith

/-- **(St′) over (Sc).** Through the unprimed (St), which (St′) weakens. -/
theorem weakBckwdsDevRowRadialStatic'_of_children
    (hsc : WeakBckwdsDevRowRadialEndScalarStatement.{u} E) :
    WeakBckwdsDevRowRadialStaticStatement'.{u} E :=
  weakBckwdsDevRowRadialStatic'_of_unprimed (weakBckwdsDevRowRadialStatic_of_endScalar hsc)

end RicciFlow.Bamler.Structure
