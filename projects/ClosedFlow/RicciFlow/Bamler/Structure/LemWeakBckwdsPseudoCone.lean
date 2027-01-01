/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.LemWeakBckwdsPseudoProof
import RicciFlow.Bamler.Structure.Prop173FrontierGen
import RicciFlow.Bamler.Structure.ConeLimitGenAlmostCone

/-! # The cone-limit entropy child of `Lem_weak_bckwds_pseudo`: the Gaussian half

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Lem_weak_bckwds_pseudo`
(lines 7183–7300). The source reduces `W∞ ≥ 0` to `vol (N, g^N) ≥ 2π` through
`vol (N, g^N) = 2π e^{W∞}` (line 7199). Only the inequality `vol N ≤ 2π e^{W∞}` is needed,
and it is proved here from the fields of `SplitConeLimitGen n (n - 2) 1`:

* `SplitStaticLimitGen.gaussianMeasure_univ_le_one`: the limit Gaussian measure
  `(4πτ∞)^{-n/2} e^{-f∞} dg∞` has mass at most one, as the compact-test limit of
  probability measures (slices eventually inside the kernel slabs);
* `lintegral_splitConeDensityGen_one`: the Gaussian cone density on `N × ℝ × ℝ^{n-2}` with
  a `1`-dimensional link has mass `vol N · e^{-W} / (2π)`;
* `SplitConeLimitGen.linkVolume_le`: hence `vol N ≤ 2π e^{W∞}`.

The remaining child `WeakBckwdsLinkLengthStatement` is the source's geometric argument,
lines 7206–7300: under hypothesis (v) the link has total length at least `2π`.
`weakBckwdsConeEntropyNonneg_of_linkLength` closes the frozen
`WeakBckwdsConeEntropyNonnegStatement` over it.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Curvature
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy RicciFlow.Analysis.Matrix
open RicciFlow.Analysis.Manifold.Coarea RicciFlow.Geometry.Operator
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private local instance (X : ClosedUnitRicciSource.{u} E) : MeasurableSpace X.data.M := borel _
private local instance (X : ClosedUnitRicciSource.{u} E) : BorelSpace X.data.M := ⟨rfl⟩

/-! ## The Gaussian cone mass with a one-dimensional link -/

/-- **Gaussian cone mass with a `1`-dimensional link**: on `N × ℝ × ℝ^k` with
`n = k + 2`, the density `max r 0 · (4πτ)^{-n/2} e^{-W-(r²+|y|²)/(4τ)}` has mass
`μ(N) · e^{-W} / (2π)` on `{r > 0}` (Bamler III, line 7199, `vol N = 2π e^{W∞}`). -/
theorem lintegral_splitConeDensityGen_one {Z : Type*} [MeasurableSpace Z] (μ : Measure Z)
    [SFinite μ] {n k : ℕ} (hn : n = k + 2) (W : ℝ) {τ : ℝ} (hτ : 0 < τ) :
    ((μ.prod (volume.prod volume)).withDensity
        fun p : Z × ℝ × EuclideanSpace ℝ (Fin k) =>
          ENNReal.ofReal (splitConeDensityGen n 1 k W τ p.2.1 p.2.2)).restrict
            {p | 0 < p.2.1} univ =
      μ univ * ENNReal.ofReal (Real.exp (-W) / (2 * Real.pi)) := by
  subst hn
  have hx : 0 < 4 * Real.pi * τ := by positivity
  set c : ℝ := heatNormalizationGen (k + 2) τ * Real.exp (-W) with hc
  have hc0 : 0 ≤ c := by
    simp only [hc, heatNormalizationGen]
    positivity
  let F2 : ℝ → ℝ≥0∞ := fun r => ENNReal.ofReal (max r 0 * Real.exp (-(4 * τ)⁻¹ * r ^ 2))
  let G : EuclideanSpace ℝ (Fin k) → ℝ≥0∞ :=
    fun u => ENNReal.ofReal (Real.exp (-(4 * τ)⁻¹ * ‖u‖ ^ 2))
  have hF2 : Measurable F2 :=
    (by fun_prop : Continuous fun r : ℝ => max r 0 * Real.exp (-(4 * τ)⁻¹ * r ^ 2)).measurable
      |>.ennreal_ofReal
  have hG : Measurable G :=
    (by fun_prop : Continuous fun u : EuclideanSpace ℝ (Fin k) =>
      Real.exp (-(4 * τ)⁻¹ * ‖u‖ ^ 2)).measurable.ennreal_ofReal
  have hpt : ∀ p : Z × ℝ × EuclideanSpace ℝ (Fin k),
      ENNReal.ofReal (splitConeDensityGen (k + 2) 1 k W τ p.2.1 p.2.2) =
        ENNReal.ofReal c * (F2 p.2.1 * G p.2.2) := by
    intro p
    have hmax : 0 ≤ max p.2.1 0 := le_max_right _ _
    simp only [F2, G]
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hc0]
    congr 1
    simp only [splitConeDensityGen, pow_one, hc]
    have hexp : Real.exp (-W - (p.2.1 ^ 2 + ‖p.2.2‖ ^ 2) / (4 * τ)) =
        Real.exp (-W) * Real.exp (-(4 * τ)⁻¹ * p.2.1 ^ 2) *
          Real.exp (-(4 * τ)⁻¹ * ‖p.2.2‖ ^ 2) := by
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1
      field_simp
      ring
    rw [hexp]
    ring
  have hS : MeasurableSet {p : Z × ℝ × EuclideanSpace ℝ (Fin k) | 0 < p.2.1} :=
    measurableSet_lt measurable_const (measurable_fst.comp measurable_snd)
  have hzero : ∀ p : Z × ℝ × EuclideanSpace ℝ (Fin k),
      {p : Z × ℝ × EuclideanSpace ℝ (Fin k) | 0 < p.2.1}.indicator
        (fun p => ENNReal.ofReal (splitConeDensityGen (k + 2) 1 k W τ p.2.1 p.2.2)) p =
      ENNReal.ofReal (splitConeDensityGen (k + 2) 1 k W τ p.2.1 p.2.2) := by
    intro p
    by_cases hp : 0 < p.2.1
    · exact indicator_of_mem (s := {p : Z × ℝ × EuclideanSpace ℝ (Fin k) | 0 < p.2.1}) hp _
    · rw [indicator_of_notMem (s := {p : Z × ℝ × EuclideanSpace ℝ (Fin k) | 0 < p.2.1}) hp,
        splitConeDensityGen, max_eq_right (not_lt.1 hp)]
      simp
  rw [Measure.restrict_apply_univ, withDensity_apply _ hS, ← lintegral_indicator hS]
  simp_rw [hzero, hpt]
  have e1 := lintegral_prod_mul (μ := μ)
    (ν := (volume : Measure ℝ).prod (volume : Measure (EuclideanSpace ℝ (Fin k))))
    (f := fun _ : Z => ENNReal.ofReal c) aemeasurable_const
    (g := fun q : ℝ × EuclideanSpace ℝ (Fin k) => F2 q.1 * G q.2)
    ((hF2.comp measurable_fst).mul (hG.comp measurable_snd)).aemeasurable
  have e2 := lintegral_prod_mul (μ := (volume : Measure ℝ))
    (ν := (volume : Measure (EuclideanSpace ℝ (Fin k)))) hF2.aemeasurable hG.aemeasurable
  beta_reduce at e1 e2
  rw [e1, e2, lintegral_const,
    lintegral_max_mul_exp_neg_div hτ, lintegral_exp_neg_div_sq_norm_euclidean k hτ,
    ← ENNReal.ofReal_mul (by positivity), mul_comm (ENNReal.ofReal c) (μ univ), mul_assoc,
    ← ENNReal.ofReal_mul hc0]
  congr 2
  have hpow : heatNormalizationGen (k + 2) τ * (4 * Real.pi * τ) ^ ((k : ℝ) / 2) =
      (4 * Real.pi * τ)⁻¹ := by
    rw [heatNormalizationGen, Real.inv_rpow hx.le, ← Real.rpow_neg hx.le, ← Real.rpow_add hx,
      show -(((k + 2 : ℕ) : ℝ) / 2) + (k : ℝ) / 2 = -1 by push_cast; ring, Real.rpow_neg_one]
  calc c * (2 * τ * (4 * Real.pi * τ) ^ ((k : ℝ) / 2))
      = (heatNormalizationGen (k + 2) τ * (4 * Real.pi * τ) ^ ((k : ℝ) / 2)) *
          Real.exp (-W) * (2 * τ) := by rw [hc]; ring
    _ = Real.exp (-W) / (2 * Real.pi) := by
      rw [hpow]
      field_simp
      ring

/-! ## Mass bounds for the dimension-`n` limits -/

namespace SplitStaticLimitGen
variable {n k : ℕ} {X : ℕ → ClosedUnitRicciSource.{u} E}
  {y : ∀ i, Fin k → ℝ → (X i).data.M → ℝ} {t : ℕ → ℝ}

-- `gaussianMeasure` is `SplitStaticLimitGen.gaussianMeasure` of `ConeLimitGenAlmostCone`
-- (identical body; the local copy was removed to resolve the duplicate declaration).

/-- **The limit Gaussian measure has mass at most one** when the slices eventually lie in
the kernel slabs: it is the compact-test limit of the row conjugate measures, which are
eventually probability measures. -/
theorem gaussianMeasure_univ_le_one (L : SplitStaticLimitGen n k X y t)
    (hslice : ∀ᶠ i in atTop, (X i).kernelStart ≤ t i ∧ t i ≤ (X i).time) :
    L.gaussianMeasure univ ≤ 1 := by
  let : MeasurableSpace L.Limit := borel L.Limit
  have : BorelSpace L.Limit := ⟨rfl⟩
  have : SecondCountableTopology L.Limit :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin n)) L.Limit
  have : TopologicalSpace.MetrizableSpace L.Limit := Manifold.metrizableSpace (𝓡 n) L.Limit
  have : LocallyCompactSpace L.Limit := Manifold.locallyCompact_of_finiteDimensional (𝓡 n)
  have := riemannianVolumeMeasure_isLocallyFiniteMeasure (I := 𝓡 n) (M := L.Limit) L.metric
  have hcont : Continuous fun x => heatNormalizationGen n L.age * Real.exp (-L.potential x) :=
    continuous_const.mul (Real.continuous_exp.comp L.potential_smooth.continuous.neg)
  have : IsLocallyFiniteMeasure L.gaussianMeasure :=
    IsLocallyFiniteMeasure.withDensity_ofReal hcont
  have : L.gaussianMeasure.Regular := inferInstance
  obtain ⟨N, hN⟩ := eventually_atTop.1 (L.strictMono.tendsto_atTop.eventually hslice)
  refine measure_univ_le_of_tendsto_compact_tests _ (fun i => Measure.map Subtype.val
      ((conjugateKernelMeasure (X (L.subsequence (i + N))).data.S.base.metric
        (X (L.subsequence (i + N))).kernel (X (L.subsequence (i + N))).time
        (X (L.subsequence (i + N))).data.basepoint (t (L.subsequence (i + N)))).comap
          ((L.domain (i + N)).domRestrict (L.chart (i + N))))) 1 (fun i => ?_)
    (fun h h0 h1 => (L.tests h h0 h1).comp (tendsto_add_atTop_nat N))
  have hs := hN (i + N) (by omega)
  have hP := (X (L.subsequence (i + N))).isKernel.isProbabilityMeasure_conjugate
    hs.1 hs.2 le_rfl (X (L.subsequence (i + N))).data.basepoint
  rw [Measure.map_apply measurable_subtype_coe MeasurableSet.univ, preimage_univ,
    (L.chart_embedding (i + N)).comap_apply]
  exact prob_le_one

end SplitStaticLimitGen

namespace SplitConeLimitGen
variable {n k m : ℕ} {X : ℕ → ClosedUnitRicciSource.{u} E}
  {y : ∀ i, Fin k → ℝ → (X i).data.M → ℝ} {t : ℕ → ℝ}

/-- The Gaussian cone measure of the cone layer has mass at most one on `{r > 0}`. -/
theorem coneMass_le_one (C : SplitConeLimitGen n k m X y t)
    (hslice : ∀ᶠ i in atTop, (X i).kernelStart ≤ t i ∧ t i ≤ (X i).time) :
    letI : MeasurableSpace C.Link := borel C.Link
    (((riemannianVolumeMeasure (𝓡 m) C.Link C.linkMetric).prod
        (volume.prod volume)).withDensity
          (fun p => ENNReal.ofReal
            (splitConeDensityGen n m k C.entropy C.age p.2.1 p.2.2))).restrict
            {p | 0 < p.2.1} univ ≤ 1 := by
  let : MeasurableSpace C.Link := borel C.Link
  have : BorelSpace C.Link := ⟨rfl⟩
  let : MeasurableSpace C.Limit := borel C.Limit
  have : BorelSpace C.Limit := ⟨rfl⟩
  have hpos : MeasurableSet {p : C.Link × ℝ × EuclideanSpace ℝ (Fin k) | 0 < p.2.1} :=
    measurableSet_lt measurable_const (measurable_fst.comp measurable_snd)
  have hae : AEMeasurable C.cone ((((riemannianVolumeMeasure (𝓡 m) C.Link
      C.linkMetric).prod (volume.prod volume)).withDensity
        (fun p => ENNReal.ofReal
          (splitConeDensityGen n m k C.entropy C.age p.2.1 p.2.2))).restrict
          {p | 0 < p.2.1}) :=
    C.cone_continuousOn.aemeasurable hpos
  have h := congrArg (fun m : Measure C.Limit => m univ) C.cone_measure
  simp only [Measure.map_apply_of_aemeasurable hae MeasurableSet.univ, preimage_univ] at h
  rw [h]
  exact (Measure.restrict_apply_le _ _).trans
    (C.toSplitStaticLimitGen.gaussianMeasure_univ_le_one hslice |>.trans' le_rfl)

/-- **Link volume bound** `vol N ≤ 2π e^{W∞}` for a `1`-dimensional link with
`n = k + 2` (one-sided Bamler III line 7199). -/
theorem linkVolume_le (C : SplitConeLimitGen n k 1 X y t) (hn : n = k + 2)
    (hslice : ∀ᶠ i in atTop, (X i).kernelStart ≤ t i ∧ t i ≤ (X i).time) :
    letI : MeasurableSpace C.Link := borel C.Link
    riemannianVolumeMeasure (𝓡 1) C.Link C.linkMetric univ ≤
      ENNReal.ofReal (2 * Real.pi * Real.exp C.entropy) := by
  let : MeasurableSpace C.Link := borel C.Link
  have : BorelSpace C.Link := ⟨rfl⟩
  have := riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace
    (I := 𝓡 1) (M := C.Link) C.linkMetric
  have hmass := C.coneMass_le_one hslice
  rw [lintegral_splitConeDensityGen_one _ hn _ C.age_pos] at hmass
  have hc : 0 < Real.exp (-C.entropy) / (2 * Real.pi) := by positivity
  have hfin : riemannianVolumeMeasure (𝓡 1) C.Link C.linkMetric univ ≠ ⊤ := measure_ne_top _ _
  rw [← ENNReal.ofReal_toReal hfin, ← ENNReal.ofReal_mul ENNReal.toReal_nonneg,
    ENNReal.ofReal_le_one] at hmass
  rw [← ENNReal.ofReal_toReal hfin]
  refine ENNReal.ofReal_le_ofReal ?_
  have hW : Real.exp (-C.entropy) * Real.exp C.entropy = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  calc (riemannianVolumeMeasure (𝓡 1) C.Link C.linkMetric univ).toReal
      = (riemannianVolumeMeasure (𝓡 1) C.Link C.linkMetric univ).toReal *
          (Real.exp (-C.entropy) / (2 * Real.pi)) * (2 * Real.pi * Real.exp C.entropy) := by
        rw [show (riemannianVolumeMeasure (𝓡 1) C.Link C.linkMetric univ).toReal *
            (Real.exp (-C.entropy) / (2 * Real.pi)) * (2 * Real.pi * Real.exp C.entropy) =
            (riemannianVolumeMeasure (𝓡 1) C.Link C.linkMetric univ).toReal *
              (Real.exp (-C.entropy) * Real.exp C.entropy) by
          field_simp, hW, mul_one]
    _ ≤ 1 * (2 * Real.pi * Real.exp C.entropy) := by gcongr
    _ = 2 * Real.pi * Real.exp C.entropy := one_mul _

end SplitConeLimitGen

/-! ## The remaining geometric child and the closure -/

/-- **Child: the link of the cone limit has length at least `2π`** (Bamler III,
`Lem_weak_bckwds_pseudo`, proof lines 7206–7300). Same rows and hypotheses as
`WeakBckwdsConeEntropyNonnegStatement`; the conclusion is `vol (N, g^N) ≥ 2π`.

*Why true.* Claims `Cl_x_p_i_existence` and `Cl_x_pp_no_expansion` produce points
`x'ᵢ` at bounded time-`0` distance whose slice points converge into the regular part;
pseudolocality and (v) turn the charts, viewed in the time-`Tᵢ` slices, into an isometric
embedding of a component `C(N₀) × ℝ^{n-2}` of the regular part into `ℝⁿ`; the holonomy of
the flat cone around its axis is rotation by `length N₀`, so `length N₀ ∈ 2πℤ_{>0}` and
`vol N ≥ length N₀ ≥ 2π`. -/
def WeakBckwdsLinkLengthStatement (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] : Prop :=
  ∀ n : ℕ, Module.finrank ℝ E = n → 2 ≤ n →
  ∀ (Y : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E) (D ε : ℕ → ℝ)
    (y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ)
    (U : ℕ → Set (EuclideanSpace ℝ (Fin n)))
    (ψ : ∀ i, EuclideanSpace ℝ (Fin n) → (X i).data.M),
  Tendsto D atTop atTop → (∀ i, 0 < ε i) → Tendsto ε atTop (𝓝 0) →
  (∀ i, Icc (X i).kernelStart (X i).time ⊆ (X i).domain.regular) →
  (∀ i, (X i).kernelStart ≤ (X i).time - D i) →
  (∀ i j, ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞ (Function.uncurry (y i j))
    (Icc ((X i).time - D i) (X i).time ×ˢ univ)) →
  (∀ i j, ∀ s ∈ Icc ((X i).time - D i) (X i).time, ∀ x,
    HasDerivWithinAt (fun s => y i j s x)
      (sliceLaplacian (X i).data.S.base.metric s (y i j s) x)
      (Icc ((X i).time - D i) (X i).time) s) →
  (∀ i, -Y ≤ (X i).entropy) →
  (∀ i, IsAlmostSelfsimilar (X i).data.S (X i).kernel (X i).time (ε i) 1
    (X i).data.basepoint) →
  (∀ i, IsScaleNormalizedAlmostStatic (X i).data.S (X i).kernel (X i).time (ε i) 1
    (X i).data.basepoint) →
  (∀ i, IsStrongSplittingMap (X i).data.S.base.metric (X i).kernel (X i).time (ε i) 1
    (X i).data.basepoint (y i)) →
  EuclideanChartsConverge X n (fun i => (X i).time) (fun i => (X i).data.basepoint) U ψ →
  SplitCoordinatesConverge X n (fun i => (X i).time) ψ y →
  ∀ t : ℕ → ℝ, (∀ i, (X i).time - t i ∈ Icc (1 : ℝ) 2) →
  ∀ L : SplitConeLimitGen n (n - 2) 1 X y t,
    letI : MeasurableSpace L.Link := borel L.Link
    ENNReal.ofReal (2 * Real.pi) ≤ riemannianVolumeMeasure (𝓡 1) L.Link L.linkMetric univ

/-- **`WeakBckwdsConeEntropyNonnegStatement` over the link-length child**:
`2π ≤ vol N ≤ 2π e^{W∞}` gives `W∞ ≥ 0`. -/
theorem weakBckwdsConeEntropyNonneg_of_linkLength
    (hLen : WeakBckwdsLinkLengthStatement.{u} E) :
    WeakBckwdsConeEntropyNonnegStatement.{u} E := by
  intro n hdim h2 Y X D ε y U ψ hD hεpos hε hreg hks hysm hyheat hent hss hst hsplit hv hsc
    t ht L
  have hlo := hLen n hdim h2 Y X D ε y U ψ hD hεpos hε hreg hks hysm hyheat hent hss hst
    hsplit hv hsc t ht L
  have hslice : ∀ᶠ i in atTop, (X i).kernelStart ≤ t i ∧ t i ≤ (X i).time := by
    filter_upwards [hD.eventually_ge_atTop 2] with i hi
    have h1 := (ht i).1
    have h2' := (ht i).2
    have h3 := hks i
    constructor <;> linarith
  have hup := L.linkVolume_le (by omega) hslice
  have h := ENNReal.ofReal_le_ofReal_iff (by positivity) |>.1 (hlo.trans hup)
  have hexp : 1 ≤ Real.exp L.entropy := by
    have hpi := Real.pi_pos
    nlinarith
  exact Real.one_le_exp_iff.1 hexp

/-- **Bamler III, `Lem_weak_bckwds_pseudo`, over the working assumption at `Δ = 2`, the
cone-limit engine and the link-length child.** -/
theorem lemWeakBckwdsPseudo_of_linkLength (hWA : WorkingAssumptionStatement.{u} E 2)
    (hCone : ∀ n : ℕ, SplitConeLimitStatementGen'.{u} E n (n - 2) 1 2)
    (hLen : WeakBckwdsLinkLengthStatement.{u} E) :
    LemWeakBckwdsPseudoStatement.{u} E :=
  lemWeakBckwdsPseudo_of_children hWA hCone (weakBckwdsConeEntropyNonneg_of_linkLength hLen)

end RicciFlow.Bamler.Structure
