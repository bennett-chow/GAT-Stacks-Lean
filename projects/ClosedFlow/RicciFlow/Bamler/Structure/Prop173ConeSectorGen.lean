/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Prop173StagedChartsGen
import RicciFlow.Bamler.Structure.FlatConeSectorGeometry

/-! # The cone sector map of Proposition 17.3, dimension `n`

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, `Thm_limit_from_almost_cone`
(lines 5742–5777), as used in the proof of `Prop_eps_reg_codim_4_weaker` (line 7316).

The four-dimensional children `ConeSectorGeometryStatement` and `ConeSectorTestsStatement`
(`Prop173ConeLinkChartsProof.lean`) are not proved in the library, so the dimension-`n`
versions are treated directly.

Proved here:

* `nConeSectorGeometryGen_sector`: the frozen `NConeSectorGeometryStatementGen E n` (smoothness of
  the cone sector map off the vertex and the pullback of the limit metric to
  `dr² + r² dθ² + |du|²`), from `cone_smooth`, `cone_isometry`, the chain rule and the unit
  speed of `γ`;
* `nConeSectorTestsGen_of_children`: `NConeSectorTestsStatementGen E n` over two named
  children, `NConeSectorMeasureStatementGen` (the measure transfer) and
  `NConeSectorTruncationStatementGen` (truncated domains and test convergence);
* `nSplitConeLinkChartsStagedGen_three_of_sector`: the staged statement at `Δ = 3` over the
  arc-length and pullback children and the two sector-test children.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy RicciFlow.Analysis.Manifold
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

private local instance (X : ClosedUnitRicciSource.{u} E) : MeasurableSpace X.data.M := borel _
private local instance (X : ClosedUnitRicciSource.{u} E) : BorelSpace X.data.M := ⟨rfl⟩

/-! ## The geometry of the cone sector map -/

/-- The link-chart lift `(θ, r, u) ↦ (c (γ θ), r, u)` of the cone sector map. -/
def nConeSectorLift {k : ℕ} {L : Type*} [TopologicalSpace L]
    (c : OpenPartialHomeomorph L (EuclideanSpace ℝ (Fin 1))) (γ : ℝ → L)
    (q : NSplitConeModel k) : EuclideanSpace ℝ (Fin 1) × ℝ × EuclideanSpace ℝ (Fin k) :=
  (c (γ q.1), q.2)

/-- The cone map read in the link chart `c`, `z ↦ S.cone (c⁻¹ z₁, z₂, z₃)`. -/
def nConeChartCone {n k : ℕ} {X : ℕ → ClosedUnitRicciSource.{u} E}
    {y : ∀ i, Fin k → ℝ → (X i).data.M → ℝ} {t : ℕ → ℝ} (S : SplitConeLimitGen n k 1 X y t)
    (c : OpenPartialHomeomorph S.Link (EuclideanSpace ℝ (Fin 1)))
    (z : EuclideanSpace ℝ (Fin 1) × ℝ × EuclideanSpace ℝ (Fin k)) : S.Limit :=
  S.cone (c.symm z.1, z.2.1, z.2.2)

/-- The local geometry of the cone sector map at `p` with `r > 0`, in a link chart `c` at
`γ θ`. -/
theorem nConeSector_local_chart {n : ℕ} {X : ℕ → ClosedUnitRicciSource.{u} E}
    {y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ} {t : ℕ → ℝ}
    (S : SplitConeLimitGen n (n - 2) 1 X y t) {ℓ : ℝ} {γ : ℝ → S.Link}
    (hγ : IsArcLengthCircle S.linkMetric ℓ γ) (p : NSplitConeModel (n - 2)) (hp : 0 < p.2.1)
    (c : OpenPartialHomeomorph S.Link (EuclideanSpace ℝ (Fin 1)))
    (hc : c ∈ atlas (EuclideanSpace ℝ (Fin 1)) S.Link) (hx : γ p.1 ∈ c.source) :
    ContMDiffAt 𝓘(ℝ, NSplitConeModel (n - 2)) (𝓡 n) ∞ (nConeSectorMap S γ) p ∧
    ∀ v : NSplitConeModel (n - 2),
      S.metric.inner (nConeSectorMap S γ p)
          (mfderiv 𝓘(ℝ, NSplitConeModel (n - 2)) (𝓡 n) (nConeSectorMap S γ) p v)
          (mfderiv 𝓘(ℝ, NSplitConeModel (n - 2)) (𝓡 n) (nConeSectorMap S γ) p v) =
        nSplitConeQuadratic p v := by
  have hcs : ContMDiffOn (𝓡 1) (𝓡 1) ∞ c c.source :=
    contMDiffOn_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas hc)
  have hevθ : ∀ᶠ θ in 𝓝 p.1, γ θ ∈ c.source :=
    hγ.smooth.continuous.continuousAt.preimage_mem_nhds (c.open_source.mem_nhds hx)
  have hev : nConeSectorMap S γ =ᶠ[𝓝 p] nConeChartCone S c ∘ nConeSectorLift c γ := by
    filter_upwards [(continuous_fst.tendsto p).eventually hevθ] with q hq
    change S.cone (γ q.1, q.2.1, q.2.2) = S.cone (c.symm (c (γ q.1)), q.2.1, q.2.2)
    rw [c.left_inv hq]
  -- the chart-read curve `g = c ∘ γ`
  have hgC : ContMDiffAt 𝓘(ℝ, ℝ) (𝓡 1) ∞ (fun θ => c (γ θ)) p.1 :=
    (hcs.contMDiffAt (c.open_source.mem_nhds hx)).comp p.1 (hγ.smooth p.1)
  have hgD : ContDiffAt ℝ ∞ (fun θ => c (γ θ)) p.1 := contMDiffAt_iff_contDiffAt.mp hgC
  have hgd : DifferentiableAt ℝ (fun θ => c (γ θ)) p.1 := hgD.differentiableAt (by simp)
  have hψD : HasFDerivAt (nConeSectorLift (k := n - 2) c γ)
      (((fderiv ℝ (fun θ => c (γ θ)) p.1).comp
        (ContinuousLinearMap.fst ℝ ℝ (ℝ × EuclideanSpace ℝ (Fin (n - 2))))).prod
        (ContinuousLinearMap.snd ℝ ℝ (ℝ × EuclideanSpace ℝ (Fin (n - 2))))) p :=
    (hgd.hasFDerivAt.comp p hasFDerivAt_fst).prodMk hasFDerivAt_snd
  have hψC : ContMDiffAt 𝓘(ℝ, NSplitConeModel (n - 2))
      𝓘(ℝ, EuclideanSpace ℝ (Fin 1) × ℝ × EuclideanSpace ℝ (Fin (n - 2))) ∞
      (nConeSectorLift c γ) p :=
    contMDiffAt_iff_contDiffAt.mpr ((hgD.comp p contDiffAt_fst).prodMk contDiffAt_snd)
  have hz : nConeSectorLift c γ p ∈
      c.target ×ˢ (Ioi (0 : ℝ) ×ˢ (univ : Set (EuclideanSpace ℝ (Fin (n - 2))))) :=
    ⟨c.map_source hx, hp, mem_univ _⟩
  have hzo : IsOpen
      (c.target ×ˢ (Ioi (0 : ℝ) ×ˢ (univ : Set (EuclideanSpace ℝ (Fin (n - 2)))))) :=
    c.open_target.prod (isOpen_Ioi.prod isOpen_univ)
  have hFC : ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 1) × ℝ × EuclideanSpace ℝ (Fin (n - 2)))
      (𝓡 n) ∞ (nConeChartCone S c) (nConeSectorLift c γ p) :=
    (S.cone_smooth c hc).contMDiffAt (hzo.mem_nhds hz)
  refine ⟨(hFC.comp p hψC).congr_of_eventuallyEq hev, fun v => ?_⟩
  have hFd := hFC.mdifferentiableAt (by simp)
  have hψd := hψC.mdifferentiableAt (by simp)
  -- the derivative of the sector map through the chart
  have hD : mfderiv 𝓘(ℝ, NSplitConeModel (n - 2)) (𝓡 n) (nConeSectorMap S γ) p v =
      mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 1) × ℝ × EuclideanSpace ℝ (Fin (n - 2))) (𝓡 n)
        (nConeChartCone S c) (nConeSectorLift c γ p)
        (mfderiv 𝓘(ℝ, NSplitConeModel (n - 2))
          𝓘(ℝ, EuclideanSpace ℝ (Fin 1) × ℝ × EuclideanSpace ℝ (Fin (n - 2)))
          (nConeSectorLift c γ) p v) := by
    rw [hev.mfderiv_eq, mfderiv_comp p hFd hψd]
    rfl
  have hψv : mfderiv 𝓘(ℝ, NSplitConeModel (n - 2))
      𝓘(ℝ, EuclideanSpace ℝ (Fin 1) × ℝ × EuclideanSpace ℝ (Fin (n - 2)))
      (nConeSectorLift c γ) p v = (v.1 • fderiv ℝ (fun θ => c (γ θ)) p.1 1, v.2) := by
    rw [hψD.hasMFDerivAt.mfderiv]
    change ((fderiv ℝ (fun θ => c (γ θ)) p.1) v.1, v.2) = _
    rw [← map_smul, smul_eq_mul, mul_one]
  have hsym : mfderiv (𝓡 1) (𝓡 1) c.symm (c (γ p.1)) (fderiv ℝ (fun θ => c (γ θ)) p.1 1) =
      mfderiv 𝓘(ℝ, ℝ) (𝓡 1) γ p.1 1 := by
    have hevγ : (c.symm ∘ fun θ => c (γ θ)) =ᶠ[𝓝 p.1] γ :=
      hevθ.mono fun θ hθ => c.left_inv hθ
    have h1 := mfderiv_comp p.1 (mdifferentiableAt_atlas_symm hc (c.map_source hx))
      (hgC.mdifferentiableAt (by simp))
    have h2 : mfderiv 𝓘(ℝ, ℝ) (𝓡 1) (c.symm ∘ fun θ => c (γ θ)) p.1 1 =
        mfderiv 𝓘(ℝ, ℝ) (𝓡 1) γ p.1 1 := by
      rw [hevγ.mfderiv_eq]
      rfl
    rw [← h2, h1, mfderiv_eq_fderiv]
    rfl
  have hbase : nConeSectorMap S γ p = nConeChartCone S c (nConeSectorLift c γ p) :=
    hev.eq_of_nhds
  have hmet : ∀ x x' : S.Limit, x = x' → ∀ a b : EuclideanSpace ℝ (Fin n),
      S.metric.inner x a b = S.metric.inner x' a b := by
    rintro x _ rfl a b
    rfl
  have hlink : ∀ x x' : S.Link, x = x' → ∀ a b : EuclideanSpace ℝ (Fin 1),
      S.linkMetric.inner x a b = S.linkMetric.inner x' a b := by
    rintro x _ rfl a b
    rfl
  rw [hD]
  refine (hmet _ _ hbase _ _).trans ?_
  refine (S.cone_isometry c hc (nConeSectorLift c γ p) hz _ _).trans ?_
  rw [hψv]
  change v.2.1 * v.2.1 + p.2.1 ^ 2 * S.linkMetric.inner (c.symm (c (γ p.1)))
      (mfderiv (𝓡 1) (𝓡 1) c.symm (c (γ p.1)) (v.1 • fderiv ℝ (fun θ => c (γ θ)) p.1 1))
      (mfderiv (𝓡 1) (𝓡 1) c.symm (c (γ p.1)) (v.1 • fderiv ℝ (fun θ => c (γ θ)) p.1 1)) +
      inner ℝ v.2.2 v.2.2 = _
  have hsm : mfderiv (𝓡 1) (𝓡 1) c.symm (c (γ p.1))
      (v.1 • fderiv ℝ (fun θ => c (γ θ)) p.1 1) =
      (v.1 • (mfderiv 𝓘(ℝ, ℝ) (𝓡 1) γ p.1 1 : TangentSpace (𝓡 1) (γ p.1))) := by
    rw [← hsym]
    exact map_smul _ _ _
  have hL : ∀ a : TangentSpace (𝓡 1) (γ p.1),
      a = (v.1 • (mfderiv 𝓘(ℝ, ℝ) (𝓡 1) γ p.1 1 : TangentSpace (𝓡 1) (γ p.1))) →
      S.linkMetric.inner (γ p.1) a a = v.1 ^ 2 := by
    intro a ha
    rw [ha, map_smul, map_smul, smul_apply, hγ.unit_speed, smul_eq_mul,
      smul_eq_mul]
    ring
  have hB := (hlink _ _ (c.left_inv hx) _ _).trans (hL _ hsm)
  simp only [nSplitConeQuadratic]
  linear_combination p.2.1 ^ 2 * hB + real_inner_self_eq_norm_sq v.2.2

/-- **The geometry of the cone sector map, dimension `n`** (Bamler III,
`Thm_limit_from_almost_cone`, lines 5742–5777, as used at line 7316): the frozen
`NConeSectorGeometryStatementGen E n`; deduplicated to Lane C's `nConeSectorGeometryGen`
(`FlatConeSectorGeometry.lean`), the same statement. -/
theorem nConeSectorGeometryGen_sector (n : ℕ) : NConeSectorGeometryStatementGen.{u} E n :=
  nConeSectorGeometryGen n

/-! ## The sector tests over two children -/

/-- The fundamental sector `θ ∈ [0, ℓ)`, `r > 0` of the cone model. -/
def nConeSector (k : ℕ) (ℓ : ℝ) : Set (NSplitConeModel k) :=
  {p | 0 < p.2.1} ∩ {p | p.1 ∈ Ico 0 ℓ}

/-- **Child (measure transfer through the cone sector map), dimension `n`.** Bamler III,
`Thm_limit_from_almost_cone`, lines 5742–5777 (the cone measure identity), used at
line 7316.

Why true (`2 ≤ n`): `Φ = S.cone ∘ (γ × id)` and `Φ '' sector = S.cone '' (range γ × Ioi 0 ×
ℝ^{n-2})`, as `γ` is periodic. By `IsArcLengthCircle.volume_eq` the link volume on
`range γ` is the pushforward of Lebesgue measure on `[0, ℓ)`, so the product cone measure
restricted to `range γ × Ioi 0 × ℝ^{n-2}` is the pushforward of Lebesgue measure on the
sector under `γ × id`; its density `max r 0 · (4πτ)^{-n/2} e^{-W-(r²+|u|²)/(4τ)}`
(`splitConeDensityGen n 1`) is `nSplitConeDensity (n - 2)` on the sector because
`(n - 2) + 2 = n` and `((4πτ)⁻¹)^{n/2} = (4πτ)^{-n/2}`, and `nSplitConeDensity` vanishes off
the sector. Then `cone_measure` identifies the pushforward under `S.cone` with the limit
Gaussian measure restricted to the image. -/
def NConeSectorMeasureStatementGen (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (n : ℕ) : Prop :=
  2 ≤ n →
  ∀ (X : ℕ → ClosedUnitRicciSource.{u} E) (y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ)
    (t : ℕ → ℝ) (S : SplitConeLimitGen n (n - 2) 1 X y t) (ℓ : ℝ) (γ : ℝ → S.Link),
    IsArcLengthCircle S.linkMetric ℓ γ →
    letI : MeasurableSpace S.Limit := borel S.Limit
    ∀ f : S.Limit → ℝ≥0∞, Measurable f →
      ∫⁻ p, f (nConeSectorMap S γ p) ∂nSplitConeMeasure (n - 2) ℓ S.entropy S.age =
        ∫⁻ x in nConeSectorMap S γ '' nConeSector (n - 2) ℓ, f x
          ∂((riemannianVolumeMeasure (𝓡 n) S.Limit S.metric).withDensity
            fun x => ENNReal.ofReal (heatNormalizationGen n S.age * Real.exp (-S.potential x)))

/-- **Child (truncated sector domains and test convergence), dimension `n`.** Bamler III,
`Thm_limit_from_almost_cone`, lines 5742–5777, and the `𝔽`-convergence at line 7316.

Why true: given the measure transfer (the conclusion of `NConeSectorMeasureStatementGen`),
take `domain i = nConeSector ∩ {r > ε i} ∩ Φ⁻¹ (S.domain i)` with `ε i → 0` slowly. `Φ` is
injective on the sector (`cone_injOn` and `IsArcLengthCircle.injOn`) and continuous there,
and `S.chart i` is a measurable embedding on `S.domain i`, so `S.chart i ∘ Φ` is a measurable
embedding of `domain i` (Lusin–Souslin: `S.Limit` is a second-countable manifold). A test
`h` is cut off near `r = 0` and near the `θ`-cut, transported to `S.Limit` through `Φ⁻¹` and
tested with `S.tests`; the limit cone density is `~ r`, so the vertex region and the cut
(Lebesgue-null in `θ`) carry small limit mass, and by `S.tests` with continuous majorants
on compact neighbourhoods inside `Φ '' {r > 0}` the row masses there are eventually small;
the slow choice of `ε i` is the diagonal step. -/
def NConeSectorTruncationStatementGen (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (n : ℕ) : Prop :=
  2 ≤ n →
  ∀ (X : ℕ → ClosedUnitRicciSource.{u} E) (y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ)
    (t : ℕ → ℝ) (S : SplitConeLimitGen n (n - 2) 1 X y t) (ℓ : ℝ) (γ : ℝ → S.Link),
    IsArcLengthCircle S.linkMetric ℓ γ →
    (letI : MeasurableSpace S.Limit := borel S.Limit
    ∀ f : S.Limit → ℝ≥0∞, Measurable f →
      ∫⁻ p, f (nConeSectorMap S γ p) ∂nSplitConeMeasure (n - 2) ℓ S.entropy S.age =
        ∫⁻ x in nConeSectorMap S γ '' nConeSector (n - 2) ℓ, f x
          ∂((riemannianVolumeMeasure (𝓡 n) S.Limit S.metric).withDensity
            fun x => ENNReal.ofReal (heatNormalizationGen n S.age * Real.exp (-S.potential x)))) →
    ∃ domain : ℕ → Set (NSplitConeModel (n - 2)),
      (∀ i, domain i ⊆ ({p | 0 < p.2.1} ∩ nConeSectorMap S γ ⁻¹' S.domain i) ∩
        {p | p.1 ∈ Ico 0 ℓ}) ∧
      (∀ i, MeasurableEmbedding
        ((domain i).domRestrict (S.chart i ∘ nConeSectorMap S γ))) ∧
      ∀ h : CompactlySupportedContinuousMap (NSplitConeModel (n - 2)) ℝ, 0 ≤ h →
        (∀ p, h p ≤ 1) →
        Tendsto (fun i => ∫ p, h p ∂(Measure.map Subtype.val
          ((conjugateKernelMeasure (X (S.subsequence i)).data.S.base.metric
            (X (S.subsequence i)).kernel (X (S.subsequence i)).time
            (X (S.subsequence i)).data.basepoint (t (S.subsequence i))).comap
              ((domain i).domRestrict (S.chart i ∘ nConeSectorMap S γ))))) atTop
          (𝓝 (∫ p, h p ∂nSplitConeMeasure (n - 2) ℓ S.entropy S.age))

/-- **The sector tests, dimension `n`**, over the measure-transfer and truncation children. -/
theorem nConeSectorTestsGen_of_children (n : ℕ)
    (hMeas : NConeSectorMeasureStatementGen.{u} E n)
    (hTrunc : NConeSectorTruncationStatementGen.{u} E n) :
    NConeSectorTestsStatementGen.{u} E n := fun hn X y t S ℓ γ hγ =>
  hTrunc hn X y t S ℓ γ hγ (hMeas hn X y t S ℓ γ hγ)

/-- **The staged cone-link charts in dimension `n` at `Δ = 3`**, with the sector geometry
proved, over the arc-length and pullback children and the two sector-test children. -/
theorem nSplitConeLinkChartsStagedGen_three_of_sector (n : ℕ)
    (hArc : ArcLengthCircleStatement.{u})
    (hPull : PullbackMetricTransferStatement.{uE, u})
    (hMeas : NConeSectorMeasureStatementGen.{u} E n)
    (hTrunc : NConeSectorTruncationStatementGen.{u} E n) :
    NSplitConeLinkChartsStagedStatementGen'.{u} E n 3 :=
  nSplitConeLinkChartsStagedGen_three' n hArc (nConeSectorGeometryGen_sector n) hPull
    (nConeSectorTestsGen_of_children n hMeas hTrunc)

end RicciFlow.Bamler.Structure
