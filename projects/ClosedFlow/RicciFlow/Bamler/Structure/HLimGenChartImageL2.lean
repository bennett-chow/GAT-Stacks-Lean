/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.HLimGenChartWindowPStar
import RicciFlow.Bamler.Structure.HLimGenPolePStarLinearBound
import RicciFlow.Bamler.Structure.HLimGenFloorPack

/-! # hLim general-`n` port, row 8 (part 2): the local `L²` bound on chart images

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, `Lem_splitting_map_HE_control_beyond`
(TeX line 6454, proof l.6465–6489) and its use with `HKCorPnbhdinPstar` (HK paper
arXiv:2008.07093v3, `Cor_P_sub_Pvar`(a), l.1916–1925) in the proof of
`Lem_almost_eucl_slice_loc` (l.6512). Plan `the project notes`, §2 row 8.

Add-only general-`n` siblings:

* `CentredPolePStarCoordBoundStatementGen E n` (sibling of
  `CentredPolePStarCoordBoundStatement`, `CentredFlatCoreChartImageL2Proof.lean`), proved by
  `centredPolePStarCoordBoundGen` from the linear bound `centredPolePStarLinearBoundGen`
  (row 7), as `centredPolePStarCoordBound_of_linear` does at `n = 4`;
* `eventually_volume_chartImage_leGen`: chart images `χᵢ(B̄(0, ρ))`, `χᵢ : ℝⁿ → Mᵢ`, have
  eventually bounded volume (the n=4 area-formula proof with `Fin 4 ↦ Fin n`);
* `CentredChartImageL2BoundStatementGen E n Φ` (sibling of
  `CentredChartImageL2BoundStatement`, `CentredFlatCoreJetBoundsProof.lean`): the row premises
  are the bundle `CentredSplitRowsGen n Φ` (`HLimGenFloorPack.lean`) over an arbitrary floor
  pack `Φ`; its proof `centredChartImageL2BoundGen` holds for every `n` and every `Φ` (the
  floor is not used);
* `centredChartImageL2Bound_of_gen_four`: the n=4 statement, from the Gen proof at
  `Φ = fiberFloorFour` through `centredSplitRowsGen_four_of_fiber`.

No child is posited. No `hCharts`, Prop 17.3, Cor 17.2, Nash-transfer or all-`Δ` input is
used. The n=4 premise `WorkingAssumptionStatement E 2` is unused by the n=4 proof and is
dropped from the Gen statement (a stronger statement; the n=4 bridge ignores it). The n=4
files are unchanged.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Integral.Measure
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open RicciFlow.Analysis.Heat.ParabolicInterior
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private local instance (X : ClosedUnitRicciSource.{u} E) : MeasurableSpace X.data.M := borel _
private local instance (X : ClosedUnitRicciSource.{u} E) : BorelSpace X.data.M := ⟨rfl⟩

/-! ## The pole bound -/

variable (E) in
/-- **`Lem_splitting_map_HE_control_beyond` at the pole, in dimension `n`** (general-`n`
sibling of `CentredPolePStarCoordBoundStatement`). Rows with `dim E = n` and `n - 2` heat
coordinates forming, after centring and `Bᵢ`, a strong `(n - 2, δᵢ, 1)`-splitting map at
`(pᵢ, Tᵢ)`: for every `Λ` the centred coordinates are eventually bounded, uniformly in `i`, on
`P*(pᵢ, Tᵢ; Λ, -1/8, 1/8)` of the supplied kernel. -/
def CentredPolePStarCoordBoundStatementGen (n : ℕ) : Prop :=
  Module.finrank ℝ E = n →
  ∀ (A : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E)
    (y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ) (T : ℕ → ℝ) (p : ∀ i, (X i).data.M)
    (B : ℕ → Matrix (Fin (n - 2)) (Fin (n - 2)) ℝ) (δ : ℕ → ℝ),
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
  (∀ i, ENNReal.ofReal 1 ≤ curvatureRadius (X i).data.S (p i) (T i)) →
  (∀ i, IsStrongSplittingMap (X i).data.S.base.metric (X i).kernel (T i) (δ i) 1 (p i)
    (splittingLinearAction (B i) (poleShiftedCoordinates (y i) (T i) (p i)))) →
  (∀ i, IsScaleNormalizedAlmostStatic (X i).data.S (X i).kernel (T i) (δ i) 1 (p i)) →
  ∀ (Λ : ℝ≥0) (j : Fin (n - 2)), ∃ C : ℝ, ∀ᶠ i in atTop,
    ∀ w ∈ kernelParabolicNeighborhood (X i).isKernel (p i, T i) Λ (1 / 8) (1 / 8),
      |splittingLinearAction (B i) (poleShiftedCoordinates (y i) (T i) (p i)) j w.2 w.1| ≤ C

/-- At `n = 4` the Gen pole bound is `CentredPolePStarCoordBoundStatement`. -/
theorem centredPolePStarCoordBoundStatementGen_four :
    CentredPolePStarCoordBoundStatementGen.{u} E 4 ↔
      CentredPolePStarCoordBoundStatement.{u} E :=
  Iff.rfl

/-- **`CentredPolePStarCoordBoundStatementGen`**, proved for every `n`: the linear bound
(row 7) at `Λ₀ = Λ`; the curvature-radius and staticity rows are not needed. -/
theorem centredPolePStarCoordBoundGen (n : ℕ) :
    CentredPolePStarCoordBoundStatementGen.{u} E n := by
  intro hdim A X y T p B δ h1 h2 h3 h4 h5 h6 h7 h8 h9 _ h11 _ Λ j
  obtain ⟨C, hC⟩ := centredPolePStarLinearBoundGen n hdim A X y T p B δ h1 h2 h3 h4 h5 h6 h7
    h8 h9 h11
  exact ⟨C * (1 + Λ), (hC Λ).mono fun i hi w hw => hi Λ le_rfl j w hw⟩

/-- At `n = 4` the Gen proof gives `CentredPolePStarCoordBoundStatement`. -/
theorem centredPolePStarCoordBound_of_gen_four :
    CentredPolePStarCoordBoundStatement.{u} E :=
  centredPolePStarCoordBoundStatementGen_four.mp (centredPolePStarCoordBoundGen 4)

/-! ## The centred coordinates with `k` components -/

/-- The centred coordinates `B (y - y(p, T))` with `k` components along a subsequence `φ`
(the `k`-coordinate form of `centredCoords`, which is the case `k = 2`). -/
def centredCoordsGen {X : ℕ → ClosedUnitRicciSource.{u} E} {k : ℕ}
    (B : ℕ → Matrix (Fin k) (Fin k) ℝ) (y : ∀ i, Fin k → ℝ → (X i).data.M → ℝ)
    (T : ℕ → ℝ) (p : ∀ i, (X i).data.M) (φ : ℕ → ℕ) :
    ∀ i, Fin k → ℝ → (X (φ i)).data.M → ℝ :=
  fun i => splittingLinearAction (B (φ i)) (poleShiftedCoordinates (y (φ i)) (T (φ i)) (p (φ i)))

/-- At `k = 2` the coordinates are `centredCoords`. -/
theorem centredCoordsGen_two {X : ℕ → ClosedUnitRicciSource.{u} E}
    (B : ℕ → Matrix (Fin 2) (Fin 2) ℝ) (y : ∀ i, Fin 2 → ℝ → (X i).data.M → ℝ)
    (T : ℕ → ℝ) (p : ∀ i, (X i).data.M) (φ : ℕ → ℕ) :
    centredCoordsGen B y T p φ = centredCoords B y T p φ :=
  rfl

/-! ## The statement -/

variable (E) in
/-- **Local `L²` bounds of the coordinates on chart images, in dimension `n`** (general-`n`
sibling of `CentredChartImageL2BoundStatement`; `Lem_splitting_map_HE_control_beyond`,
`HKCorPnbhdinPstar`). The row premises are `CentredSplitRowsGen n Φ` at the times `sᵢ` (for
any floor pack `Φ`), the charts `χᵢ : ℝⁿ → M_{φ i}` are centred at `p_{φ i}` and converge
flatly on `[-1/8, 1/8]` (the unused n=4 premise `WorkingAssumptionStatement E 2` is
dropped). For every `ρ` and `j`, the squares of the centred coordinates at the
times `s_{φ i} + σ` have eventually bounded integrals over `χᵢ(B̄(0, ρ))` for the
time-`(s_{φ i} + σ)` volume. -/
def CentredChartImageL2BoundStatementGen (n : ℕ) (Φ : FiberFloorPack.{u} E (n - 2)) : Prop :=
  Module.finrank ℝ E = n →
  ∀ (A : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E)
    (y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ) (s : ℕ → ℝ) (p : ∀ i, (X i).data.M)
    (B : ℕ → Matrix (Fin (n - 2)) (Fin (n - 2)) ℝ) (δ D : ℕ → ℝ),
  CentredSplitRowsGen n Φ A X y s p B δ D →
  ∀ (φ : ℕ → ℕ), StrictMono φ → ∀ (U : ℕ → Set (EuclideanSpace ℝ (Fin n)))
    (χ : ∀ i, EuclideanSpace ℝ (Fin n) → (X (φ i)).data.M),
  CentredChartsRegularGen (fun i => X (φ i)) n (fun i => p (φ i)) U χ →
  FlatWindowConvergesGen (fun i => X (φ i)) n (fun i => s (φ i)) χ (-1 / 8) (1 / 8) →
    ∀ (ρ : ℝ) (j : Fin (n - 2)), ∃ C : ℝ, ∀ᶠ i in atTop, ∀ σ ∈ Icc (-1 / 8 : ℝ) (1 / 8),
      ∫⁻ x in χ i '' Metric.closedBall 0 ρ,
        ENNReal.ofReal (centredCoordsGen B y s p φ i j (s (φ i) + σ) x ^ 2)
        ∂riemannianVolumeMeasure 𝓘(ℝ, E) (X (φ i)).data.M
          ((X (φ i)).data.S.base.metric (s (φ i) + σ)) ≤ ENNReal.ofReal C

/-! ## The volume of the chart images -/

omit [FiniteDimensional ℝ E] in
/-- The chart metric family is bilinear in the two vector slots (dimension `n`). -/
private theorem chartMetricFamily_smul_smulGen {n : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] (g : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (s : ℝ) (Ψ : EuclideanSpace ℝ (Fin n) → M) (σ : ℝ) (z v w : EuclideanSpace ℝ (Fin n))
    (a b : ℝ) :
    chartMetricFamily g s Ψ (σ, z, a • v, b • w) =
      a * b * chartMetricFamily g s Ψ (σ, z, v, w) := by
  have hD (r : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
      mfderiv (𝓡 n) 𝓘(ℝ, E) Ψ z (r • x) = r • mfderiv (𝓡 n) 𝓘(ℝ, E) Ψ z x :=
    (mfderiv (𝓡 n) 𝓘(ℝ, E) Ψ z).map_smul r x
  simp only [chartMetricFamily]
  rw [hD, hD]
  simp only [map_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
  ring

/-- **Chart images have eventually bounded volume, in dimension `n`** (general-`n` sibling of
`eventually_volume_chartImage_le`). Under flat window convergence on `[a, b]`, the
time-`(Sᵢ + σ)` volume of `χᵢ(B̄(0, ρ))` is eventually bounded, uniformly in `σ ∈ [a, b]`. -/
theorem eventually_volume_chartImage_leGen {n : ℕ} (hdim : Module.finrank ℝ E = n)
    {X : ℕ → ClosedUnitRicciSource.{u} E} {S : ℕ → ℝ} {p : ∀ i, (X i).data.M}
    {U : ℕ → Set (EuclideanSpace ℝ (Fin n))}
    {χ : ∀ i, EuclideanSpace ℝ (Fin n) → (X i).data.M}
    (hch : CentredChartsRegularGen X n p U χ) {a b : ℝ}
    (hflat : FlatWindowConvergesGen X n S χ a b) (ρ : ℝ) :
    ∃ V : ℝ, ∀ᶠ i in atTop, ∀ σ ∈ Icc a b,
      riemannianVolumeMeasure 𝓘(ℝ, E) (X i).data.M ((X i).data.S.base.metric (S i + σ))
        (χ i '' Metric.closedBall 0 ρ) ≤ ENNReal.ofReal V := by
  let : MeasurableSpace E := borel E
  have : BorelSpace E := ⟨rfl⟩
  set e : E ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) :=
    ((stdOrthonormalBasis ℝ E).reindex (finCongr hdim)).repr
  set e' : E ≃L[ℝ] EuclideanSpace ℝ (Fin n) := e.toContinuousLinearEquiv
  set K : Set (EuclideanSpace ℝ (Fin n)) := Metric.closedBall 0 ρ
  have hK : IsCompact K := isCompact_closedBall 0 ρ
  set K' : Set E := e' ⁻¹' K with hK'def
  have hK' : IsCompact K' := e'.toHomeomorph.isCompact_preimage.mpr hK
  set c₁ : ℝ := (2 : ℝ) ^ ((Module.finrank ℝ E : ℝ) / 2) *
    Real.sqrt (LinearMap.BilinForm.toMatrix
      (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) (innerₗ E)).det
  have hc₁0 : 0 ≤ c₁ := mul_nonneg (Real.rpow_nonneg (by norm_num) _) (Real.sqrt_nonneg _)
  have hfin : modelHaar (E := E) K' ≠ ⊤ := hK'.measure_lt_top.ne
  refine ⟨c₁ * (modelHaar (E := E) K').toReal, ?_⟩
  obtain ⟨k0, hk0⟩ := hflat K hK 0 1 one_pos
  filter_upwards [hch.2.1 K hK, eventually_ge_atTop k0] with i hKU hi σ hσ
  set g := (X i).data.S.base.metric
  -- the pulled-back metric is at most twice the Euclidean one on `K`
  have hunit : ∀ y ∈ K, ∀ u : EuclideanSpace ℝ (Fin n), ‖u‖ ≤ 1 →
      chartMetricFamily g (S i) (χ i) (σ, y, u, u) ≤ 2 := by
    intro y hy u hu
    have hmem : ((σ, y, u, u) : ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ×
        EuclideanSpace ℝ (Fin n)) ∈ Icc a b ×ˢ
        (K ×ˢ (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 ×ˢ
          Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)) :=
      ⟨hσ, hy, mem_closedBall_zero_iff.mpr hu, mem_closedBall_zero_iff.mpr hu⟩
    have hd : |chartMetricFamily g (S i) (χ i) (σ, y, u, u) - inner ℝ u u| ≤ 1 := by
      have h := hk0 i hi 0 le_rfl _ hmem
      rw [mapDerivNorm, norm_iteratedFDeriv_zero, Real.norm_eq_abs] at h
      exact h
    have hin : inner ℝ u u ≤ (1 : ℝ) := by
      rw [real_inner_self_eq_norm_sq]
      nlinarith [norm_nonneg u]
    have h3 := le_abs_self (chartMetricFamily g (S i) (χ i) (σ, y, u, u) - inner ℝ u u)
    linarith
  have hup : ∀ y ∈ K, ∀ w : EuclideanSpace ℝ (Fin n),
      chartMetricFamily g (S i) (χ i) (σ, y, w, w) ≤ 2 * ‖w‖ ^ 2 := by
    intro y hy w
    by_cases hw : w = 0
    · subst hw
      have h0 := chartMetricFamily_smul_smulGen g (S i) (χ i) σ y 0 0 0 0
      rw [smul_zero, zero_mul, zero_mul] at h0
      rw [h0, norm_zero]
      norm_num
    · have hn : 0 < ‖w‖ := norm_pos_iff.mpr hw
      have hu : ‖‖w‖⁻¹ • w‖ ≤ 1 := by
        rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne']
      have hw' : ‖w‖ • (‖w‖⁻¹ • w) = w := by
        rw [smul_smul, mul_inv_cancel₀ hn.ne', one_smul]
      have hs := chartMetricFamily_smul_smulGen g (S i) (χ i) σ y (‖w‖⁻¹ • w) (‖w‖⁻¹ • w)
        ‖w‖ ‖w‖
      rw [hw'] at hs
      rw [hs]
      have h2 := hunit y hy _ hu
      have hnn : 0 ≤ ‖w‖ * ‖w‖ := by positivity
      nlinarith
  -- the parametric density of `χᵢ ∘ e'` is at most `c₁` on `K'`
  have hpd : ∀ x ∈ K', paramDensity (I := 𝓘(ℝ, E)) (g (S i + σ)) (χ i ∘ e') x ≤ c₁ := by
    intro x hx
    refine paramDensity_le_rpow_mul_sqrt_det (I := 𝓘(ℝ, E)) (g (S i + σ)) (χ i ∘ e') x
      (B := innerₗ E) (fun u v => real_inner_comm v u) (by norm_num : (0 : ℝ) ≤ 2)
      (fun v => ?_)
    have hd : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (χ i ∘ e') x v =
        mfderiv (𝓡 n) 𝓘(ℝ, E) (χ i) (e' x) (e' v) :=
      RicciFlow.Analysis.Manifold.PulledBackTests.mfderiv_comp_comp_equiv (χ i) id e' x v
    have hnorm : innerₗ E v v = ‖e' v‖ ^ 2 := by
      rw [innerₗ_apply_apply, real_inner_self_eq_norm_sq]
      exact (congrArg (· ^ 2) (e.norm_map v)).symm
    rw [hd, hnorm]
    exact hup (e' x) hx (e' v)
  -- the area inequality
  have hU' : IsOpen (e' ⁻¹' U i) := ((hch.1 i).1).preimage e'.continuous
  have hKU' : K' ⊆ e' ⁻¹' U i := preimage_mono hKU
  have hF : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) 1 (χ i ∘ e') (e' ⁻¹' U i) :=
    ((hch.2.2 i).1.of_le (by exact_mod_cast le_top)).comp e'.contDiff.contMDiff.contMDiffOn
      (fun x hx => hx)
  have hvol := riemannianVolumeMeasure_image_le_of_isCompact (I := 𝓘(ℝ, E))
    (g (S i + σ)) hU' hK' hKU' hF
  have himg : (χ i ∘ e') '' K' = χ i '' K := by
    rw [image_comp, hK'def, e'.surjective.image_preimage]
  rw [himg] at hvol
  calc riemannianVolumeMeasure 𝓘(ℝ, E) (X i).data.M (g (S i + σ)) (χ i '' K)
      ≤ ∫⁻ x in K', ENNReal.ofReal (paramDensity (I := 𝓘(ℝ, E)) (g (S i + σ)) (χ i ∘ e') x)
          ∂(modelHaar (E := E)) := hvol
    _ ≤ ∫⁻ _ in K', ENNReal.ofReal c₁ ∂(modelHaar (E := E)) :=
        setLIntegral_mono' hK'.isClosed.measurableSet fun x hx =>
          ENNReal.ofReal_le_ofReal (hpd x hx)
    _ = ENNReal.ofReal c₁ * modelHaar (E := E) K' := setLIntegral_const _ _
    _ = ENNReal.ofReal (c₁ * (modelHaar (E := E) K').toReal) := by
        rw [ENNReal.ofReal_mul hc₁0, ENNReal.ofReal_toReal hfin]

/-! ## The assembly -/

/-- **`CentredChartImageL2BoundStatementGen`**, proved for every `n` and every floor pack `Φ`.
For `ρ` and `j`: the chart window (`centredChartWindowPStarGen`) gives `Λ` with the window
inside `P*(pᵢ, sᵢ; Λ, -1/8, 1/8)`, the pole bound (`centredPolePStarCoordBoundGen`) bounds
`|Y| ≤ C` there, the chart images have volume `≤ V`, so the integral is at most `C² V`. -/
theorem centredChartImageL2BoundGen (n : ℕ) (Φ : FiberFloorPack.{u} E (n - 2)) :
    CentredChartImageL2BoundStatementGen.{u} E n Φ := by
  intro hdim A X y s p B δ D hrows φ hφ U χ hch hflat ρ j
  have h100 : ∀ i, splittingStart (s i) (δ i) 1 ≤ s i - 100 := fun i =>
    splittingStart_le_sub_hundred (hrows.tol_pos i) (hrows.tol_le i)
  obtain ⟨Λ, hΛ⟩ := centredChartWindowPStarGen n hdim (fun i => X (φ i)) (fun i => s (φ i))
    (fun i => p (φ i)) U χ
    (fun i => fun t ht => hrows.regular (φ i) ⟨(h100 (φ i)).trans ht.1, ht.2⟩)
    (fun i => (hrows.kernel_start (φ i)).trans (h100 (φ i))) (fun i => hrows.pole_after (φ i))
    hch hflat ρ
  obtain ⟨C, hC⟩ := centredPolePStarCoordBoundGen n hdim A X y s p B δ hrows.tol_pos
    hrows.tol_tendsto hrows.tol_le hrows.regular hrows.kernel_start hrows.pole_after
    hrows.smooth hrows.heat hrows.entropy_lower hrows.centre_radius hrows.split hrows.static
    Λ j
  obtain ⟨V, hV⟩ := eventually_volume_chartImage_leGen hdim hch hflat ρ
  refine ⟨C ^ 2 * V, ?_⟩
  filter_upwards [hΛ, hφ.tendsto_atTop.eventually hC, hV, hch.2.1 _ (isCompact_closedBall
    (0 : EuclideanSpace ℝ (Fin n)) ρ)] with i hΛi hCi hVi hKU σ hσ
  have hmeas : MeasurableSet (χ i '' Metric.closedBall 0 ρ) :=
    ((isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) ρ).image_of_continuousOn
      ((hch.2.2 i).1.continuousOn.mono hKU)).isClosed.measurableSet
  have hpt : ∀ x ∈ χ i '' Metric.closedBall 0 ρ,
      ENNReal.ofReal (centredCoordsGen B y s p φ i j (s (φ i) + σ) x ^ 2) ≤
        ENNReal.ofReal (C ^ 2) := by
    rintro _ ⟨x, hx, rfl⟩
    have h := hCi (χ i x, s (φ i) + σ) (hΛi σ hσ x hx)
    refine ENNReal.ofReal_le_ofReal ?_
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) h 2
  calc ∫⁻ x in χ i '' Metric.closedBall 0 ρ,
        ENNReal.ofReal (centredCoordsGen B y s p φ i j (s (φ i) + σ) x ^ 2)
        ∂riemannianVolumeMeasure 𝓘(ℝ, E) (X (φ i)).data.M
          ((X (φ i)).data.S.base.metric (s (φ i) + σ))
      ≤ ∫⁻ _ in χ i '' Metric.closedBall 0 ρ, ENNReal.ofReal (C ^ 2)
        ∂riemannianVolumeMeasure 𝓘(ℝ, E) (X (φ i)).data.M
          ((X (φ i)).data.S.base.metric (s (φ i) + σ)) :=
        setLIntegral_mono' hmeas hpt
    _ = ENNReal.ofReal (C ^ 2) * riemannianVolumeMeasure 𝓘(ℝ, E) (X (φ i)).data.M
          ((X (φ i)).data.S.base.metric (s (φ i) + σ))
          (χ i '' Metric.closedBall 0 ρ) := setLIntegral_const _ _
    _ ≤ ENNReal.ofReal (C ^ 2) * ENNReal.ofReal V := by
        exact mul_le_mul_of_nonneg_left (hVi σ hσ) (by positivity)
    _ = ENNReal.ofReal (C ^ 2 * V) := (ENNReal.ofReal_mul (sq_nonneg C)).symm

/-! ## Dimension four -/

/-- **The n=4 `CentredChartImageL2BoundStatement` from the Gen proof**, at `n = 4` and the
floor pack `fiberFloorFour`, with `sᵢ = (zᵢ).time`. -/
theorem centredChartImageL2Bound_of_gen_four : CentredChartImageL2BoundStatement.{u} E := by
  intro hdim _ A X e y w T₀ L z p B δ D hδ hδt hδle hD hdet hreg hker hpole hsm hheat hent
    hrad hsplit hstat hfloor φ hφ U χ hch hflat ρ j
  exact centredChartImageL2BoundGen 4 fiberFloorFour hdim A X y (fun i => (z i).time) p B
    δ D (centredSplitRowsGen_four_of_fiber hδ hδt hδle hD hdet hreg hker hpole hsm hheat hent
      hrad hsplit hstat hfloor) φ hφ U χ hch hflat ρ j

end RicciFlow.Bamler.Structure
