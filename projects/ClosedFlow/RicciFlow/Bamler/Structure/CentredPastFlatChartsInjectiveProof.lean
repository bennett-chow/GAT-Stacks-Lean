/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CentredPastFlatLimitChartsProof
import DifferentialGeometry.Topology.Manifold.SubmersionOpenMap

/-! # `Γ = 1` for the past flat developing charts: open image proved, injectivity a child

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Lem_improve_rrm_10`,
TeX line 7145 (`HKThmNLC` forces `Γ = 1`). `CentredPastFlatChartsInjectiveStatement`
(child A1b of `CentredPastFlatLimitChartsProof.lean`) is closed here over one child.

* `isOpen_image_of_mfderiv_injective` (**proved**, generic): a `C¹` map from an open subset
  of `ℝ⁴` into a manifold modelled on a four-dimensional `E` whose differential is injective
  at every point has open image (the submersion open-map theorem, since injective and
  surjective agree in equal finite dimension).
* `FlatWindowConverges.eventually_mfderiv_injective` (**proved**): on every compact set the
  differentials `dχᵢ` are eventually injective, as `g(dχᵢ u, dχᵢ u)` is within `1/2` of
  `|u|² = 1` at the window time `-1/16`.
* `CentredDevelopingCharts.eventually_isOpen_image_ball` (**proved**): the open-image clause.
* child `CentredPastFlatChartsInjOnStatement`: the injectivity clause alone.
* `centredPastFlatChartsInjective_of_injOn`: the assembly.

No `hCharts`, Prop 17.3, Cor 17.2, `Unif`, `hOther`, Nash-transfer, `NoncollapsedRFLimit*`
or E2″ input is used; the proved part uses none of the row hypotheses.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open RicciFlow.Analysis.Manifold.Coarea RicciFlow.Geometry.Operator
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## Open image -/

/-- A `C¹` map from an open subset of `ℝ⁴` into a manifold modelled on a four-dimensional `E`
with injective differential at every point has open image. -/
theorem isOpen_image_of_mfderiv_injective {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
    (hdim : Module.finrank ℝ E = 4) {f : EuclideanSpace ℝ (Fin 4) → M}
    {V : Set (EuclideanSpace ℝ (Fin 4))} (hV : IsOpen V)
    (hf : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) 𝓘(ℝ, E) 1 f V)
    (hd : ∀ x ∈ V, Function.Injective (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) 𝓘(ℝ, E) f x)) :
    IsOpen (f '' V) := by
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = Module.finrank ℝ E := by
    rw [finrank_euclideanSpace_fin, hdim]
  have hs : ∀ x ∈ V,
      Function.Surjective (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) 𝓘(ℝ, E) f x) := by
    intro x hx
    have hfin' : Module.finrank ℝ (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) x) =
        Module.finrank ℝ (TangentSpace 𝓘(ℝ, E) (f x)) := hfin
    have : FiniteDimensional ℝ (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) x) :=
      inferInstanceAs (FiniteDimensional ℝ (EuclideanSpace ℝ (Fin 4)))
    have : FiniteDimensional ℝ (TangentSpace 𝓘(ℝ, E) (f x)) :=
      inferInstanceAs (FiniteDimensional ℝ E)
    exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin'
      (f := (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) 𝓘(ℝ, E) f x).toLinearMap)).mp (hd x hx)
  have h := (DifferentialGeometry.Topology.isOpenMap_of_mfderiv_surjective hf hV hs).1.isOpen_range
  rwa [range_domRestrict] at h

/-- **The differentials are eventually injective on compact sets.** At the window time
`-1/16`, `g(dχᵢ u, dχᵢ u)` is eventually within `1/2` of `|u|² = 1` for unit `u`. -/
theorem FlatWindowConverges.eventually_mfderiv_injective {X : ℕ → ClosedUnitRicciSource.{u} E}
    {S : ℕ → ℝ} {χ : ∀ i, EuclideanSpace ℝ (Fin 4) → (X i).data.M}
    (hflat : FlatWindowConverges X S χ (-1 / 8) (-1 / 16))
    (K : Set (EuclideanSpace ℝ (Fin 4))) (hK : IsCompact K) :
    ∀ᶠ i in atTop, ∀ x ∈ K,
      Function.Injective (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) 𝓘(ℝ, E) (χ i) x) := by
  obtain ⟨k0, hk0⟩ := hflat K hK 0 (1 / 2) (by norm_num)
  filter_upwards [eventually_ge_atTop k0] with i hi x hx
  rw [injective_iff_map_eq_zero]
  intro (v : EuclideanSpace ℝ (Fin 4)) hv
  by_contra hne
  set u : EuclideanSpace ℝ (Fin 4) := ‖v‖⁻¹ • v with hu_def
  have hvn : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hne
  have hun : ‖u‖ = 1 := by
    rw [hu_def, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hvn]
  have hdu : mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) 𝓘(ℝ, E) (χ i) x u = 0 := by
    have h : mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) 𝓘(ℝ, E) (χ i) x u =
        ‖v‖⁻¹ • mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) 𝓘(ℝ, E) (χ i) x v :=
      map_smul (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) 𝓘(ℝ, E) (χ i) x) ‖v‖⁻¹ v
    rw [h, hv, smul_zero]
  have hmem : ((-1 / 16 : ℝ), x, u, u) ∈ Icc (-1 / 8 : ℝ) (-1 / 16) ×ˢ
      (K ×ˢ (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1 ×ˢ
        Metric.closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1)) :=
    ⟨⟨by norm_num, le_rfl⟩, hx, by simp [hun], by simp [hun]⟩
  have key : ‖rowMetricCoord (X i).data.S.base.metric (S i) (χ i)
      (OpenPartialHomeomorph.refl (EuclideanSpace ℝ (Fin 4))) ((-1 / 16 : ℝ), x, u, u) -
        inner ℝ u u‖ ≤ 1 / 2 := by
    have h := hk0 i hi 0 le_rfl _ hmem
    rw [mapDerivNorm, norm_iteratedFDeriv_zero] at h
    exact h
  have hrow : rowMetricCoord (X i).data.S.base.metric (S i) (χ i)
      (OpenPartialHomeomorph.refl (EuclideanSpace ℝ (Fin 4))) ((-1 / 16 : ℝ), x, u, u) = 0 := by
    change ((X i).data.S.base.metric (S i + (-1 / 16 : ℝ))).inner (χ i x)
      (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) 𝓘(ℝ, E) (χ i) x u)
      (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) 𝓘(ℝ, E) (χ i) x u) = 0
    rw [hdu]
    simp
  rw [hrow, real_inner_self_eq_norm_sq, hun] at key
  norm_num at key

/-- **The open-image clause of `Γ = 1`.** For centred developing charts with flat window
convergence, on every ball `B(0, R)` the charts eventually have open image. -/
theorem CentredDevelopingCharts.eventually_isOpen_image_ball (hdim : Module.finrank ℝ E = 4)
    {X : ℕ → ClosedUnitRicciSource.{u} E} {p : ∀ i, (X i).data.M}
    {U : ℕ → Set (EuclideanSpace ℝ (Fin 4))}
    {χ : ∀ i, EuclideanSpace ℝ (Fin 4) → (X i).data.M} {S : ℕ → ℝ}
    (hdev : CentredDevelopingCharts X p U χ)
    (hflat : FlatWindowConverges X S χ (-1 / 8) (-1 / 16)) (R : ℝ) :
    ∀ᶠ i in atTop, IsOpen (χ i '' Metric.ball 0 R) := by
  filter_upwards [hdev.2.1 _ (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 4)) R),
    hflat.eventually_mfderiv_injective _
      (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 4)) R)] with i hU hinj
  have hsub : Metric.ball (0 : EuclideanSpace ℝ (Fin 4)) R ⊆ U i :=
    Metric.ball_subset_closedBall.trans hU
  exact isOpen_image_of_mfderiv_injective hdim Metric.isOpen_ball
    (((hdev.2.2 i).mono hsub).of_le (by exact_mod_cast le_top))
    fun x hx => hinj x (Metric.ball_subset_closedBall hx)

/-! ## The child -/

/-- **Child: injectivity of the developing charts** (`Lem_improve_rrm_10`, TeX line 7145,
`HKThmNLC`). The hypotheses of `CentredPastFlatChartsInjectiveStatement`; the conclusion is
its injectivity clause alone: for every `R`, eventually `χᵢ` is injective on `B(0, R)`.

*Why true.* Suppose not, along a further subsequence. By the `𝔽`-limit argument of lines
7101–7144 (which applies to every subsequence) the component of `ℛ_{(-3/2,-1)}` through the
limit of the centres is a constant flow on a flat `ℝ⁴/Γ`, and Bamler I `HKThmNLC` (only an
upper scalar curvature bound on the time-slice ball is needed) with `𝒩 ≥ -A` at the scale
`δᵢ⁻¹ → ∞` gives it positive asymptotic volume ratio, so `Γ = 1`. The charts are
`C²`-almost local isometries on large balls (window convergence of order `≥ 2`) centred at
`pᵢ`; through the smooth convergence on `ℛ` they converge to a local isometry `ℝ⁴ → ℝ⁴`,
hence an isometry, and uniform inverse-function bounds then give injectivity on `B(0, R)`
for large `i`. A fixed-size wrapped flat factor (`ℝ² × T²`) near `pᵢ` is excluded exactly
by this volume growth.

*Strictly smaller.* The open-image clause is dropped (proved in
`CentredDevelopingCharts.eventually_isOpen_image_ball`). -/
def CentredPastFlatChartsInjOnStatement (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] : Prop :=
  Module.finrank ℝ E = 4 → WorkingAssumptionStatement.{u} E 2 →
  ∀ (A : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E)
    (e : ℕ → E ≃L[ℝ] EuclideanSpace ℝ (Fin 4))
    (y : ∀ i, Fin 2 → ℝ → (X i).data.M → ℝ) (w : ∀ i, ℝ → (X i).data.M → ℝ≥0∞)
    (T₀ : ℕ → ℝ) (L : ℕ → ℝ≥0∞)
    (z : ∀ i, RegularTimeTwoScalarFiber (n := 2)
      (fun t => ((X i).data.S.base.metric t).transContinuousLinearEquiv (e i))
      (y i 0) (y i 1) (w i) (T₀ i) (L i))
    (p : ∀ i, (X i).data.M) (B : ℕ → Matrix (Fin 2) (Fin 2) ℝ) (δ D : ℕ → ℝ),
  (∀ i, 0 < δ i) → Tendsto δ atTop (𝓝 0) → (∀ i, δ i ≤ 1 / 100) →
  Tendsto D atTop atTop → (∀ i, (B i).det ≠ 0) →
  (∀ i, Icc (splittingStart (z i).time (δ i) 1) ((z i).time + 100) ⊆ (X i).domain.regular) →
  (∀ i, (X i).kernelStart ≤ splittingStart (z i).time (δ i) 1) →
  (∀ i, (z i).time + 100 ≤ (X i).time) →
  (∀ i j, ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞ (Function.uncurry (y i j))
    (Icc (splittingStart (z i).time (δ i) 1) ((z i).time + 1) ×ˢ univ)) →
  (∀ i j, ∀ s ∈ Icc (splittingStart (z i).time (δ i) 1) ((z i).time + 1), ∀ x,
    HasDerivWithinAt (fun s => y i j s x)
      (sliceLaplacian (X i).data.S.base.metric s (y i j s) x)
      (Icc (splittingStart (z i).time (δ i) 1) ((z i).time + 1)) s) →
  (∀ i, -A ≤ pointedNashEntropy (X i).data.S.base.metric (X i).kernel
    (splittingStart (z i).time (δ i) 1) (z i).time (p i)) →
  (∀ i, ENNReal.ofReal 1 ≤ curvatureRadius (X i).data.S (p i) (z i).time) →
  (∀ i, IsStrongSplittingMap (X i).data.S.base.metric (X i).kernel (z i).time (δ i) 1 (p i)
    (splittingLinearAction (B i) (poleShiftedCoordinates (y i) (z i).time (p i)))) →
  (∀ i, IsScaleNormalizedAlmostStatic (X i).data.S (X i).kernel (z i).time (δ i) 1 (p i)) →
  (∀ i, IntrinsicFiberFloorAt (X i) (e i) (y i) (w i) (T₀ i) (L i) (z i) (p i) (D i)) →
  ∀ (φ : ℕ → ℕ), StrictMono φ → ∀ (U : ℕ → Set (EuclideanSpace ℝ (Fin 4)))
    (χ : ∀ i, EuclideanSpace ℝ (Fin 4) → (X (φ i)).data.M),
  CentredDevelopingCharts (fun i => X (φ i)) (fun i => p (φ i)) U χ →
  FlatWindowConverges (fun i => X (φ i)) (fun i => (z (φ i)).time) χ (-1 / 8) (-1 / 16) →
    ∀ R : ℝ, ∀ᶠ i in atTop, InjOn (χ i) (Metric.ball 0 R)

/-! ## The assembly -/

/-- **`CentredPastFlatChartsInjectiveStatement` over the injectivity child.** The open-image
clause is `CentredDevelopingCharts.eventually_isOpen_image_ball`. -/
theorem centredPastFlatChartsInjective_of_injOn
    (hinj : CentredPastFlatChartsInjOnStatement.{u} E) :
    CentredPastFlatChartsInjectiveStatement.{u} E := by
  intro hdim hWA A X e y w T₀ L z p B δ D h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15
    φ hφ U χ hdev hflat R
  filter_upwards [hinj hdim hWA A X e y w T₀ L z p B δ D h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12
    h13 h14 h15 φ hφ U χ hdev hflat R, hdev.eventually_isOpen_image_ball hdim hflat R]
    with i h h'
  exact ⟨h, h'⟩

end RicciFlow.Bamler.Structure
