/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CentredFlatCoreProof
import RicciFlow.Bamler.Structure.ConeLimitRowSliceRicciFlat
import RicciFlow.Bamler.MetricFlow.Lemma923ChartCarrier
import RicciFlow.Geometry.Metric.EuclideanFlat
import DifferentialGeometry.Geometry.Measure.Area.ManifoldEuclidean
import DifferentialGeometry.Geometry.Metric.Comparison.BufferedEmbedding
import RicciFlow.Geometry.Comparison.Isoperimetry.ChartTransfer
import RicciFlow.Geometry.Comparison.Isoperimetry.EuclideanC1

/-! # The two geometric leaves of the flat core

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Lem_improve_rrm_10`
(TeX lines 7146–7147). Two children of `CentredFlatCoreProof`:

* `flatFourModelStatement` (line 7146, proved): flat `ℝ⁴` in every universe, realised as
  `ULift.{u} ℝ⁴` with `uliftChartedSpace` and the pulled-back Euclidean metric.
* `chartsInitialGeometry_of_children` (line 7147): `ChartsInitialGeometryStatement` over two
  children, `ChartsControlledChartStatement` (bi-Lipschitz partial diffeomorphisms about the
  chart images) and `ChartsScalarVanishStatement` (`R → 0` uniformly at the chart images).
  The assembly proves the ball containment (`riemannianBallOf_subset_image_ball_of_buffered`),
  the isoperimetric transfer (`almostEuclideanOn_of_controlled_chart` with the sharp
  Euclidean inequality `euclideanC1Isoperimetric`) and the scalar floor.
-/

set_option autoImplicit false

noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy RicciFlow.Analysis.Matrix
open RicciFlow.Analysis.Manifold.Coarea RicciFlow.Geometry.Operator
open RicciFlow.Geometry.ModelChange
open RicciFlow.Analysis.Parabolic RicciFlow.Analysis.Heat.Evolving.Pseudolocality
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected

/-! ## Flat `ℝ⁴` in every universe -/

section FlatModel

open DifferentialGeometry.Topology

attribute [local instance] uliftChartedSpace isManifold_ulift

/-- The linear map `(a, b) ↦ (a₀, a₁, b₀, b₁)` from `ℝ² × ℝ²` to `ℝ⁴`. -/
def splitPlaneLinear : (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) →ₗ[ℝ]
    EuclideanSpace ℝ (Fin 4) where
  toFun z := WithLp.toLp 2 ![z.1 0, z.1 1, z.2 0, z.2 1]
  map_add' a b := by ext i; fin_cases i <;> simp
  map_smul' c a := by ext i; fin_cases i <;> simp

/-- `(a, b) ↦ (a₀, a₁, b₀, b₁)` as a continuous linear map. -/
def splitPlane : (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) →L[ℝ]
    EuclideanSpace ℝ (Fin 4) where
  toLinearMap := splitPlaneLinear
  cont := splitPlaneLinear.continuous_of_finiteDimensional

theorem splitPlane_apply (z : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :
    splitPlane z = WithLp.toLp 2 ![z.1 0, z.1 1, z.2 0, z.2 1] :=
  rfl

/-- The inverse of `splitPlane`. -/
def unsplitPlane (w : EuclideanSpace ℝ (Fin 4)) :
    EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) :=
  (WithLp.toLp 2 ![w 0, w 1], WithLp.toLp 2 ![w 2, w 3])

theorem splitPlane_unsplitPlane (w : EuclideanSpace ℝ (Fin 4)) :
    splitPlane (unsplitPlane w) = w := by
  ext i; fin_cases i <;> rfl

theorem unsplitPlane_splitPlane (z : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :
    unsplitPlane (splitPlane z) = z := by
  refine Prod.ext ?_ ?_ <;> (ext i; fin_cases i <;> rfl)

theorem splitPlane_injective : Function.Injective splitPlane :=
  Function.LeftInverse.injective unsplitPlane_splitPlane

theorem splitPlane_apply_snd (z : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2))
    (a : Fin 2) : splitPlane z ⟨a.1 + 2, by omega⟩ = z.2 a := by
  fin_cases a <;> rfl

theorem inner_splitPlane_snd (v w : EuclideanSpace ℝ (Fin 2)) :
    inner ℝ (splitPlane (0, v)) (splitPlane (0, w)) = inner ℝ v w := by
  simp [splitPlane_apply, PiLp.inner_apply, Fin.sum_univ_four, Fin.sum_univ_two]

theorem inner_splitPlane_fst_snd (v w : EuclideanSpace ℝ (Fin 2)) :
    inner ℝ (splitPlane (v, 0)) (splitPlane (0, w)) = 0 := by
  simp [splitPlane_apply, PiLp.inner_apply, Fin.sum_univ_four]

/-- The charts of `ULift ℝ⁴` invert `ULift.down`. -/
theorem ulift_atlas_symm {c : OpenPartialHomeomorph (ULift.{u} (EuclideanSpace ℝ (Fin 4)))
      (EuclideanSpace ℝ (Fin 4))}
    (hc : c ∈ atlas (EuclideanSpace ℝ (Fin 4)) (ULift.{u} (EuclideanSpace ℝ (Fin 4)))) :
    (c.symm : EuclideanSpace ℝ (Fin 4) → ULift.{u} (EuclideanSpace ℝ (Fin 4))) = ULift.up := by
  obtain ⟨a, ha, b, hb, rfl⟩ := hc
  have ha' : a = (Homeomorph.ulift.{u} (X := EuclideanSpace ℝ (Fin 4))).toOpenPartialHomeomorph :=
    ha
  have hb' : b = OpenPartialHomeomorph.refl (EuclideanSpace ℝ (Fin 4)) := hb
  subst ha' hb'
  rfl

/-- The Euclidean metric on `ULift ℝ⁴`. -/
def flatFourMetric : SmoothRiemannianMetric (𝓡 4) (ULift.{u} (EuclideanSpace ℝ (Fin 4))) :=
  RicciFlow.Geometry.uliftMetric (DifferentialGeometry.euclideanMetric
    (E := EuclideanSpace ℝ (Fin 4)))

theorem flatFourMetric_inner (x : ULift.{u} (EuclideanSpace ℝ (Fin 4)))
    (v w : TangentSpace (𝓡 4) x) :
    flatFourMetric.inner x v w = @inner ℝ (EuclideanSpace ℝ (Fin 4)) _ v w := by
  rw [flatFourMetric, RicciFlow.Geometry.uliftMetric_inner]
  rfl

theorem flatFourMetric_edist (a c : ULift.{u} (EuclideanSpace ℝ (Fin 4))) :
    riemannianEDistOf flatFourMetric a c = edist a.down c.down := by
  rw [flatFourMetric, RicciFlow.Geometry.riemannianEDistOf_uliftMetric]
  exact DifferentialGeometry.Geometry.riemannianEDistOf_standardEuclideanMetric _ _

theorem flatFourMetric_rm (x : ULift.{u} (EuclideanSpace ℝ (Fin 4))) :
    metricRm04At flatFourMetric x = 0 :=
  RicciFlow.Geometry.Metric.metricRm04At_eq_zero_of_euclidean_pullback flatFourMetric
    (uliftDiffeomorph (𝓡 4) (EuclideanSpace ℝ (Fin 4))).symm rfl x

theorem flatFourMetric_ricci (x : ULift.{u} (EuclideanSpace ℝ (Fin 4))) :
    metricRicciAt flatFourMetric x = 0 := by
  refine metricRicciAt_eq_zero_of_basis _ x (ContinuousLinearMap.id ℝ _) (fun _ _ h => h)
    (Module.finBasis ℝ _) fun l m => ?_
  rw [flatFourMetric, RicciFlow.Geometry.uliftMetric]
  exact (DifferentialGeometry.Geometry.Curvature.ricciTensor_pullbackMetricCross _ _ x _ _).trans
    (DifferentialGeometry.Geometry.euclideanMetric_ricciTensor _ _ _)

/-- `splitPlane` on `ℝ^{4-2} × ℝ²`. -/
def splitPlane' : (EuclideanSpace ℝ (Fin (4 - 2)) × EuclideanSpace ℝ (Fin 2)) →L[ℝ]
    EuclideanSpace ℝ (Fin 4) :=
  splitPlane

/-- The splitting map `z ↦ ULift.up (splitPlane z)`. -/
def flatSplit (z : EuclideanSpace ℝ (Fin (4 - 2)) × EuclideanSpace ℝ (Fin 2)) :
    ULift.{u} (EuclideanSpace ℝ (Fin 4)) :=
  ULift.up (splitPlane' z)

theorem hasMFDerivAt_flatSplit (z : EuclideanSpace ℝ (Fin (4 - 2)) × EuclideanSpace ℝ (Fin 2)) :
    HasMFDerivAt 𝓘(ℝ, EuclideanSpace ℝ (Fin (4 - 2)) × EuclideanSpace ℝ (Fin 2)) (𝓡 4)
      flatSplit.{u} z splitPlane' := by
  have h : HasMFDerivAt (𝓡 4) (𝓡 4)
      (ULift.up : EuclideanSpace ℝ (Fin 4) → ULift.{u} (EuclideanSpace ℝ (Fin 4)))
      (splitPlane' z) (ContinuousLinearMap.id ℝ _) :=
    hasMFDerivAt_ulift_up _ _ _
  exact (h.comp z (splitPlane'.hasMFDerivAt (x := z))).congr_mfderiv
    (ContinuousLinearMap.id_comp _)

theorem mfderiv_flatSplit (z : EuclideanSpace ℝ (Fin (4 - 2)) × EuclideanSpace ℝ (Fin 2)) :
    mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (4 - 2)) × EuclideanSpace ℝ (Fin 2)) (𝓡 4)
      flatSplit.{u} z = splitPlane' :=
  (hasMFDerivAt_flatSplit z).mfderiv

theorem contMDiff_flatSplit :
    ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin (4 - 2)) × EuclideanSpace ℝ (Fin 2)) (𝓡 4) ∞
      flatSplit.{u} := by
  have h : ContMDiff (𝓡 4) (𝓡 4) ∞
      (ULift.up : EuclideanSpace ℝ (Fin 4) → ULift.{u} (EuclideanSpace ℝ (Fin 4))) :=
    (uliftDiffeomorph (𝓡 4) (EuclideanSpace ℝ (Fin 4))).contMDiff
  exact h.comp splitPlane'.contDiff.contMDiff

theorem isClosed_flatFiber (b : ULift.{u} (EuclideanSpace ℝ (Fin 4))) :
    IsClosed {z : ULift.{u} (EuclideanSpace ℝ (Fin 4)) |
      ∀ a, flatCoordinate ULift.down a z = flatCoordinate ULift.down a b} := by
  have hc : Continuous fun z : ULift.{u} (EuclideanSpace ℝ (Fin 4)) =>
      fun a : Fin 2 => flatCoordinate ULift.down a z :=
    continuous_pi fun a =>
      (EuclideanSpace.proj (𝕜 := ℝ) (⟨a.1 + 2, by omega⟩ : Fin 4)).continuous.comp
        continuous_uliftDown
  have h := isClosed_eq hc (continuous_const (y := fun a => flatCoordinate ULift.down a b))
  simpa only [funext_iff] using h

theorem flat_fiber_complete (b : ULift.{u} (EuclideanSpace ℝ (Fin 4)))
    (x : ℕ → ULift.{u} (EuclideanSpace ℝ (Fin 4)))
    (hx : ∀ j, x j ∈ connectedComponentIn
      {z | ∀ a, flatCoordinate ULift.down a z = flatCoordinate ULift.down a b} b)
    (hC : ∀ η : ℝ, 0 < η → ∃ N, ∀ i ≥ N, ∀ j ≥ N,
      riemannianEDistOf flatFourMetric (x i) (x j) < ENNReal.ofReal η) :
    ∃ xlim ∈ connectedComponentIn
      {z | ∀ a, flatCoordinate ULift.down a z = flatCoordinate ULift.down a b} b,
      Tendsto x atTop (𝓝 xlim) := by
  have hcauchy : CauchySeq fun j => (x j).down := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := hC ε hε
    refine ⟨N, fun m hm n hn => ?_⟩
    have h := hN m hm n hn
    rwa [flatFourMetric_edist, edist_lt_ofReal] at h
  obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hlim : Tendsto x atTop (𝓝 (ULift.up y)) := (continuous_uliftUp.tendsto y).comp hy
  have hb : b ∈ {z | ∀ a, flatCoordinate ULift.down a z = flatCoordinate ULift.down a b} :=
    fun a => rfl
  have hcl := (isPreconnected_connectedComponentIn.closure).subset_connectedComponentIn
      (subset_closure (mem_connectedComponentIn hb))
      (closure_minimal (connectedComponentIn_subset _ _) (isClosed_flatFiber b))
  exact ⟨_, hcl (mem_closure_of_tendsto hlim (Eventually.of_forall hx)), hlim⟩

/-- **Flat `ℝ⁴` in every universe** (TeX line 7146). -/
theorem flatFourModelStatement : FlatFourModelStatement.{u} := by
  refine ⟨{ carrier := ULift.{u} (EuclideanSpace ℝ (Fin 4))
            metric := flatFourMetric
            toEuclidean := ULift.down
            toEuclidean_smooth := (uliftDiffeomorph (𝓡 4) _).symm.contMDiff
            origin := ULift.up 0
            origin_spec := rfl
            atlas_symm := fun c hc z => by rw [ulift_atlas_symm hc]
            metric_coord := fun c hc => ?_
            ricci_flat := flatFourMetric_ricci
            local_split := fun x => ?_
            fiber_complete := flat_fiber_complete
            fiber_curvature := fun b x _ z _ => ?_ }⟩
  · funext q
    simp only [limitMetricCoord]
    rw [ulift_atlas_symm hc, mfderiv_ulift_up]
    exact flatFourMetric_inner _ _ _
  · refine ⟨univ, isOpen_univ, flatSplit, contMDiff_flatSplit.contMDiffOn,
      fun z _ z' _ h => splitPlane_injective (congrArg ULift.down h), ?_, ?_, ?_, ?_, ?_, ?_⟩
    · have himg : flatSplit.{u} '' univ = univ :=
        eq_univ_of_forall fun w => ⟨unsplitPlane w.down, mem_univ _,
          congrArg ULift.up (splitPlane_unsplitPlane w.down)⟩
      rw [himg]
      exact isOpen_univ
    · exact ⟨unsplitPlane x.down, mem_univ _, congrArg ULift.up (splitPlane_unsplitPlane x.down)⟩
    · intro z _
      rw [mfderiv_flatSplit]
      exact splitPlane_injective
    · intro z _ a
      exact splitPlane_apply_snd z a
    · intro z _ v w
      rw [mfderiv_flatSplit, flatFourMetric_inner, flatFourMetric_inner]
      exact ⟨inner_splitPlane_snd v.2 w.2, inner_splitPlane_fst_snd v.1 w.2⟩
    · intro z _ z' _ _ v w
      rw [mfderiv_flatSplit, mfderiv_flatSplit, flatFourMetric_inner, flatFourMetric_inner]
      rfl
  · rw [flatFourMetric_rm, (normSq0S_eq_zero_iff _ _ _ _).mpr rfl, Real.sqrt_zero]
    norm_num

end FlatModel

/-! ## Almost-Euclidean balls at the chart images -/

section ChartsInitial

open RicciFlow.Geometry.Comparison.Isoperimetry

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Child A: controlled charts at the chart images** (TeX line 7147, first half). Under
chart convergence to `ℝ⁴`, for every distortion `η > 0`, radius `R > 0` and compact `K`,
eventually for every `x ∈ K` there is a smooth partial diffeomorphism `Φ` from the Euclidean
ball `B(0, R)` of `ℝ^{dim E}` into the model-changed time-`T i` slice, with `Φ 0 = ψ i x`,
image in `ψ i (B̄(x, R))`, and `(1 - η)² |v|² ≤ |dΦ v|² ≤ (1 + η)² |v|²`.

*Why true.* Take `Φ z = ψ i (x + ι z)` with `ι : ℝ^{dim E} ≃ ℝ⁴` the coordinate isometry
(`dim E = 4`). For large `i`, `B̄(K, R) ⊆ U i` (exhaustion), `ψ i` is smooth and injective
there, and the coefficients `g(dψ eₐ, dψ e_b)` are within `ε` of `δ_ab` on `B̄(K, R)`
(`C⁰` part of the convergence), so `|dψ v|² = |v|² + O(ε)|v|²`; this gives the bounds and an
injective differential, so by the inverse function theorem the injective local
diffeomorphism `ψ i` restricts to a partial diffeomorphism of `B(x, R)` onto its open
image. Source: standard Cheeger–Gromov chart facts. -/
def ChartsControlledChartStatement (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] : Prop :=
  Module.finrank ℝ E = 4 →
  ∀ (X : ℕ → ClosedUnitRicciSource.{u} E) (T : ℕ → ℝ) (p : ∀ i, (X i).data.M)
    (U : ℕ → Set (EuclideanSpace ℝ (Fin 4)))
    (ψ : ∀ i, EuclideanSpace ℝ (Fin 4) → (X i).data.M),
  EuclideanChartsConverge X 4 T p U ψ →
  ∀ η : ℝ, 0 < η → ∀ R : ℝ, 0 < R → ∀ K : Set (EuclideanSpace ℝ (Fin 4)), IsCompact K →
    ∀ᶠ i in atTop, ∀ x ∈ K,
      ∃ Φ : PartialDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))
          (𝓡 (Module.finrank ℝ E)) (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))
          (ModelChanged E (X i).data.M) ∞,
        Φ.source = Metric.ball 0 R ∧ Φ 0 = (ψ i x : ModelChanged E (X i).data.M) ∧
        (∀ z ∈ Φ.source, ∃ w ∈ Metric.closedBall x R,
          Φ z = (ψ i w : ModelChanged E (X i).data.M)) ∧
        ∀ z ∈ Φ.source, ∀ v : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)),
          (1 - η) ^ 2 * ‖v‖ ^ 2 ≤
            (modelChangedMetric ((X i).data.S.base.metric (T i))).inner (Φ z)
              (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))
                (𝓡 (Module.finrank ℝ E)) Φ z v)
              (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))
                (𝓡 (Module.finrank ℝ E)) Φ z v) ∧
          (modelChangedMetric ((X i).data.S.base.metric (T i))).inner (Φ z)
              (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))
                (𝓡 (Module.finrank ℝ E)) Φ z v)
              (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))
                (𝓡 (Module.finrank ℝ E)) Φ z v) ≤ (1 + η) ^ 2 * ‖v‖ ^ 2

/-- **Child B: the scalar curvature vanishes in the limit at the chart images** (TeX line
7147, second half). Under chart convergence to `ℝ⁴`, for every `ε > 0` and compact `K`,
eventually `|R_{g_i(T i)}(ψ i x)| ≤ ε` for all `x ∈ K`.

*Why true.* At `ψ i x` the scalar curvature is `scalarJet` of the two-jet at `x` of the
pulled-back Gram matrix `g(dψ eₐ, dψ e_b)` (`metricScalarAt_eq_scalarJet`, for the injective
local diffeomorphism `ψ i` on `U i ⊇ K`). By `C²` convergence these two-jets converge to the
constant identity jet uniformly on `K`; `scalarJet` is continuous there
(`contDiffAt_scalarJet`) with value `0`. Source: the pointwise version is
`rowChartScalarConvergenceRows` (`ConeLimitChartScalar`). -/
def ChartsScalarVanishStatement (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] : Prop :=
  Module.finrank ℝ E = 4 →
  ∀ (X : ℕ → ClosedUnitRicciSource.{u} E) (T : ℕ → ℝ) (p : ∀ i, (X i).data.M)
    (U : ℕ → Set (EuclideanSpace ℝ (Fin 4)))
    (ψ : ∀ i, EuclideanSpace ℝ (Fin 4) → (X i).data.M),
  EuclideanChartsConverge X 4 T p U ψ →
  ∀ ε : ℝ, 0 < ε → ∀ K : Set (EuclideanSpace ℝ (Fin 4)), IsCompact K →
    ∀ᶠ i in atTop, ∀ x ∈ K,
      |metricScalarAt ((X i).data.S.base.metric (T i)) (ψ i x)| ≤ ε

/-- The scalar curvature is unchanged by the model change. -/
theorem metricScalarAt_modelChanged {M : Type u} [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M] (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (y : ModelChanged E M) :
    metricScalarAt (modelChangedMetric g) y = metricScalarAt g (y : M) := by
  rw [modelChangedMetric, Diffeomorph.pullbackMetricCross_eq_localPullMetric]
  exact metricScalarAt_localPull g _ (modelChangeDiffeomorph E M).isLocalDiffeomorph y

/-- Riemannian balls of the Euclidean metric are metric balls. -/
theorem riemannianBallOf_euclideanMetric {n : ℕ} (a : EuclideanSpace ℝ (Fin n)) (ρ : ℝ) :
    riemannianBallOf (DifferentialGeometry.euclideanMetric (E := EuclideanSpace ℝ (Fin n)))
      a ρ = Metric.ball a ρ := by
  ext y
  change riemannianEDistOf (DifferentialGeometry.Geometry.standardEuclideanMetric _) a y <
    ENNReal.ofReal ρ ↔ _
  rw [DifferentialGeometry.Geometry.riemannianEDistOf_standardEuclideanMetric,
    edist_lt_ofReal, Metric.mem_ball, dist_comm]

/-- Closed Riemannian balls of the Euclidean metric are closed metric balls. -/
theorem riemannianClosedBallOf_euclideanMetric' {n : ℕ} (a : EuclideanSpace ℝ (Fin n))
    {ρ : ℝ} (hρ : 0 ≤ ρ) :
    riemannianClosedBallOf
      (DifferentialGeometry.euclideanMetric (E := EuclideanSpace ℝ (Fin n))) a ρ =
      Metric.closedBall a ρ := by
  ext y
  change riemannianEDistOf (DifferentialGeometry.Geometry.standardEuclideanMetric _) a y ≤
    ENNReal.ofReal ρ ↔ _
  rw [DifferentialGeometry.Geometry.riemannianEDistOf_standardEuclideanMetric,
    edist_le_ofReal hρ, Metric.mem_closedBall, dist_comm]

/-- **Charts give almost-Euclidean balls** (TeX line 7147), over the two children. -/
theorem chartsInitialGeometry_of_children (hA : ChartsControlledChartStatement.{u} E)
    (hB : ChartsScalarVanishStatement.{u} E) : ChartsInitialGeometryStatement.{u} E := by
  intro hn X T p U ψ hconv δ hδ r hr K hK
  have hδ'0 : 0 < min δ (1 / 2) := lt_min hδ (by norm_num)
  have hδ'1 : min δ (1 / 2) < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have hδ'δ : min δ (1 / 2) ≤ δ := min_le_left _ _
  obtain ⟨η, hη, hη1, hloss⟩ := exists_isoperimetric_chart_error (Module.finrank ℝ E) hδ'0 hδ'1
  have hlam0 : 0 < min η (1 / 2) := lt_min hη (by norm_num)
  have hlamη : min η (1 / 2) ≤ η := min_le_left _ _
  have hlam2 : min η (1 / 2) ≤ 1 / 2 := min_le_right _ _
  have hAev := hA hn X T p U ψ hconv (min η (1 / 2)) hlam0 (3 * r) (by positivity) K hK
  have hBev := hB hn X T p U ψ hconv (1 / r ^ 2) (by positivity)
    (Metric.cthickening (3 * r) K) hK.cthickening
  filter_upwards [hAev, hBev] with i hAi hBi x hx
  obtain ⟨Φ, hsrc, h0, himg, hmet⟩ := hAi x hx
  have hsub : Metric.closedBall (0 : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) (2 * r) ⊆
      Φ.source := by
    rw [hsrc]
    exact Metric.closedBall_subset_ball (by linarith)
  have h2r : (0 : ℝ) ≤ 2 * r := by positivity
  have hcpt : IsCompact (riemannianClosedBallOf
      (DifferentialGeometry.euclideanMetric
        (E := EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))) 0 (2 * r)) := by
    rw [riemannianClosedBallOf_euclideanMetric' _ h2r]
    exact isCompact_closedBall _ _
  have hsrc' : riemannianClosedBallOf
      (DifferentialGeometry.euclideanMetric
        (E := EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))) 0 (2 * r) ⊆ Φ.source := by
    rw [riemannianClosedBallOf_euclideanMetric' _ h2r]
    exact hsub
  have hlower : ∀ z ∈ riemannianClosedBallOf
      (DifferentialGeometry.euclideanMetric
        (E := EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))) 0 (2 * r),
      ∀ v : TangentSpace (𝓡 (Module.finrank ℝ E)) z,
      (1 - min η (1 / 2)) ^ 2 * (DifferentialGeometry.euclideanMetric
          (E := EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))).inner z v v ≤
        (modelChangedMetric ((X i).data.S.base.metric (T i))).inner (Φ z)
          (mfderiv (𝓡 (Module.finrank ℝ E)) (𝓡 (Module.finrank ℝ E)) Φ z v)
          (mfderiv (𝓡 (Module.finrank ℝ E)) (𝓡 (Module.finrank ℝ E)) Φ z v) := by
    intro z hz v
    have h := (hmet z (hsrc' hz) v).1
    have hv : (DifferentialGeometry.euclideanMetric
        (E := EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))).inner z v v =
        @norm (EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) _ v ^ 2 :=
      real_inner_self_eq_norm_sq (show EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) from v)
    rw [hv]
    exact h
  have hb := DifferentialGeometry.riemannianBallOf_subset_image_ball_of_buffered
    (DifferentialGeometry.euclideanMetric (E := EuclideanSpace ℝ (Fin (Module.finrank ℝ E))))
    (modelChangedMetric ((X i).data.S.base.metric (T i))) Φ 0 (by linarith) hcpt hsrc' hlower
  have hball : riemannianBallOf (modelChangedMetric ((X i).data.S.base.metric (T i)))
      (ψ i x : ModelChanged E (X i).data.M) r ⊆ Φ '' Metric.closedBall 0 (2 * r) := by
    intro y hy
    have hy' : y ∈ riemannianBallOf (modelChangedMetric ((X i).data.S.base.metric (T i)))
        (Φ 0) ((1 - min η (1 / 2)) * (2 * r)) := by
      rw [h0]
      exact riemannianBallOf_mono _ _ (by nlinarith) hy
    obtain ⟨z, hz, rfl⟩ := hb hy'
    rw [riemannianBallOf_euclideanMetric] at hz
    exact ⟨z, Metric.ball_subset_closedBall hz, rfl⟩
  have hC : IsCompact (Φ '' Metric.closedBall 0 (2 * r)) :=
    (isCompact_closedBall _ _).image_of_continuousOn
      (Φ.contMDiffOn_toFun.continuousOn.mono hsub)
  have hCT : Φ '' Metric.closedBall 0 (2 * r) ⊆ Φ.target := by
    rintro _ ⟨z, hz, rfl⟩
    exact Φ.map_source' (hsub hz)
  have hcl := closure_minimal hball hC.isClosed
  have hKc := hC.of_isClosed_subset isClosed_closure hcl
  have hmetη : ∀ z ∈ Φ.source, ∀ v : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)),
      (1 - η) ^ 2 * ‖v‖ ^ 2 ≤
        (modelChangedMetric ((X i).data.S.base.metric (T i))).inner (Φ z)
          (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))
            (𝓡 (Module.finrank ℝ E)) Φ z v)
          (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))
            (𝓡 (Module.finrank ℝ E)) Φ z v) ∧
      (modelChangedMetric ((X i).data.S.base.metric (T i))).inner (Φ z)
          (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))
            (𝓡 (Module.finrank ℝ E)) Φ z v)
          (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))
            (𝓡 (Module.finrank ℝ E)) Φ z v) ≤ (1 + η) ^ 2 * ‖v‖ ^ 2 := by
    intro z hz v
    obtain ⟨h1, h2⟩ := hmet z hz v
    have e1 : (1 - η) ^ 2 ≤ (1 - min η (1 / 2)) ^ 2 :=
      pow_le_pow_left₀ (by linarith) (by linarith) 2
    have e2 : (1 + min η (1 / 2)) ^ 2 ≤ (1 + η) ^ 2 :=
      pow_le_pow_left₀ (by linarith) (by linarith) 2
    exact ⟨le_trans (mul_le_mul_of_nonneg_right e1 (sq_nonneg _)) h1,
      le_trans h2 (mul_le_mul_of_nonneg_right e2 (sq_nonneg _))⟩
  have hAE := almostEuclideanOn_of_controlled_chart (euclideanC1Isoperimetric (by omega))
    (modelChangedMetric ((X i).data.S.base.metric (T i))) Φ hη hη1 hmetη hloss hKc
    (hcl.trans hCT)
  refine ⟨fun y hy => ?_, fun Ω h1 h2 h3 h4 => ?_⟩
  · obtain ⟨z, hz, rfl⟩ := hball hy
    obtain ⟨w, hw, hwz⟩ := himg z (hsub hz)
    have hwK : w ∈ Metric.cthickening (3 * r) K :=
      Metric.mem_cthickening_of_dist_le w x (3 * r) K hx (Metric.mem_closedBall.mp hw)
    have hs := hBi w hwK
    have he := metricScalarAt_modelChanged ((X i).data.S.base.metric (T i))
      (ψ i w : ModelChanged E (X i).data.M)
    rw [hwz, he]
    linarith [(abs_le.mp hs).1]
  · have hiso := hAE Ω h1 h2 h3 h4
    unfold IsoperimetricInequality at hiso ⊢
    exact le_trans (by gcongr) hiso

end ChartsInitial

end RicciFlow.Bamler.Structure
