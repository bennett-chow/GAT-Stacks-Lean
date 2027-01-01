/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Compactness.Pointed.ExpandingFlatLimit
import RicciFlow.Geometry.Flow.RicciFlow.FlatStationary
import RicciFlow.Bamler.Volume.ExpandingEntropyNoncollapse
import RicciFlow.Geometry.Exponential.FlatEuclidean

/-!
# One stationary Euclidean model from expanding original entropy scales

Actual source curvature on expanding cylinders forces the same closed limit
to be flat. The actual Ricci equation then makes its metric stationary.
Original-reference entropy supplies all-radius volume growth, which gives
one pointed Euclidean diffeomorphism for every closed time slice.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold TopologicalSpace DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Integral.Measure
open DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy RicciFlow.Bamler.Volume
open RicciFlow.Geometry.Flow RicciFlow.Pseudolocality.Compactness
open scoped Manifold ContDiff Topology ENNReal

namespace RicciFlow.Bamler.Regularity
universe u uE uH
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
attribute [local instance] PointedRiemannianManifold.topology
  PointedRiemannianManifold.charted PointedRiemannianManifold.smooth
  PointedRiemannianManifold.t2 PointedRiemannianManifold.sigmaCompact
  PointedRiemannianManifold.t2TangentBundle
private local instance (P : PointedRiemannianManifold I) : MeasurableSpace P.M := borel P.M
private local instance (P : PointedRiemannianManifold I) : BorelSpace P.M := ⟨rfl⟩

/-- The SAME actual closed pointed flow limit is Euclidean by ONE pointed
map at every slice. Flatness, stationarity, injectivity, simple connectedness
and volume growth are all produced from the original source geometry.
Constructing the given geometric limit is a separate compactness task. -/
theorem exists_stationary_euclidean_model_of_expanding_entropy
    {X : PointedRiemannianSeq.{u, uE, uH} I}
    [∀ i, CompactSpace (X.obj i).M] [∀ i, ConnectedSpace (X.obj i).M]
    {g : ∀ i, ℝ → SmoothRiemannianMetric I (X.obj i).M}
    {T : ℝ} {hT : 0 < T} (L : ClosedPointedFlowLimit X g T hT)
    (J : ℕ → Set ℝ)
    (hflow : ∀ i, IsRicciFlowOn (g i) (J i))
    (hterminal : ∀ i, g i 0 = (X.obj i).metric)
    (K : ∀ i, KernelFunction (X.obj i).M)
    (hK : ∀ i, IsEvolvingHeatKernelOn (g i) (J i) (K i))
    {R : ℕ → ℝ} (hR : ∀ i, 0 < R i) (hRinf : Tendsto R atTop atTop)
    (hwindow : ∀ᶠ i in atTop, Icc (-(R i ^ 2)) 0 ⊆ J i)
    {Y : ℝ}
    (hN : ∀ᶠ i in atTop,
      -Y ≤ pointedNashEntropy (g i) (K i) (-(R i ^ 2)) 0 (X.obj i).basepoint)
    (hRm : ∀ᶠ i in atTop, ∀ t ∈ Icc (-(R i ^ 2)) 0,
      ∀ y ∈ riemannianBallOf (g i 0) (X.obj i).basepoint (R i),
        curvDerivNorm 0 (g i t) y ≤ (R i)⁻¹ ^ 2) :
    ∃ e : L.space.M ≃ₘ⟮I, 𝓘(ℝ, E)⟯ E,
      e L.space.basepoint = 0 ∧ ∀ t ∈ Icc (-T) 0,
        Diffeomorph.pullbackMetricCross euclideanMetric e = L.flow t := by
  let : ConnectedSpace L.space.M := L.connected
  have hB : Tendsto (fun i => (R i)⁻¹ ^ 2) atTop (𝓝 (0 : ℝ)) := by
    simpa only [Function.comp_apply, zero_pow (by decide : 2 ≠ 0)] using!
      (tendsto_inv_atTop_zero.comp hRinf).pow 2
  have hsmall : ∀ᶠ i in atTop, ∀ t ∈ Icc (-T) 0,
      ∀ x ∈ riemannianClosedBallOf (X.obj i).metric (X.obj i).basepoint (R i / 2),
        curvDerivNorm 0 (g i t) x ≤ (R i)⁻¹ ^ 2 := by
    filter_upwards [hRm, hRinf.eventually_ge_atTop (Real.sqrt T)] with i hi hRi
    have hTle : T ≤ R i ^ 2 := by
      nlinarith [Real.sq_sqrt hT.le, Real.sqrt_nonneg T]
    intro t ht x hx
    apply hi t ⟨by linarith [ht.1], ht.2⟩ x
    rw [hterminal]
    exact hx.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (hR i)).mpr (by linarith [hR i]))
  have hzero := L.curvature_zero_of_expanding_bounds
    (Filter.Tendsto.atTop_div_const (by norm_num : (0 : ℝ) < 2) hRinf) hB hsmall
  have hflat : ∀ t ∈ Icc (-T) 0, ∀ x : L.space.M,
      normSq0S (L.flow t) x 4 (metricRm04At (L.flow t) x) = 0 := by
    intro t ht x
    have hz := hzero t ht x
    change Real.sqrt (normSq0S (L.flow t) x 4 (metricRm04At (L.flow t) x)) = 0 at hz
    have hs := Real.sq_sqrt (normSq0S_nonneg (L.flow t) x 4 (metricRm04At (L.flow t) x))
    rw [hz, zero_pow (by decide : 2 ≠ 0)] at hs
    exact hs.symm
  let S : SolutionOn (I := I) (M := L.space.M)
      (RealTimeInterval.closed (-T) 0 (by linarith)) := { base.metric := L.flow }
  have heq := metric_eq_of_curvature_zero_on_closed_interval S L.solution
    (a := -T) (b := 0) (fun _ ht => ht) (fun _ ht => ht) hflat
  have hstationary : ∀ t ∈ Icc (-T) 0, L.flow t = L.space.metric := by
    intro t ht
    exact (heq t ht 0 ⟨by linarith, le_rfl⟩).trans L.terminal
  have hflat0 : ∀ x : L.space.M,
      normSq0S L.space.metric x 4 (metricRm04At L.space.metric x) = 0 := by
    simpa only [L.terminal] using hflat 0 ⟨by linarith, le_rfl⟩
  have hterminalRm : ∀ᶠ i in atTop,
      ∀ y ∈ riemannianBallOf (g i 0) (X.obj i).basepoint (R i),
        curvDerivNorm 0 (g i 0) y ≤ (R i)⁻¹ ^ 2 :=
    hRm.mono fun i hi => hi 0 ⟨neg_nonpos.mpr (sq_nonneg _), le_rfl⟩
  have hvol := basepoint_volume_lower_of_expanding_entropy_scale L.strictMono L.maps
    L.metricConvergence L.canonical L.complete g J hflow hterminal K hK
    hR hRinf hwindow hN hterminalRm
  obtain ⟨e, he, hmetric⟩ :=
    RicciFlow.Geometry.Exponential.exists_pointed_euclidean_diffeomorph_of_flat_volume_growth
      L.space.metric ⟨L.complete.complete⟩ hflat0 L.space.basepoint
      (mul_pos (noncollapseVolumeConstant_pos _) (Real.exp_pos (-Y))) hvol
  exact ⟨e, he, fun t ht => hmetric.trans (hstationary t ht).symm⟩

end RicciFlow.Bamler.Regularity
