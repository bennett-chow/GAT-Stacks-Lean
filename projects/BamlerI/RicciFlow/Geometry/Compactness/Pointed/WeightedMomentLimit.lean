/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.ForwardDistance
import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.Volume

/-!
# Nonnegative second moments on the same pointed limit

Actual canonical metric convergence gives full convergence of basepoint
distances. Local weighted volume convergence and compact exhaustion transfer
an eventual global moment budget to the same limit density. No uniform
integrability of the second-moment tails, replacement subsequence, or weak
convergence premise is required. All moments remain extended nonnegative
integrals, including when an arbitrary density has infinite moment.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold TopologicalSpace DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Integral.Measure
open DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions
open scoped Manifold ContDiff Topology ENNReal

namespace DifferentialGeometry.CheegerGromovCompactness

universe u uE uH
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [CompleteSpace E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]

attribute [local instance] PointedRiemannianManifold.topology
  PointedRiemannianManifold.charted PointedRiemannianManifold.smooth
  PointedRiemannianManifold.t2 PointedRiemannianManifold.sigmaCompact
private local instance (P : PointedRiemannianManifold I) : MeasurableSpace P.M := borel P.M
private local instance (P : PointedRiemannianManifold I) : BorelSpace P.M := ⟨rfl⟩

/-- A global extended second-moment budget passes to the SAME pointed density
limit. Distances and volumes use the respective actual metrics. Local density
bounds and convergence are enough; no second-moment tail estimate is assumed. -/
theorem PointedRiemannianConvergenceMaps.lintegral_distance_sq_mul_le_of_eventually
    {X : PointedRiemannianSeq.{u, uE, uH} I}
    [∀ i, PreconnectedSpace (X.obj i).M]
    {P : PointedRiemannianManifold.{u, uE, uH} I} [PreconnectedSpace P.M]
    {phi : ℕ → ℕ} (Phi : PointedRiemannianConvergenceMaps X P phi)
    (C : MetricConvergenceData Phi)
    (hcanonical : ∀ i, C.domain i = CanonicalMetricCompactness.canonicalSourceData Phi i)
    (hcomplete : MetricComplete P)
    (fs : ∀ i, (X.obj i).M → ℝ≥0∞) (hmeas : ∀ i, Measurable (fs i))
    {f : P.M → ℝ≥0∞}
    (hbound : ∀ K : Set P.M, IsCompact K → ∃ B : ℝ≥0∞, B ≠ ⊤ ∧
      ∀ᶠ i in atTop, ∀ x ∈ K, fs (phi i) (Phi.map i x) ≤ B)
    (hlim : ∀ x, Tendsto (fun i => fs (phi i) (Phi.map i x)) atTop (𝓝 (f x)))
    {B : ℝ≥0∞}
    (hmoment : ∀ᶠ i in atTop,
      (∫⁻ y, riemannianEDistOf (X.obj (phi i)).metric (X.obj (phi i)).basepoint y ^ 2 *
        fs (phi i) y ∂riemannianVolumeMeasure I (X.obj (phi i)).M
          (X.obj (phi i)).metric) ≤ B) :
    (∫⁻ y, riemannianEDistOf P.metric P.basepoint y ^ 2 * f y
      ∂riemannianVolumeMeasure I P.M P.metric) ≤ B := by
  have href : ∀ i, (C.domain i).referenceMetric = (C.domain i).limitMetric := by
    intro i
    rw [hcanonical]
    exact canonicalSourceData_referenceMetric_eq_limitMetric Phi i
  let ws : ∀ i, (X.obj i).M → ℝ≥0∞ := fun i y =>
    riemannianEDistOf (X.obj i).metric (X.obj i).basepoint y ^ 2 * fs i y
  let w : P.M → ℝ≥0∞ := fun y => riemannianEDistOf P.metric P.basepoint y ^ 2 * f y
  have hwmeas (i : ℕ) : Measurable (ws i) :=
    (((Geometry.Riemannian.continuous_riemannianEDist _ _).measurable).pow_const 2).mul
      (hmeas i)
  have hfinite (x : P.M) : f x ≠ ⊤ := by
    obtain ⟨D, hD, hd⟩ := hbound {x} isCompact_singleton
    have hx : f x ≤ D := le_of_tendsto_of_tendsto (hlim x) tendsto_const_nhds
      (hd.mono fun i hi => hi x (mem_singleton x))
    exact ne_top_of_le_ne_top hD hx
  have hwlim (x : P.M) :
      Tendsto (fun i => ws (phi i) (Phi.map i x)) atTop (𝓝 (w x)) := by
    have hd := tendsto_pointed_map_distance C href hcomplete P.basepoint x
    have he := ENNReal.continuous_ofReal.continuousAt.tendsto.comp hd
    have hp (i : ℕ) : Phi.map i P.basepoint = (X.obj (phi i)).basepoint :=
      Phi.basepoint_map i
    simp only [Function.comp_def, hp,
      ENNReal.ofReal_toReal (riemannianEDistOf_ne_top _ _ _)] at he
    exact ENNReal.Tendsto.mul (ENNReal.Tendsto.pow he (n := 2)) (Or.inr (hfinite x)) (hlim x)
      (Or.inr (ENNReal.pow_ne_top (riemannianEDistOf_ne_top _ _ _)))
  have hwbound (K : Set P.M) (hK : IsCompact K) :
      ∃ D : ℝ≥0∞, D ≠ ⊤ ∧ ∀ᶠ i in atTop, ∀ x ∈ K,
        ws (phi i) (Phi.map i x) ≤ D := by
    obtain ⟨A, hA, ha⟩ := Phi.exists_eventually_image_compact_subset_ball C href hcomplete hK
    obtain ⟨D, hD, hd⟩ := hbound K hK
    refine ⟨ENNReal.ofReal A ^ 2 * D,
      ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) hD, ?_⟩
    filter_upwards [ha, hd] with i hi hdi
    intro x hx
    exact mul_le_mul' (pow_le_pow_left' (hi.2 ⟨x, hx, rfl⟩) 2) (hdi x hx)
  have hlocal (K : Set P.M) (hK : IsCompact K) :
      (∫⁻ y in K, w y ∂riemannianVolumeMeasure I P.M P.metric) ≤ B := by
    obtain ⟨D, hD, hd⟩ := hwbound K hK
    have hc := Phi.tendsto_setLIntegral_image C hcanonical hK ws hwmeas hD hd
      (fun x _ => hwlim x)
    apply le_of_tendsto_of_tendsto hc tendsto_const_nhds
    filter_upwards [hmoment] with i hi
    exact (setLIntegral_le_lintegral _ (ws (phi i))).trans hi
  calc
    _ = ∫⁻ y in ⋃ n, compactCovering P.M n, w y
        ∂riemannianVolumeMeasure I P.M P.metric := by
      rw [iUnion_compactCovering, setLIntegral_univ]
    _ = ⨆ n, ∫⁻ y in compactCovering P.M n, w y
        ∂riemannianVolumeMeasure I P.M P.metric :=
      setLIntegral_iUnion_of_directed w (fun m n => ⟨max m n,
        compactCovering_subset P.M (le_max_left _ _),
        compactCovering_subset P.M (le_max_right _ _)⟩)
    _ ≤ B := iSup_le fun n => hlocal _ (isCompact_compactCovering P.M n)

end DifferentialGeometry.CheegerGromovCompactness
