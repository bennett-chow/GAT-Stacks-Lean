/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerJiangNaber.Necks.UniformEntropyAverage
import RicciFlow.CheegerJiangNaber.Necks.SmoothNoncollapse
import RicciFlow.CheegerJiangNaber.Necks.CommonRegularSetup

/-! A common actual entropy setup from unit-ball noncollapse and one neck.
The selected neck is used only to establish bounds on the geometry; the
resulting setup precedes every neck in the average estimate. The buffered
analytic existence theorem remains an explicit open input. -/

noncomputable section
open Manifold MeasureTheory Metric Set
open scoped ContDiff Manifold ENNReal NNReal
namespace CheegerJiangNaber
open DifferentialGeometry Integral.Measure Geometry.Riemannian.BonnetMyers
  Geometry.Riemannian.VolumeComparison
universe u

section FixedGeometry
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [T2Space (TangentBundle I M)] [SigmaCompactSpace M] [ConnectedSpace M]

/-- Existence of one neck with base radius at most one promotes unit-ball
noncollapse to a statement about the geometry alone. The chosen neck does not
occur in either resulting bound; no packing hypothesis is needed here. -/
theorem smooth_geometry_bounds_of_exists_neck
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g)
    {δ : ℝ≥0} (hδ : δ ≤ 1) {p : M} {v : ℝ} (hv : 0 ≤ v)
    (hsmall : (δ : ℝ) ^ 2 ≤ v / (2 * unitModelVolumeUpper (Module.finrank ℝ E))) :
    letI : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I M
    letI : PseudoMetricSpace M := g.toPseudoMetricSpace
    letI : MetricSpace M := .ofT0PseudoMetricSpace M
    letI : ProperSpace M := hg.properSpace_toPseudoMetricSpace
    letI : MeasurableSpace M := borel M
    letI : BorelSpace M := ⟨rfl⟩
    v ≤ (riemannianVolumeMeasure I M g).real (riemannianBallOf g p 1) →
    (∃ (k : ℕ) (η : ℝ) (N : NeckGeometry (Module.finrank ℝ E) k δ η p),
      RicciBoundedBelow g (((Module.finrank ℝ E : ℝ) - 1) * N.comparisonCurvature) ∧
      (N.radius ⟨p, N.base_mem⟩ : ℝ) ≤ 1) →
    RicciBoundedBelow g (-((Module.finrank ℝ E : ℝ) - 1) * (δ : ℝ) ^ 2) ∧
    ∀ r : ℝ, 0 < r → r ≤ (δ : ℝ)⁻¹ →
      (v / (2 * Real.exp ((Module.finrank ℝ E - 1 : ℕ) : ℝ))) *
        r ^ Module.finrank ℝ E ≤
          (riemannianVolumeMeasure I M g).real (riemannianBallOf g p r) := by
  let : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I M
  let : PseudoMetricSpace M := g.toPseudoMetricSpace
  let : MetricSpace M := .ofT0PseudoMetricSpace M
  let : ProperSpace M := hg.properSpace_toPseudoMetricSpace
  let : MeasurableSpace M := borel M
  let : BorelSpace M := ⟨rfl⟩
  rintro hvol ⟨k, η, N, hRic, hbase⟩
  refine ⟨?_, smooth_neck_noncollapse_to_curvature_scale g hg hδ hv hsmall
    N hRic hbase hvol⟩
  apply hRic.mono
  have hn : 1 ≤ Module.finrank ℝ E := Nat.one_le_iff_ne_zero.mpr (NeZero.ne _)
  have hdim : 0 ≤ (Module.finrank ℝ E : ℝ) - 1 := sub_nonneg.mpr (by exact_mod_cast hn)
  have hh := mul_le_mul_of_nonneg_left N.comparison_lower hdim
  simpa only [mul_neg, neg_mul] using hh

end FixedGeometry

/-- One neck suffices to choose one actual kernel and cutoff before all ranks
and necks in the unit-volume entropy average. All constants and thresholds
precede the geometry. The witness neck only needs base radius at most one;
any qualifying small-radius neck supplies it. This theorem makes no claim in
the no-neck case, which still requires a regular fallback setup. -/
theorem BufferedLocalEntropyVolumeComparisonTheorem.common_neck_average_of_unit_volume
    {n : ℕ} {v : ℝ}
    (h : BufferedLocalEntropyVolumeComparisonTheorem.{u} n
      (v / (2 * Real.exp ((n - 1 : ℕ) : ℝ)))) (hn : 0 < n) (hv : 0 < v) :
    ∃ Cerror : ℝ, 0 < Cerror ∧
    ∀ B : ℝ, 0 < B → ∀ τ : ℝ, 0 < τ →
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ δ₀ ≤ 1 / 4 ∧
    ∀ δ : ℝ≥0, 0 < δ → (δ : ℝ) ≤ δ₀ →
    ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
      [IsManifold (𝓡 n) ∞ M] [T2Space M] [T2Space (TangentBundle (𝓡 n) M)]
      [SigmaCompactSpace M] [ConnectedSpace M]
      (g : SmoothRiemannianMetric (𝓡 n) M) (hg : RiemannianMetricComplete g) (p : M),
      letI : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace (𝓡 n) M
      letI : PseudoMetricSpace M := g.toPseudoMetricSpace
      letI : MetricSpace M := .ofT0PseudoMetricSpace M
      letI : NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) := ⟨by simp; omega⟩
      letI : ProperSpace M := hg.properSpace_toPseudoMetricSpace
      letI : MeasurableSpace M := borel M
      letI : BorelSpace M := ⟨rfl⟩
      v ≤ (riemannianVolumeMeasure (𝓡 n) M g).real (riemannianBallOf g p 1) →
      (∃ (k : ℕ) (η : ℝ) (N : NeckGeometry n k δ η p),
        RicciBoundedBelow g (((n : ℝ) - 1) * N.comparisonCurvature) ∧
        (N.radius ⟨p, N.base_mem⟩ : ℝ) ≤ 1) →
      ∃ A : LocalEntropySetup g p (δ : ℝ) (entropyCutoffConstant n),
        A.RegularOnBuffer n Cerror ((δ : ℝ)⁻¹ / 2) (((δ : ℝ)⁻¹) ^ 2) ∧
        A.DissipatesOnBuffer n Cerror ((δ : ℝ)⁻¹ / 2) (((δ : ℝ)⁻¹) ^ 2) ∧
        A.RegularOnBuffer n Cerror 2 2 ∧
        ∀ k : ℕ, k ≤ n → ∀ η : ℝ, ∀ N : NeckGeometry n k δ η p,
          RicciBoundedBelow g (((n : ℝ) - 1) * N.comparisonCurvature) →
          HasAdmissibleNeckPackingBounds N B →
          (∀ x : N.centers, (N.radius x : ℝ) ≤ 1 / 128) →
          (neckPackingMeasure k N.centers N.radius (N.centers ∩ ball p (15 / 8)))⁻¹ *
            (∫⁻ x in N.centers ∩ ball p (15 / 8),
              N.admissibleDyadicEnergy (A.entropy n Cerror) x
                ∂neckPackingMeasure k N.centers N.radius) ≤ ENNReal.ofReal τ := by
  let : NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) :=
    ⟨by simpa only [finrank_euclideanSpace_fin] using hn.ne'⟩
  have hv' : 0 < v / (2 * Real.exp ((n - 1 : ℕ) : ℝ)) := by positivity
  obtain ⟨Cerror, hCerror, hmain⟩ := h.uniform_neck_entropy_average hn hv'
  refine ⟨Cerror, hCerror, ?_⟩
  intro B hB τ hτ
  obtain ⟨d, hd, hdmax, hbound⟩ := hmain B hB τ hτ
  let q := v / (2 * unitModelVolumeUpper n)
  have hq : 0 < q := div_pos hv (mul_pos (by norm_num) (unitModelVolumeUpper_pos n))
  let δ₀ := min d (Real.sqrt q)
  have hδ₀ : 0 < δ₀ := lt_min hd (Real.sqrt_pos.mpr hq)
  refine ⟨δ₀, hδ₀, (min_le_left _ _).trans hdmax, ?_⟩
  intro δ hδ hδmax M _ _ _ _ _ _ _ g hg p
  let : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace (𝓡 n) M
  let : PseudoMetricSpace M := g.toPseudoMetricSpace
  let : MetricSpace M := .ofT0PseudoMetricSpace M
  let : ProperSpace M := hg.properSpace_toPseudoMetricSpace
  let : MeasurableSpace M := borel M
  let : BorelSpace M := ⟨rfl⟩
  intro hvol hneck
  have hδd : (δ : ℝ) ≤ d := hδmax.trans (min_le_left _ _)
  have hδsmall : (δ : ℝ) ≤ 1 / 4 := hδd.trans hdmax
  have hδ1 : δ ≤ 1 := by
    exact_mod_cast (show (δ : ℝ) ≤ 1 by linarith only [hδsmall])
  have hδsq : (δ : ℝ) ^ 2 ≤ q := by
    have hh := hδmax.trans (min_le_right _ _)
    nlinarith only [sq_le_sq₀ δ.coe_nonneg (Real.sqrt_nonneg q) |>.mpr hh,
      Real.sq_sqrt hq.le]
  have hgeometry := smooth_geometry_bounds_of_exists_neck (δ := δ) (p := p) (v := v)
    g hg hδ1 hv.le
  rw [finrank_euclideanSpace_fin] at hgeometry
  obtain ⟨hRicδ, hvolAll⟩ := hgeometry hδsq hvol hneck
  obtain ⟨A, hreg, hdiss, hall⟩ := hbound δ hδ hδd M g hg p hRicδ hvolAll
  exact ⟨A, hreg, hdiss, hreg.neck_buffer (by exact_mod_cast hδ) hδsmall, hall⟩

end CheegerJiangNaber
