/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.Geometry.Comparison.RiemannianBallVolume
import DifferentialGeometry.Geometry.Comparison.Volume.BishopGromov

/-!
# Intrinsic Bishop–Gromov consumers

Install the metric and tangent norm from the specified smooth metric before
applying the pinned comparison proof. Both distance and volume are canonical.
The closed-ball conclusion uses proved positive-radius volume continuity.
Source: Chow, Lectures on Differential Geometry, GSM245, chow-lecture11.tex,
label `Bishop-Gromov relative volume comparison theo`.
-/

noncomputable section
open Bundle Filter Manifold MeasureTheory Set
open scoped ContDiff ENNReal Manifold Topology
namespace DifferentialGeometry.Geometry.Riemannian.VolumeComparison
open BonnetMyers
open DifferentialGeometry.Integral.Measure
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [T2Space (TangentBundle I M)] [SigmaCompactSpace M] [ConnectedSpace M]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- Nonnegative Ricci curvature bounds actual ball volume by the Euclidean model. -/
theorem riemannianBallOf_volume_le_euclidean
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g)
    (hRic : RicciBoundedBelow g 0) (p : M) {R : ℝ} (hR : 0 < R) :
    riemannianVolumeMeasure I M g (riemannianBallOf g p R) ≤
      ENNReal.ofReal (euclideanUnitBallVolume (Module.finrank ℝ E) *
        R ^ Module.finrank ℝ E) := by
  let : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I M
  let : T3Space M := inferInstance
  let : RiemannianBundle (fun x : M => TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x) :=
    ⟨⟨g.inner, g.contMDiff.continuous, by intro x v w; rfl⟩⟩
  let : EMetricSpace M := EMetricSpace.ofRiemannianMetric I M
  let : IsRiemannianManifold I M := ⟨fun _ _ => rfl⟩
  let : CompleteSpace M := hg.complete
  have hEnorm : IsMetricNorm (I := I) g :=
    fun x v => tensor0SBundle_enorm_eq_riemannianBundle_enorm (I := I) g x v
  exact ballVolume_le_euclidean g hEnorm p hRic hR

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- Nonnegative Ricci curvature gives the sharp dimensional growth coefficient
for closed balls of the actual metric. -/
theorem riemannianClosedBallOf_volume_growth
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g)
    (hRic : RicciBoundedBelow g 0) (p : M) {r R : ℝ} (hr : 0 < r) (hrR : r ≤ R) :
    riemannianVolumeMeasure I M g (riemannianClosedBallOf g p R) ≤
      ENNReal.ofReal ((R / r) ^ Module.finrank ℝ E) *
        riemannianVolumeMeasure I M g (riemannianClosedBallOf g p r) := by
  rw [riemannianClosedBallOf_volume_eq_ball g hg p (hr.trans_le hrR),
    riemannianClosedBallOf_volume_eq_ball g hg p hr]
  let : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I M
  let : T3Space M := inferInstance
  let : RiemannianBundle (fun x : M => TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x) :=
    ⟨⟨g.inner, g.contMDiff.continuous, by intro x v w; rfl⟩⟩
  let : EMetricSpace M := EMetricSpace.ofRiemannianMetric I M
  let : IsRiemannianManifold I M := ⟨fun _ _ => rfl⟩
  let : CompleteSpace M := hg.complete
  have hEnorm : IsMetricNorm (I := I) g :=
    fun x v => tensor0SBundle_enorm_eq_riemannianBundle_enorm (I := I) g x v
  have hh := ballVolume_power_ratio g hEnorm p hRic hr hrR
  have hR := hr.trans_le hrR
  have hdenR := (ENNReal.ofReal_pos.mpr (pow_pos hR (Module.finrank ℝ E))).ne'
  have hh := (ENNReal.div_le_iff hdenR ENNReal.ofReal_ne_top).mp hh
  rw [div_pow, ENNReal.ofReal_div_of_pos (pow_pos hr _)]
  calc
    _ ≤ (ballVolume g p r / ENNReal.ofReal (r ^ Module.finrank ℝ E)) *
        ENNReal.ofReal (R ^ Module.finrank ℝ E) := hh
    _ = _ := by simp only [div_eq_mul_inv]; ac_rfl

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- Bishop–Gromov model-volume monotonicity and the absolute model upper bound
for the specified complete metric, including the positive-curvature radius cutoff. -/
theorem riemannianBallOf_volume_model_comparison
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g)
    (K : ℝ) (hRic : RicciBoundedBelow g (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * K))
    (p : M) {r R : ℝ} (hr : 0 < r) (hrR : r ≤ R)
    (hconj : 0 < K → R ≤ Real.pi / Real.sqrt K) :
    riemannianVolumeMeasure I M g (riemannianBallOf g p R) /
        ENNReal.ofReal (modelVolume K (Module.finrank ℝ E) R) ≤
      riemannianVolumeMeasure I M g (riemannianBallOf g p r) /
        ENNReal.ofReal (modelVolume K (Module.finrank ℝ E) r) ∧
    riemannianVolumeMeasure I M g (riemannianBallOf g p R) ≤
      ENNReal.ofReal (modelVolume K (Module.finrank ℝ E) R) := by
  let : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I M
  let : T3Space M := inferInstance
  let : RiemannianBundle (fun x : M => TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x) :=
    ⟨⟨g.inner, g.contMDiff.continuous, by intro x v w; rfl⟩⟩
  let : EMetricSpace M := EMetricSpace.ofRiemannianMetric I M
  let : IsRiemannianManifold I M := ⟨fun _ _ => rfl⟩
  let : CompleteSpace M := hg.complete
  have hEnorm : IsMetricNorm (I := I) g :=
    fun x v => tensor0SBundle_enorm_eq_riemannianBundle_enorm (I := I) g x v
  let R₀ : Ioi (0 : ℝ≥0∞) := ⟨⊤, by simp⟩
  have hR₀ : ENNReal.ofReal R ≤ bishopGromovRadius K R₀.1 := by
    by_cases hK : 0 < K
    · simp only [R₀, bishopGromovRadius_of_pos hK, min_top_left]
      exact ENNReal.ofReal_le_ofReal (hconj hK)
    · simp [R₀, bishopGromovRadius_of_nonpos (le_of_not_gt hK)]
  have hRiclocal := ricciBoundedBelowOn_of_global
    (s := {y : M | riemannianEDist I p y < R₀.1}) hRic
  exact ⟨localBishopGromov_ratio g hEnorm p K R₀ hRiclocal hr hrR hR₀,
    localBishopGromov_absolute_upper g hEnorm p K R₀ hRiclocal (hr.trans_le hrR) hR₀⟩
end DifferentialGeometry.Geometry.Riemannian.VolumeComparison

