/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import DifferentialGeometry.Geometry.Comparison.Volume.BishopGromov
import DifferentialGeometry.Geometry.Metric.Completeness
import DifferentialGeometry.Geometry.Metric.Distance.Ball
import DifferentialGeometry.Geometry.Metric.Distance.Topology

/-! Bishop--Gromov comparison for the canonical intrinsic distance and volume of
a complete smooth metric. This adapter does not require a caller-selected metric
or norm compatibility witness, and uses only a one-sided Ricci lower bound. -/

noncomputable section
open Bundle Filter Manifold MeasureTheory Set
open scoped ContDiff ENNReal Manifold Topology

namespace DifferentialGeometry.Geometry.Riemannian.VolumeComparison
open DifferentialGeometry Integral.Measure BonnetMyers

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [T2Space (TangentBundle I M)] [SigmaCompactSpace M] [ConnectedSpace M]

/-- Actual smooth Riemannian volume divided by the constant-curvature model
volume. No auxiliary limit measure or selected ambient metric enters. -/
def smoothVolumeRatio (g : SmoothRiemannianMetric I M) (K : ℝ) (x : M) (r : ℝ) : ℝ≥0∞ :=
  riemannianVolumeMeasure I M g (riemannianBallOf g x r) /
    ENNReal.ofReal (modelVolume K (Module.finrank ℝ E) r)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- The model-normalized smooth ratio decreases with radius, tends to one at
zero, and is at most one, for every nonpositive model curvature. -/
theorem smoothVolumeRatio_comparison (g : SmoothRiemannianMetric I M)
    (hg : RiemannianMetricComplete g) {K : ℝ} (hK : K ≤ 0)
    (hRic : RicciBoundedBelow g (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * K)) (x : M) :
    AntitoneOn (smoothVolumeRatio g K x) (Ioi 0) ∧
    Tendsto (smoothVolumeRatio g K x) (𝓝[>] (0 : ℝ)) (𝓝 1) ∧
    ∀ r : ℝ, 0 < r → smoothVolumeRatio g K x r ≤ 1 := by
  let : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I M
  let : T3Space M := inferInstance
  let : RiemannianBundle (fun x : M => TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x) :=
    ⟨⟨g.inner, g.contMDiff.continuous, by intro x v w; rfl⟩⟩
  let : EMetricSpace M := EMetricSpace.ofRiemannianMetric I M
  let : IsRiemannianManifold I M := ⟨fun _ _ => rfl⟩
  let : CompleteSpace M := hg.complete
  have hEnorm : IsMetricNorm (I := I) g :=
    fun y v => tensor0SBundle_enorm_eq_riemannianBundle_enorm (I := I) g y v
  have hR₀ : 0 < (⊤ : ℝ≥0∞) := by simp
  have hRic' : ricciBoundedBelowOn g {y : M | riemannianEDist I x y < ⊤}
      (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * K) := fun y _ v => hRic y v
  have he (r : ℝ) : smoothVolumeRatio g K x r =
      ballVolume g x r / ENNReal.ofReal (modelVolume K (Module.finrank ℝ E) r) := rfl
  refine ⟨?_, ?_, ?_⟩
  · intro s hs R _ hsR
    simpa only [he] using localBishopGromov_ratio g hEnorm x K ⟨⊤, hR₀⟩ hRic' hs hsR
      (by simp [bishopGromovRadius_of_nonpos hK])
  · change Tendsto (fun r => smoothVolumeRatio g K x r) (𝓝[>] (0 : ℝ)) (𝓝 1)
    simpa only [he] using tendsto_ballVolume_div_modelVolume g hEnorm x K
  · intro r hr
    have hupper := localBishopGromov_absolute_upper g hEnorm x K ⟨⊤, hR₀⟩ hRic' hr
      (by simp [bishopGromovRadius_of_nonpos hK])
    have hmodel : 0 < ENNReal.ofReal (modelVolume K (Module.finrank ℝ E) r) :=
      ENNReal.ofReal_pos.mpr (modelVolume_pos
        (Nat.one_le_iff_ne_zero.mpr (NeZero.ne _)) hr ⟨hr.le, fun h => (not_lt_of_ge hK h).elim⟩)
    rw [he]
    apply (ENNReal.div_le_iff hmodel.ne' ENNReal.ofReal_ne_top).mpr
    simpa using hupper

end DifferentialGeometry.Geometry.Riemannian.VolumeComparison
