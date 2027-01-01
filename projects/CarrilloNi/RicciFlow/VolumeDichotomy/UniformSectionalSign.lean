/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.VolumeDichotomy.SectionalLimitsNonnegative

/-! # Uniform lower bound for the least normalized sectional curvature at infinity -/
noncomputable section
open Set Filter Bundle Manifold MeasureTheory ProbabilityTheory DifferentialGeometry
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Analysis.Convex DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.PDE.RicciFlow.Soliton
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy
universe u v
variable {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type u} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]
  [T2Space (TangentBundle 𝓘(ℝ, E) M)] [SigmaCompactSpace M] [ConnectedSpace M]
  {g : SmoothRiemannianMetric 𝓘(ℝ, E) M} {f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯}

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Setwise convergence to the positive semidefinite cone, uniformly over
adapted frames at the scalar-scale end. -/
theorem horizontal_sectional_tendsto_psd_of_zero_avr
    (hn : normalizedGradientRicciSoliton g f) (hdim : Module.finrank ℝ E = 4)
    {o : M} (hzero : BallVolumeRatioLimit g o 0)
    (κ : M → Kernel ℝ M) [∀ y, IsMarkovKernel (κ y)]
    (hcompare : PositiveSourceDuhamelComparisonStatement hn (fun y t => κ y t))
    (hreg : ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ LiWangRegularityStatement hn (fun y t => κ y t) ε)
    (hexclude : ZeroAVRCylinderExclusionStatement hn)
    (hvol : ∃ η : ℝ, 0 < η ∧ ∀ t < 1, ScalarBallNoncollapse (scalarCanonicalMetric hn t) η)
    : Tendsto (ScalarSectionalFrame.matrix (g := g) (f := f))
      (scalarScaleEnd (fun v : ScalarSectionalFrame g f => f v.center)
        (fun v => metricScalarAt g v.center))
      (𝓝ˢ {A : Matrix (Fin 3) (Fin 3) ℝ | A.PosSemidef}) := by
  obtain ⟨C,hC⟩ := horizontal_sectional_uniform_bound_of_zero_avr hn hdim hzero κ
    hcompare hreg hexclude
  let K : Set (Matrix (Fin 3) (Fin 3) ℝ) := (Icc (-C) C).matrix
  have hK : IsCompact K := isCompact_Icc.matrix
  apply hK.tendsto_nhdsSet_of_mapClusterPt
  · filter_upwards [hC] with v hv
    exact fun i j => abs_le.mp (hv i j)
  · intro A _ hA
    exact horizontalSectionalLimits_posSemidef hn hdim hzero κ hcompare hreg hexclude hvol hA

/-- For any prescribed tolerance, fixed cutoffs control every center and
every adapted frame simultaneously. The lower bound is in the Qg metric. -/
theorem uniform_lower_horizontal_sectional_of_zero_avr
    (hn : normalizedGradientRicciSoliton g f) (hdim : Module.finrank ℝ E = 4)
    {o : M} (hzero : BallVolumeRatioLimit g o 0)
    (κ : M → Kernel ℝ M) [∀ y, IsMarkovKernel (κ y)]
    (hcompare : PositiveSourceDuhamelComparisonStatement hn (fun y t => κ y t))
    (hreg : ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ LiWangRegularityStatement hn (fun y t => κ y t) ε)
    (hexclude : ZeroAVRCylinderExclusionStatement hn)
    (hvol : ∃ η : ℝ, 0 < η ∧ ∀ t < 1, ScalarBallNoncollapse (scalarCanonicalMetric hn t) η)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ F₀ > (0 : ℝ), ∃ ρ > (0 : ℝ), ∀ v : ScalarSectionalFrame g f,
      F₀ ≤ f v.center → metricScalarAt g v.center / f v.center ≤ ρ →
      -ε < minimumRayleighQuotient3 v.matrix := by
  let U := {A : Matrix (Fin 3) (Fin 3) ℝ | -ε < minimumRayleighQuotient3 A}
  have hopen : IsOpen U := isOpen_lt continuous_const continuous_minimumRayleighQuotient3
  have hU : U ∈ 𝓝ˢ {A : Matrix (Fin 3) (Fin 3) ℝ | A.PosSemidef} := by
    apply hopen.mem_nhdsSet.mpr
    intro A (hA : A.PosSemidef)
    exact (neg_lt_zero.mpr hε).trans_le
      ((posSemidef_iff_minimumRayleighQuotient3_nonneg hA.isHermitian).mp hA)
  have hev := (horizontal_sectional_tendsto_psd_of_zero_avr hn hdim hzero κ hcompare
    hreg hexclude hvol) hU
  obtain ⟨u,hu,v,hv,hsub⟩ := Filter.mem_inf_iff_superset.mp hev
  obtain ⟨s,hs,hus⟩ := Filter.mem_comap.mp hu
  obtain ⟨t,ht,hvt⟩ := Filter.mem_comap.mp hv
  obtain ⟨F,hF⟩ := mem_atTop_sets.mp hs
  obtain ⟨r,hr,ht'⟩ := Metric.mem_nhds_iff.mp ht
  refine ⟨max F 1,lt_of_lt_of_le zero_lt_one (le_max_right _ _),r/2,by positivity,?_⟩
  intro w hf hq
  have hf₁ : 0 < f w.center := lt_of_lt_of_le zero_lt_one ((le_max_right _ _).trans hf)
  have hq₀ := div_nonneg w.scalar_pos.le hf₁.le
  apply hsub
  refine ⟨hus (hF _ ((le_max_left _ _).trans hf)),hvt (ht' ?_)⟩
  rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_nonneg hq₀]
  linarith

end RicciFlow.VolumeDichotomy
