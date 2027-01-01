/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.UniformCylinderScalarEstimates
import RicciFlow.VolumeDichotomy.AmbientRicciRatio
import RicciFlow.VolumeDichotomy.HighPowerDensity

/-! # The scalar margin near a rank-one limit on the switching band -/
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory Bamler Bamler.MetricFlow Bamler.SmoothFlow
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.PDE.RicciFlow.Soliton
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Geometry RicciFlow.Analysis.Heat.Evolving
open RicciFlow.Bamler.Entropy RicciFlow.Analysis.Heat.SmoothKernel
open scoped Manifold ContDiff Topology ENNReal NNReal Matrix.Norms.Frobenius
open DifferentialGeometry.Geometry.Connection
namespace RicciFlow.VolumeDichotomy

/-- A numerical H margin valid down to scalar curvature two. -/
theorem normalizedHighPowerH_switch {S T L R : ℝ} (hS : 2 ≤ S) (hT : 4 ≤ T)
    (hL : |L| ≤ 1 / 64) (hR : 7 / 8 ≤ R) : 1 / 8 ≤ normalizedHighPowerH T S L R := by
  have hS' : 0 < S := by linarith
  have hT' : 0 < T := by linarith
  have hs : 1 / S ≤ 1 / 2 := (div_le_iff₀ hS').2 (by linarith)
  have ht : 2 / T ≤ 1 / 2 := (div_le_iff₀ hT').2 (by linarith)
  have ht' : 0 ≤ 2 / T := by positivity
  have h₁ := mul_le_mul_of_nonneg_left (abs_le.mp hL).1 (show 0 ≤ 2 - 2 / T by linarith)
  have h₂ := mul_le_mul (show 1 / 2 ≤ 1 - 2 / T by linarith)
    (show 3 / 8 ≤ R - 1 / S by linarith) (by norm_num) (by linarith)
  dsimp [normalizedHighPowerH]
  linarith

universe u
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} {N : Type u} [TopologicalSpace M] [TopologicalSpace N] [ChartedSpace E M]
  [ChartedSpace E N] [IsManifold 𝓘(ℝ, E) ∞ M] [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space M] [T2Space N]
  [SigmaCompactSpace M] [SigmaCompactSpace N] [ConnectedSpace M] [ConnectedSpace N]
  [T2Space (TangentBundle 𝓘(ℝ, E) M)] [T2Space (TangentBundle 𝓘(ℝ, E) N)]
  {g : SmoothRiemannianMetric 𝓘(ℝ, E) M} {f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯}
  {hn : normalizedGradientRicciSoliton g f} {o : M}
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

private local instance : MeasurableSpace N := borel N
private local instance : BorelSpace N := ⟨rfl⟩

/-- On the switching interval the same cylindrical neighborhood gives a positive lower
bound for the actual H density and any prescribed small upper bound on |∇S|².
Every time T ≥ 4 uses that neighborhood. -/
theorem uniform_scalar_switch_margin_near_cylinder
    (W : CandidateCanonicalLimitWitness (N := N) g f hn o)
    (hdim : Module.finrank ℝ E = 4) {p : M} (hzero : BallVolumeRatioLimit g p 0)
    (κ : M → Kernel ℝ M) [∀ y, IsMarkovKernel (κ y)]
    (hcompare : PositiveSourceDuhamelComparisonStatement hn (fun y t => κ y t))
    (hreg : ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ LiWangRegularityStatement hn (fun y t => κ y t) ε)
    (hexclude : ZeroAVRCylinderExclusionStatement hn)
    (hvol : ∃ η : ℝ, 0 < η ∧ ∀ t < 1, ScalarBallNoncollapse (scalarCanonicalMetric hn t) η)
    (hLu : PengLuConjugateKernelCompactness E M N)
    (hmin : HasMinimalRescaledPoleKernels hn (fun y t => κ y t))
    (hline : ClosedFourDimensionalStrongLimitLine E N)
    (hcodim : ClosedFourDimensionalSingularDimension E N)
    (hsmooth : ClosedFourDimensionalRegularSliceComparison E N)
    (hgeometry : ∀ [CompactSpace N] [NeZero (Module.finrank ℝ E)],
      FutureContinuousClosedTangentGeometryStatement E N)
    (hcharts : ∀ [CompactSpace N] [NeZero (Module.finrank ℝ E)],
      FutureContinuousClosedLimitRegularSliceExistenceStatement E N)
    (hCMZ : ∀ [CompactSpace N] [NeZero (Module.finrank ℝ E)],
      CMZInteriorRescalingStatement (E := E) (N := N))
    (hCN : CarrilloNiFourDimensionalStatement.{u})
    (hex : ClosedFourDimensionalRegularSliceExhaustion E N)
    (hCV : CohnVossenSurfaceStatement.{u})
    {ε : ℝ} (hε : 0 < ε) :
    ∃ U : Set (Matrix (Fin 3) (Fin 3) ℝ), IsOpen U ∧ normalizedCylinderSectionalMatrices ⊆ U ∧
      ∀ᶠ v in scalarScaleEnd (fun v : ScalarSectionalFrame g f => f v.center)
        (fun v => metricScalarAt g v.center), v.matrix ∈ U →
        2 ≤ metricScalarAt g v.center → metricScalarAt g v.center ≤ 4 →
        normGradSqFun g (metricScalarAt g) v.center < ε ∧
          ∀ T : ℝ, 4 ≤ T → 1 / 2 ≤ scalarWeightH g f T v.center := by
  let δ := min (1 / 64 : ℝ) (ε / 64)
  have hδ : 0 < δ := lt_min (by norm_num) (by positivity)
  obtain ⟨U, hU, hOU, F, _, r, hr, hd⟩ :=
    uniform_scalar_derivative_ratios_near_normalized_cylinder W hdim hzero κ hcompare hreg
      hexclude hvol hLu hmin hline hcodim hsmooth hgeometry hcharts hCMZ hCN hex hCV hδ
  obtain ⟨V, hV, hOV, hR⟩ := uniform_ambient_ricci_ratio_near_cylinder hn hdim hzero κ
    hcompare hreg hexclude hvol (ε := 1 / 8) (by norm_num)
  refine ⟨U ∩ V, hU.inter hV, subset_inter hOU hOV, ?_⟩
  obtain ⟨hf, hq⟩ := (tendsto_scalarScaleEnd_iff (z := id)
    (f := fun v : ScalarSectionalFrame g f => f v.center)
    (S := fun v => metricScalarAt g v.center)).mp tendsto_id
  filter_upwards [hf.eventually_ge_atTop F, hq.eventually (gt_mem_nhds hr), hR]
    with v hvF hvr hvR
  intro hv hs hfour
  let S := metricScalarAt g v.center
  have hS : 0 < S := v.scalar_pos
  obtain ⟨hG, hL⟩ := hd v hvF hvr.le hv.1
  have hG' := (div_lt_iff₀ (pow_pos hS 3)).mp hG
  have hpow : S ^ 3 ≤ 64 := by
    calc S ^ 3 ≤ (4 : ℝ) ^ 3 := pow_le_pow_left₀ hS.le hfour 3
         _ = 64 := by norm_num
  constructor
  · have := mul_le_mul (min_le_right (1 / 64 : ℝ) (ε / 64)) hpow (pow_nonneg hS.le 3)
      (by positivity : 0 ≤ ε / 64)
    linarith
  · intro T hT
    have hL' : |laplacian (LeviCivita g) g (metricScalarAt g) v.center / S ^ 2| ≤ 1 / 64 := by
      rw [abs_div, abs_of_nonneg (sq_nonneg S)]
      exact hL.le.trans (min_le_left _ _)
    have hR' : 7 / 8 ≤ scalarRicciRatio g v.center := by
      linarith [(abs_lt.mp (hvR hv.2)).1]
    have h := normalizedHighPowerH_switch hs hT hL' hR'
    simp only [scalarRicciRatio, ← mul_div_assoc] at h
    rw [← scalarWeightH_div_eq_normalizedHighPowerH hn T v.center hS] at h
    have hsq : 4 ≤ S ^ 2 := by nlinarith [sq_nonneg (S - 2), show (2 : ℝ) ≤ S from hs]
    have hh := (le_div_iff₀ (sq_pos_of_pos hS)).mp h
    linarith

end RicciFlow.VolumeDichotomy
