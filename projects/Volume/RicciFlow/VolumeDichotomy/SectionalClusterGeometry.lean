/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.VolumeDichotomy.SectionalCluster
import RicciFlow.VolumeDichotomy.RankOneLimit
import RicciFlow.VolumeDichotomy.RescaledNeighborhood
import DifferentialGeometry.Geometry.Curvature.Algebraic.TensorMetric

/-! # Realization of the minimum by scalar-normalized shrinker centers -/

noncomputable section
open Set Filter MeasureTheory ProbabilityTheory DifferentialGeometry
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.RicciFlow.Soliton DifferentialGeometry.Analysis.Convex
open scoped Topology Manifold ContDiff
namespace RicciFlow.VolumeDichotomy

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

private local instance : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by decide)
private local instance : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by decide)
private local instance : IsManifold I 3 M := IsManifold.of_le (n := ∞) (by decide)

/-- A frame at one original center, orthonormal after scaling by its own
scalar curvature. Its first vector is the unit gradient of the potential. -/
structure ScalarSectionalFrame (g : SmoothRiemannianMetric I M) (f : C^∞⟮I, M; ℝ⟯) where
  center : M
  scalar_pos : 0 < metricScalarAt g center
  basis : Module.Basis (Fin 4) ℝ (TangentSpace I center)
  orthonormal : ∀ i j, (scaleMetric _ scalar_pos g).inner center (basis i) (basis j) =
    if i = j then 1 else 0
  normal : basis 0 = potentialUnitNormal (scaleMetric _ scalar_pos g) f center

namespace ScalarSectionalFrame
variable {g : SmoothRiemannianMetric I M} {f : C^∞⟮I, M; ℝ⟯}

/-- The three-dimensional sectional matrix on the horizontal space in this frame. -/
def matrix (p : ScalarSectionalFrame g f) : Matrix (Fin 3) (Fin 3) ℝ :=
  pointwiseHorizontalHodgeMatrix (scaleMetric _ p.scalar_pos g) p.center
    (fun i => p.basis i.succ)

end ScalarSectionalFrame

/-- The set of horizontal sectional matrices obtainable by taking all escaping
centers and all adapted orthonormal frames in Proposition 2.2. -/
def horizontalSectionalLimits (g : SmoothRiemannianMetric I M) (f : C^∞⟮I, M; ℝ⟯) :
    Set (Matrix (Fin 3) (Fin 3) ℝ) :=
  sectionalClusterSet (fun p : ScalarSectionalFrame g f => f p.center)
    (fun p => metricScalarAt g p.center) ScalarSectionalFrame.matrix

theorem pointwiseHorizontalHodgeMatrix_isHermitian (g : SmoothRiemannianMetric I M)
    (x : M) (b : Fin 3 → TangentSpace I x) :
    (pointwiseHorizontalHodgeMatrix g x b).IsHermitian := by
  have h := mem_algebraicCurvatureTensorSubmodule.mp
    (metricRm04At_mem_algebraicCurvatureTensorSubmodule g x)
  have standard (u v w z : TangentSpace I x) :
      tensor04StandardAt (metricRm04At g x) u v w z = metricRm04 g x ![u,v,w,z] := by
    rw [metricRm04_apply]
    congr 1
  apply Matrix.IsHermitian.ext
  intro i j
  let u := b (horizontalHodgePair i).1
  let v := b (horizontalHodgePair i).2
  let w := b (horizontalHodgePair j).1
  let z := b (horizontalHodgePair j).2
  change star (metricRm04 g x ![w,z,v,u]) = metricRm04 g x ![u,v,z,w]
  rw [star_trivial, ← standard, ← standard]
  rw [h.pair_swap, h.anti_first v u w z, h.anti_last u v w z, neg_neg]

theorem horizontalSectionalLimit_isHermitian {g : SmoothRiemannianMetric I M}
    {f : C^∞⟮I, M; ℝ⟯} {B} (hB : B ∈ horizontalSectionalLimits g f) : B.IsHermitian := by
  obtain ⟨p, _, _, hp⟩ := mem_sectionalClusterSet_iff.mp hB
  apply Matrix.IsHermitian.ext
  intro i j
  simp only [star_trivial]
  have heval (i j : Fin 3) : Continuous (fun A : Matrix (Fin 3) (Fin 3) ℝ => A i j) :=
    (continuous_apply j).comp (continuous_apply i)
  apply tendsto_nhds_unique ((heval j i).continuousAt.tendsto.comp hp)
  have heq (n : ℕ) : (p n).matrix j i = (p n).matrix i j := by
    simpa only [ScalarSectionalFrame.matrix, star_trivial] using
      (pointwiseHorizontalHodgeMatrix_isHermitian _ _ _).apply i j
  exact ((heval i j).continuousAt.tendsto.comp hp).congr (fun n => (heq n).symm)

private theorem sectionalFrame_component_bound {g : SmoothRiemannianMetric I M}
    {f : C^∞⟮I, M; ℝ⟯} (p : ScalarSectionalFrame g f) (i j : Fin 3) :
    |p.matrix i j| ≤ Real.sqrt (Tensor0SBundle.normSq0S (scaleMetric _ p.scalar_pos g)
      p.center 4 (metricRm04 (scaleMetric _ p.scalar_pos g) p.center)) := by
  let b := fun i : Fin 3 => p.basis i.succ
  let V := ![b (horizontalHodgePair i).1, b (horizontalHodgePair i).2,
    b (horizontalHodgePair j).2, b (horizontalHodgePair j).1]
  have hh := Tensor0SBundle.abs_apply_le_norm0S (scaleMetric _ p.scalar_pos g)
    p.center 4 (metricRm04 (scaleMetric _ p.scalar_pos g) p.center) V
  have hunit (k : Fin 4) : (scaleMetric _ p.scalar_pos g).inner p.center (V k) (V k) = 1 := by
    fin_cases k <;> exact (p.orthonormal _ _).trans (by simp)
  change |metricRm04 (scaleMetric _ p.scalar_pos g) p.center V| ≤ _
  simpa only [hunit, Real.sqrt_one, Finset.prod_const_one, mul_one] using hh

section ZeroAVR
variable [I.Boundaryless] [T2Space (TangentBundle I M)] [SigmaCompactSpace M] [ConnectedSpace M]
  {g : SmoothRiemannianMetric I M} {f : C^∞⟮I, M; ℝ⟯}

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Appendix A gives a single compact box for the horizontal sectional matrices
of *every* admissible sequence on this zero-AVR shrinker. -/
theorem horizontal_sectional_uniform_bound_of_zero_avr
    (hn : normalizedGradientRicciSoliton g f) (hdim : Module.finrank ℝ E = 4)
    {o : M} (hzero : BallVolumeRatioLimit g o 0)
    (κ : M → Kernel ℝ M) [∀ x, IsMarkovKernel (κ x)]
    (hcompare : PositiveSourceDuhamelComparisonStatement hn (fun x t => κ x t))
    (hreg : ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ LiWangRegularityStatement hn (fun x t => κ x t) ε)
    (hexclude : ZeroAVRCylinderExclusionStatement hn) :
    ∃ C : ℝ, ∀ᶠ p in scalarScaleEnd (fun p : ScalarSectionalFrame g f => f p.center)
      (fun p => metricScalarAt g p.center), ∀ i j, |p.matrix i j| ≤ C := by
  obtain ⟨_, A, σ, c, _, hA, hσ, hc, _, hr⟩ :=
    zero_avr_scalar_scale_cylinders hn hdim hzero κ hcompare hreg hexclude
  refine ⟨(c⁻¹)^2, ?_⟩
  let F := fun p : ScalarSectionalFrame g f => f p.center
  let S := fun p : ScalarSectionalFrame g f => metricScalarAt g p.center
  obtain ⟨hf, hq⟩ := (tendsto_scalarScaleEnd_iff (z := id) (f := F) (S := S)).mp tendsto_id
  filter_upwards [hf.eventually_ge_atTop A, hq.eventually (gt_mem_nhds hσ)] with p hp hratio
  change A ≤ f p.center at hp
  change metricScalarAt g p.center / f p.center < σ at hratio
  have h := hr 0 p.center zero_lt_one
  have href : canonicalReferencePoint hn 0 p.center = p.center := by
    rw [canonicalReferencePoint, canonicalFlowParameter_zero, canonicalFlowMap_zero]
    rfl
  rw [href] at h
  obtain ⟨hQ, hw, hC⟩ := h hp ((div_lt_iff₀ (hA.trans_le hp)).mp hratio).le
  simp only [scalarCanonicalScalar, scalarCanonicalMetric, canonicalMetricFamily_zero,
    sub_zero] at hQ hw hC
  have hball : p.center ∈ riemannianBallOf (scalarBlowupMetric hn hQ 0) p.center c := by
    change riemannianEDistOf _ _ _ < ENNReal.ofReal c
    rw [riemannianEDistOf_self]
    exact ENNReal.ofReal_pos.mpr hc
  have hh := scalarBlowupMetric_curvature_bound hn hQ hc hw hC 0
    ⟨by nlinarith, sq_nonneg c⟩ p.center hball
  simp only [scalarBlowupMetric, zero_div, scalarCanonicalMetric, canonicalMetricFamily_zero] at hh
  exact fun i j => (sectionalFrame_component_bound p i j).trans hh

/-- A negative limiting operator on the original shrinker would be witnessed by
a sequence attaining the least ratio over *all* limiting horizontal operators. -/
theorem exists_negative_horizontal_minimum_of_zero_avr
    (hn : normalizedGradientRicciSoliton g f) (hdim : Module.finrank ℝ E = 4)
    {o : M} (hzero : BallVolumeRatioLimit g o 0)
    (κ : M → Kernel ℝ M) [∀ x, IsMarkovKernel (κ x)]
    (hcompare : PositiveSourceDuhamelComparisonStatement hn (fun x t => κ x t))
    (hreg : ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ LiWangRegularityStatement hn (fun x t => κ x t) ε)
    (hexclude : ZeroAVRCylinderExclusionStatement hn)
    {B} (hB : B ∈ horizontalSectionalLimits g f) (hneg : ¬B.PosSemidef) :
    ∃ D ∈ horizontalSectionalLimits g f, ∃ p : ℕ → ScalarSectionalFrame g f,
      Tendsto (fun i => f (p i).center) atTop atTop ∧
      Tendsto (fun i => metricScalarAt g (p i).center / f (p i).center) atTop (𝓝 0) ∧
      Tendsto (fun i => (p i).matrix) atTop (𝓝 D) ∧ 2 * minimumRayleighQuotient3 D < 0 ∧
      ∀ A ∈ horizontalSectionalLimits g f, 2 * minimumRayleighQuotient3 D ≤
        2 * minimumRayleighQuotient3 A := by
  obtain ⟨C, hC⟩ := horizontal_sectional_uniform_bound_of_zero_avr
    hn hdim hzero κ hcompare hreg hexclude
  exact exists_minimizing_sectional_sequence_of_not_posSemidef hC hB
    (horizontalSectionalLimit_isHermitian hB) hneg

end ZeroAVR
end RicciFlow.VolumeDichotomy
