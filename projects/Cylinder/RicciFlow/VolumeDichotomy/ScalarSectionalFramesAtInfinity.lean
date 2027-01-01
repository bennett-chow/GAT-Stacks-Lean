/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.SectionalClusterGeometry
import RicciFlow.VolumeDichotomy.SectionalEvolutionFrameCharts
import RicciFlow.VolumeDichotomy.PotentialNormalNorm

/-! # Adapted scalar-normalized frames on the tail of an unframed sequence -/
noncomputable section
open Set Filter DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.PDE.RicciFlow.Soliton
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy
variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

omit [T2Space M] in
/-- At every scalar-positive regular point there is a full scalar-normalized
orthonormal frame with first vector the actual outward potential normal. -/
theorem exists_scalar_sectional_frame_at_regular_point
    (g : SmoothRiemannianMetric I M) (f : C^∞⟮I, M; ℝ⟯) (hdim : Module.finrank ℝ E = 4)
    (x : M) (hS : 0 < metricScalarAt g x) (hf : 0 < normGradSqFun g f x) :
    ∃ v : ScalarSectionalFrame g f, v.center = x := by
  let G := scaleMetric _ hS g
  let n := potentialUnitNormal G f x
  have hm : 0 < normGradSqFun G f x := by
    rw [show G = scaleMetric _ hS g from rfl,normGradSqFun_scaleMetric]
    exact mul_pos (inv_pos.mpr hS) hf
  have hu : (sectionalPointMetricData G x).inner n n = 1 := potentialUnitNormal_unit G f x hm
  obtain ⟨B,hB,hON⟩ := exists_metric_basis_with_first (sectionalPointMetricData G x) hdim n hu
  exact ⟨⟨x,hS,B,hON,hB⟩,rfl⟩

/-- Every scalar-positive sequence with scalar-to-potential ratio tending
to zero admits the adapted frames on an entire tail, without choosing a
further geometric subsequence. -/
theorem exists_scalar_sectional_frames_on_tail
    (g : SmoothRiemannianMetric I M) (f : C^∞⟮I, M; ℝ⟯) (hdim : Module.finrank ℝ E = 4)
    [I.Boundaryless] [SigmaCompactSpace M] (hn : normalizedGradientRicciSoliton g f) (x : ℕ → M)
    (hS : ∀ i, 0 < metricScalarAt g (x i))
    (hr : Tendsto (fun i => metricScalarAt g (x i) / f (x i)) atTop (𝓝 0)) :
    ∃ k : ℕ, ∃ v : ℕ → ScalarSectionalFrame g f, ∀ i, (v i).center = x (i+k) := by
  have he := hr.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))
  obtain ⟨k,hk⟩ := eventually_atTop.1 he
  have hv (i : ℕ) : ∃ v : ScalarSectionalFrame g f, v.center = x (i+k) := by
    apply exists_scalar_sectional_frame_at_regular_point g f hdim _ (hS _)
    have hid := hn.2.2 (x (i+k))
    have hnn := normGradSqFun_nonneg g f (x (i+k))
    have hpos := hS (i+k)
    have hf : 0 < f (x (i+k)) := by linarith
    have hlt := (div_lt_one hf).mp (hk (i+k) (by omega))
    linarith
  choose v h using hv
  exact ⟨k,v,h⟩

end RicciFlow.VolumeDichotomy

