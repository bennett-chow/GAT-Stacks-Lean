/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.Source.PointedLimits
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Cylinder.CylinderCurvature
import DifferentialGeometry.Geometry.Flow.RicciFlow.Extension.Regularity
import DifferentialGeometry.Geometry.Metric.Coordinates.ChartGram

/-! # The normalized four-dimensional cylinder as an actual smooth Ricci flow

We use the affine metric and joint chart-Gram argument of the pinned
`DifferentialGeometry` shrinking two-sphere cylinder, with the three-sphere's
Ricci tensor and the extinction time fixed by the metric-flow normalization.
-/
noncomputable section
open Set Filter Bundle Manifold DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Metric
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Tensor.Coordinates
open scoped Manifold ContDiff Topology
namespace BryantBlueprint.SphericalEnd
private abbrev J := (𝓡 3).prod 𝓘(ℝ, ℝ)
private local instance : Fact (Module.finrank ℝ (Euc 4) = 3 + 1) := ⟨by simp⟩

/-- A total family for the smooth-solution API. Its time domain is strictly preterminal. -/
def ancientCylinderMetric (s : ℝ) : SmoothRiemannianMetric J RoundCylinder :=
  if hs : s < 0 then cylinderSliceMetric ⟨s,hs⟩ else cylinderSliceMetric ⟨-1,by norm_num⟩

theorem ancientCylinderMetric_eq {s : ℝ} (hs : s < 0) :
    ancientCylinderMetric s = cylinderSliceMetric ⟨s,hs⟩ := dite_eq_left hs

private theorem ancient_ricci {s : ℝ} (hs : s < 0) (p : RoundCylinder)
    (v w : TangentSpace J p) :
    ricciTensor (ancientCylinderMetric s) p v w =
      2 * (roundMetric (E := Euc 4) (n := 3)).inner p.1 v.1 w.1 := by
  rw [ancientCylinderMetric_eq hs]
  exact BryantLaw.ricci_shrinking_cylinder (show 0 < -4*s by linarith) p v w

private theorem ancient_derivative {s : ℝ} (hs : s < 0) (p : RoundCylinder)
    (v w : TangentSpace J p) :
    HasDerivAt (fun t => (ancientCylinderMetric t).inner p v w)
      (-2 * ricciTensor (ancientCylinderMetric s) p v w) s := by
  let A := (roundMetric (E := Euc 4) (n := 3)).inner p.1 v.1 w.1
  have h := (((hasDerivAt_id s).const_mul (-4)).mul_const A).add_const (v.2*w.2)
  rw [ancient_ricci hs]
  have h' : HasDerivAt (fun t : ℝ => -4*t*A + v.2*w.2) (-2*(2*A)) s := by
    simpa only [id_eq,mul_one,show (-4:ℝ)*A = -2*(2*A) by ring] using h
  apply h'.congr_of_eventuallyEq
  filter_upwards [isOpen_Iio.mem_nhds hs] with t ht
  rw [ancientCylinderMetric_eq ht,cylinderSliceMetric_inner]

/-- The family with spherical coefficient `-4t` and unit axial coefficient solves
the full smooth tensor Ricci-flow equation on every negative half-open slab. -/
theorem ancientCylinderMetric_isSolutionOn {a b : ℝ} (hab : a < b) (hb : b ≤ 0) :
    IsSolutionOn ({ base.metric := ancientCylinderMetric } :
      SolutionOn (I := J) (M := RoundCylinder) (RealTimeInterval.closedOpen a b hab)) := by
  apply solutionOn_of_joint hab ancientCylinderMetric
  · intro x i j
    let g₀ := cylinderSliceMetric ⟨-(1/4),by norm_num⟩
    let g₁ := cylinderSliceMetric ⟨-(1/2),by norm_num⟩
    let U := (trivializationAt (Euc 3 × ℝ) (TangentSpace J) x).baseSet
    have hs (g : SmoothRiemannianMetric J RoundCylinder) :
        ContMDiffOn (𝓘(ℝ).prod J) 𝓘(ℝ) ∞
          (fun z : ℝ × RoundCylinder => chartGramMatrix g x z.2 i j) (Ico a b ×ˢ U) :=
      (chartGramMatrix_entry_contMDiffOn g x i j).comp contMDiffOn_snd (fun _ hz => hz.2)
    have ht : ContMDiffOn (𝓘(ℝ).prod J) 𝓘(ℝ) ∞ (fun z : ℝ × RoundCylinder => -4*z.1-1)
        (Ico a b ×ˢ U) := (contMDiffOn_const.mul contMDiffOn_fst).sub contMDiffOn_const
    apply ((hs g₀).add (ht.mul ((hs g₁).sub (hs g₀)))).congr
    intro z hz
    simp only [Pi.mul_apply,Pi.add_apply,chartGramMatrix_apply,g₀,g₁,
      ancientCylinderMetric_eq (hz.1.2.trans_le hb),cylinderSliceMetric_inner]
    ring
  · intro t ht x v w
    exact (ancient_derivative (ht.2.trans_le hb) x v w).hasDerivWithinAt

end BryantBlueprint.SphericalEnd
