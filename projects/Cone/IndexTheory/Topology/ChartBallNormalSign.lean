import IndexTheory.Geometry.SmoothDomainLevelNormal
import IndexTheory.Topology.BallDomainAtlas
import DifferentialGeometry.Geometry.Boundary.ExtremumNormal

/-! # The inner-boundary normal points into the deleted coordinate ball -/
noncomputable section
open Bundle Set Metric Manifold Filter
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Boundary
open DifferentialGeometry.Integral.DivergenceTheorem.WithBoundary

namespace DifferentialGeometry.Topology.SmoothBoundaryAtlas
variable {n : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin (n+1))) M]
  [IsManifold (𝓡 (n+1)) ∞ M] [T2Space M] {K : Set M}
private local instance : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n+1))) = n+1) := ⟨by simp⟩

omit [IsManifold (𝓡 (n+1)) ∞ M] [T2Space M] in
private theorem negative_chart_radius_mvfderiv
    (c : BallChart (n+1) (𝓡 (n+1)) M) {x : M} (hx : x ∈ c.chart.target)
    (v : TangentSpace (𝓡 (n+1)) x) :
    mvfderiv (I := 𝓡 (n+1)) (fun y => -‖c.chart.symm y‖ ^ 2) x v =
      -2 * inner ℝ (c.chart.symm x)
        (mfderiv (𝓡 (n+1)) (𝓡 (n+1)) c.chart.symm x v) := by
  let E := EuclideanSpace ℝ (Fin (n+1))
  have hc := c.chart.symm.mdifferentiableAt (by simp) hx
  have hf : MDifferentiableAt (𝓡 (n+1)) 𝓘(ℝ,ℝ) (fun y : E => ‖y‖ ^ 2) (c.chart.symm x) :=
    ((contDiff_norm_sq (n := ∞) (𝕜 := ℝ) (E := E)).contMDiff.mdifferentiableAt (by simp))
  change mvfderiv (I := 𝓡 (n+1)) (-(fun y => ‖c.chart.symm y‖ ^ 2)) x v = _
  rw [mvfderiv_neg]
  change -(mvfderiv (I := 𝓡 (n+1)) ((fun y : E => ‖y‖ ^ 2) ∘ c.chart.symm) x v) = _
  rw [mvfderiv_comp_apply x hf hc v,mvfderiv_eq_fderiv,fderiv_norm_sq_apply]
  change -((2 • innerSL ℝ (c.chart.symm x))
    (mfderiv (𝓡 (n+1)) (𝓡 (n+1)) c.chart.symm x v)) = _
  rw [two_smul]
  change -(inner ℝ (c.chart.symm x) (mfderiv (𝓡 (n+1)) (𝓡 (n+1)) c.chart.symm x v) +
    inner ℝ (c.chart.symm x) (mfderiv (𝓡 (n+1)) (𝓡 (n+1)) c.chart.symm x v)) = _
  ring

/-- On the boundary of a domain outside an actual coordinate ball, its outward
normal has strictly negative radial component in those same coordinates. -/
theorem chart_radius_outwardNormal_neg_of_subset_compl_ball
    (C : SmoothBoundaryAtlas (𝓡 (n+1)) (n+1) K)
    (g : SmoothRiemannianMetric (𝓡 (n+1)) M)
    (c : BallChart (n+1) (𝓡 (n+1)) M)
    (hK : K ⊆ (c.chart '' ball (0 : EuclideanSpace ℝ (Fin (n+1))) 1)ᶜ) :
    let _ := C.toChartedSpace
    let _ := C.isManifold
    ∀ (x : BoundaryManifold (𝓡∂ (n+1)) K)
      (z : sphere (0 : EuclideanSpace ℝ (Fin (n+1))) 1),
      x.val.val = c.chart z.val →
      inner ℝ z.val (mfderiv (𝓡 (n+1)) (𝓡 (n+1)) c.chart.symm x.val.val
        (mfderiv (𝓡∂ (n+1)) (𝓡 (n+1)) (Subtype.val : K → M) x.val
          (outwardNormal (C.inducedMetric g) x))) < 0 := by
  let _ := C.toChartedSpace
  let _ := C.isManifold
  dsimp only
  intro x z hx
  let E := EuclideanSpace ℝ (Fin (n+1))
  let f : M → ℝ := fun y => -‖c.chart.symm y‖ ^ 2
  have hzt : z.val ∈ c.chart.source := c.sphere_subset_source z.property
  have hxt : x.val.val ∈ c.chart.target := hx ▸ c.chart.map_source' hzt
  have hzx : c.chart.symm x.val.val = z.val := by rw [hx]; exact c.chart.left_inv' hzt
  have hzn : ‖z.val‖ = 1 := mem_sphere_zero_iff_norm.mp z.property
  have hf : MDifferentiableAt (𝓡 (n+1)) 𝓘(ℝ,ℝ) f x.val.val :=
    (((contDiff_norm_sq (n := ∞) (𝕜 := ℝ) (E := E)).contMDiff.mdifferentiableAt (by simp)).comp x.val.val
      (c.chart.symm.mdifferentiableAt (by simp) hxt)).neg
  have hreg : mfderiv (𝓡 (n+1)) 𝓘(ℝ,ℝ) f x.val.val ≠ 0 := by
    let Q := (c.chart.symm.isLocalDiffeomorphAt (𝓡 (n+1)) (𝓡 (n+1)) ∞ hxt).mfderivToContinuousLinearEquiv (by simp)
    obtain ⟨v,hv⟩ := Q.surjective z.val
    intro hz
    have he := negative_chart_radius_mvfderiv c hxt v
    change mvfderiv (I := 𝓡 (n+1)) f x.val.val v = _ at he
    rw [show mvfderiv (I := 𝓡 (n+1)) f x.val.val v = 0 from congrArg (fun L => L v) hz] at he
    change 0 = -2 * inner ℝ (c.chart.symm x.val.val) (Q v : E) at he
    erw [hzx,hv,real_inner_self_eq_norm_sq,hzn] at he
    norm_num at he
  have hmax : IsLocalMax (f ∘ (Subtype.val : K → M)) x.val := by
    filter_upwards [(C.contMDiff_subtype_val.continuous.continuousAt).preimage_mem_nhds
      (c.chart.open_target.mem_nhds hxt)] with y hy
    change -‖c.chart.symm y.val‖ ^ 2 ≤ -‖c.chart.symm x.val.val‖ ^ 2
    rw [hzx,hzn]
    have hyge : 1 ≤ ‖c.chart.symm y.val‖ := by
      by_contra hn
      have hyn : c.chart.symm y.val ∈ ball (0 : E) 1 := mem_ball_zero_iff.mpr (lt_of_not_ge hn)
      exact hK y.property ⟨c.chart.symm y.val,hyn,c.chart.right_inv' hy⟩
    nlinarith [norm_nonneg (c.chart.symm y.val)]
  let ν := mfderiv (𝓡∂ (n+1)) (𝓡 (n+1)) (Subtype.val : K → M) x.val
    (outwardNormal (C.inducedMetric g) x)
  have hν := C.inclusion_outwardNormal_eq_levelSetOutwardNormal g x f hf hreg hmax
  have hp : 0 < mvfderiv (I := 𝓡 (n+1)) f x.val.val ν := by
    rw [show ν = levelSetOutwardNormal g f x.val.val from hν,mvfderiv_levelSetOutwardNormal]
    exact Real.sqrt_pos.mpr (lt_of_le_of_ne (normGradSqFun_nonneg g f x.val.val)
      (Ne.symm (mt normGradSqFun_eq_zero_iff.mp hreg)))
  rw [negative_chart_radius_mvfderiv c hxt ν,hzx] at hp
  change inner ℝ z.val (mfderiv (𝓡 (n+1)) (𝓡 (n+1)) c.chart.symm x.val.val ν) < 0
  exact (show ∀ a : ℝ, 0 < -2 * a → a < 0 from by intro a ha; linarith) _ hp

end DifferentialGeometry.Topology.SmoothBoundaryAtlas
