import RicciFlow.CheegerNaber2015.FourManifold.RadialRigidity.Hessian
import RicciFlow.CheegerNaber2015.FourManifold.Cone.Nullity

/-! Vanishing of curvature in a four-dimensional Ricci-flat radial Poisson region. -/
noncomputable section
open Set Manifold Filter
open scoped Manifold ContDiff
namespace DifferentialGeometry.FourManifold
open Geometry.Operator Geometry.Connection Geometry.Curvature
  Tensor0SBundle Geometry.Riemannian.VolumeComparison
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {V : Type*} [TopologicalSpace V] {I : ModelWithCorners ℝ E V} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace V M] [IsManifold I ∞ M] [T2Space M]

/-- At every positive value of a smooth radial squared-distance potential with Δb = 8 and
|∇b|² = 4b, a Ricci-flat four-manifold is locally flat. No cone chart enters the hypotheses. -/
theorem riemannOp_eq_zero_of_radial_poisson (g : SmoothRiemannianMetric I M)
    (hn : Module.finrank ℝ E = 4) (hRic : ∀ y, ricciTensor g y = 0)
    {b : M → ℝ} (hb : ContMDiff I 𝓘(ℝ) ∞ b)
    (hΔ : ∀ y, laplacian (LeviCivita g) g b y = 8)
    (he : ∀ y, normGradSqFun g b y = 4 * b y) {x : M} (hx : 0 < b x) :
    riemannOp (LeviCivita g) x = 0 := by
  let : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  have hnon : ricciBoundedBelowOn g univ 0 := by
    intro y _ v
    rw [hRic y]
    simp
  have hH y := hessian_eq_twice_metric_of_radial_poisson g isOpen_univ hb.contMDiffOn hnon
    (fun z _ => by rw [hΔ z, hn]; norm_num) (fun z _ => he z) (mem_univ y)
  let v := gradFun g b x
  let k := Real.sqrt (4 * b x)
  have hk : 0 < k := Real.sqrt_pos.mpr (by positivity)
  have hnorm : g.inner x v v = k ^ 2 := (he x).trans (Real.sq_sqrt (by positivity)).symm
  apply riemannOp_eq_zero_of_four_dimensional_nullity g x hn (k⁻¹ • v) _ _ (fun a c => by
    rw [hRic x]; rfl)
  · simp only [map_smul, smul_apply, smul_eq_mul, hnorm]
    field_simp
  · intro a c w
    have hnull := riemannOp_grad_eq_zero_of_radial_hessian g hb hH x a c
    change riemannOp (LeviCivita g) x a c v = 0 at hnull
    rw [metricRm04StandardAt_apply,PDE.RicciFlow.metricRm04At_inner]
    change g.inner x (riemannOp (LeviCivita g) x a c (k⁻¹ • v)) w = 0
    simp only [map_smul,hnull,smul_zero,map_zero,zero_apply]

end DifferentialGeometry.FourManifold
