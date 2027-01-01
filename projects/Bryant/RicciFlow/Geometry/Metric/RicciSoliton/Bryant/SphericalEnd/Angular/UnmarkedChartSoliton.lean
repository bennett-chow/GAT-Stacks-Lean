/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Angular.UnmarkedAmbientPotential
import DifferentialGeometry.Geometry.Operator.Pullback
import DifferentialGeometry.Geometry.Curvature.Naturality.Pullback.LocalCross

/-! # Rescaled soliton identities on a smooth spatial coordinate patch -/

open Set Filter Manifold
open scoped ContDiff Topology Manifold
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Tensor.Coordinates DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.DivergenceTheorem
noncomputable section
namespace BryantBlueprint.SphericalEnd

local notation "I₄" => 𝓘(ℝ, Euc 4)
local notation "V" => EuclideanSpace ℝ (Fin 3) × ℝ
local notation "J" => 𝓘(ℝ, V)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (Euc 4) M] [IsManifold I₄ ∞ M]
    [T3Space M] [SigmaCompactSpace M]
    {g : SmoothRiemannianMetric I₄ M} {f : C^∞⟮I₄, M; ℝ⟯}

/-- Physical centered potential expressed in a chart with origin as basepoint. -/
def spatialChartPotential (f : C^∞⟮I₄, M; ℝ⟯) (c : ℝ) (φ : V → M)
    (hφ : IsLocalDiffeomorph J I₄ ∞ φ) : C^∞⟮J, V; ℝ⟯ :=
  ⟨centeredPotential f c (φ 0) ∘ φ, (centeredPotential f c (φ 0)).contMDiff.comp hφ.contMDiff⟩

/-- Pullback of the spatially rescaled metric in the very same chart. -/
def spatialChartMetric (g : SmoothRiemannianMetric I₄ M) (c : ℝ) (hc : 0 < c)
    (φ : V → M) (hφ : IsLocalDiffeomorph J I₄ ∞ φ) : SmoothRiemannianMetric J V :=
  localPullMetric (scaleMetric (c^2) (sq_pos_of_pos hc) g) φ hφ

/-- The metric, Ricci, scalar, and Hessian occur at the same physical
point with the same rescaling. -/
theorem spatialChart_soliton_identities (hs : SteadySolitonEquations g f)
    (c : ℝ) (hc : 0 < c) (φ : V → M) (hφ : IsLocalDiffeomorph J I₄ ∞ φ) (x : V) :
    let G := spatialChartMetric g c hc φ hφ
    let u := spatialChartPotential f c φ hφ
    let v := gradFun G u x
    u 0 = 0 ∧ G.inner x v v = 1 - c ^ 2 * metricScalarAt G x ∧
      (∀ w, (-2 : ℝ) * ricciTensor G x v w = c * mvfderiv (I := J) (metricScalarAt G) x w) ∧
      ∀ v w, hessFun G u x v w = c * ricciTensor G x v w := by
  let H := scaleMetric (c^2) (sq_pos_of_pos hc) g
  let F := centeredPotential f c (φ 0)
  let G := localPullMetric H φ hφ
  let u := spatialChartPotential f c φ hφ
  have hgrad : mfderiv J I₄ φ x (gradFun G u x) = gradFun H F (φ x) := by
    apply gradFun_unique
    intro w
    obtain ⟨w, rfl⟩ := (hφ.mfderivToContinuousLinearEquiv (by simp) x).surjective w
    change H.inner (φ x) _ (mfderiv J I₄ φ x w) = _
    rw [← localPullMetric_inner H φ hφ x, inner_gradFun]
    change mfderiv J 𝓘(ℝ, ℝ) (F ∘ φ) x w = _
    rw [mfderiv_comp x (F.contMDiff.mdifferentiableAt (by simp))
      (hφ.contMDiff.mdifferentiableAt (by simp))]
    rfl
  refine ⟨centeredPotential_center c (φ 0), ?_, ?_, ?_⟩
  · change G.inner x (gradFun G u x) (gradFun G u x) = 1 - c^2 * metricScalarAt G x
    rw [localPullMetric_inner, hgrad, metricScalarAt_localPull]
    exact centeredPotential_energy hs hc _ _
  · intro w
    change -2 * ricciTensor G x (gradFun G u x) w = c * mvfderiv (I := J) (metricScalarAt G) x w
    have heq : metricScalarAt G = metricScalarAt H ∘ φ := funext (metricScalarAt_localPull H φ hφ)
    rw [ricciTensor_localPull, hgrad, heq, mvfderiv_comp_apply x
      ((metricScalar_smooth H).mdifferentiableAt (by simp))
      (hφ.contMDiff.mdifferentiableAt (by simp))]
    exact centeredPotential_ricci hs hc _ _ _
  · intro v w
    change hessFun G (F ∘ φ) x v w = c * ricciTensor G x v w
    rw [hessFun_localPull, ricciTensor_localPull]
    exact centeredPotential_hessian hs hc _ _ _ _

/-- Smooth axial limit from smooth spatial Gram convergence on a single product
patch of a round cylinder, for the actual pullbacks of a normalized steady soliton. -/
theorem exists_signed_spatialChartPotential
    (hs : SteadySolitonEquations g f) {U K : Set V} (hU : IsOpen U) (hK : IsCompact K)
    (hKU : K ⊆ U) (hconv : Convex ℝ K) (h₀ : (0 : V) ∈ K)
    (c : ℕ → ℝ) (hc : ∀ n, 0 < c n) (hc₀ : Tendsto c atTop (𝓝 0))
    (φ : ℕ → V → M) (hφ : ∀ n, IsLocalDiffeomorph J I₄ ∞ (φ n))
    (G₀ : SmoothRiemannianMetric J V)
    (hg : ∀ i j, MapCInfConvergenceOnCompacts U
      (fun n => chartGramOnE (spatialChartMetric g (c n) (hc n) (φ n) (hφ n)) 0 i j)
      (chartGramOnE G₀ 0 i j))
    (haxis : ∀ x ∈ K, ∀ t : ℝ, coordinateInner G₀ x (0, t) =
      t • ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 3)) ℝ)
    (hker : ∀ x ∈ K, ∀ w : V, coordinateRicci G₀ x w = 0 → w.1 = 0)
    (hparallel : ∀ x ∈ U, ∀ v w, hessFun G₀ Prod.snd x v w = 0) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∃ t : ℝ, (t = 1 ∨ t = -1) ∧
      MapCInfConvergenceOnCompacts (interior K)
        (fun n => ⇑(spatialChartPotential f (c (σ n)) (φ (σ n)) (hφ (σ n))))
        (fun z => t * z.2) := by
  have H (n : ℕ) (x : V) := spatialChart_soliton_identities hs (c n) (hc n) (φ n) (hφ n) x
  exact exists_smooth_signed_potential_of_metric_convergence hU hK hKU hconv h₀ c hc₀
    (fun n => spatialChartMetric g (c n) (hc n) (φ n) (hφ n)) G₀ hg haxis hker hparallel
    (fun n => spatialChartPotential f (c n) (φ n) (hφ n)) (fun n => (H n 0).1)
    (fun n x _ => (H n x).2.1) (fun n x _ => (H n x).2.2.1) (fun n x _ => (H n x).2.2.2)

end BryantBlueprint.SphericalEnd
