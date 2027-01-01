/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Fields.LocalSobolevSolution

/-! # The interior weak equation for the first derivative of the global solution -/

noncomputable section
open Bundle Filter Set Manifold MeasureTheory
open scoped Topology Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Integral.DivergenceTheorem

namespace BryantBlueprint

local notation "I₄" => 𝓘(ℝ, Euc 4)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (Euc 4) M]
  [IsManifold I₄ ∞ M] [T3Space M] [SigmaCompactSpace M] {g : SmoothRiemannianMetric I₄ M}
  {f : C^∞⟮I₄, M; ℝ⟯} (F : MeasurableTangentFrame g)
local notation "ι" => Fin (Module.finrank ℝ (Euc 4))
local notation "μ" => riemannianVolumeMeasure I₄ M g
local notation "V₄" => EuclideanSpace ℝ ι
local notation "D₄" => EuclideanSpace ℝ (ι × ι)
local notation "G" => Lp V₄ 2 μ × Lp D₄ 2 μ
local notation "Vec" => Cₛ^∞⟮I₄; Euc 4, (TangentSpace I₄ : M → Type _)⟯
local notation "D" => dirichletTestFields (univ : Set M)
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- If a cutoff equals one on the support of the test, its first-order
graph has exactly the weak equation of the uncut distributional solution. -/
theorem local_graph_weak_equation (Q : Vec) {v : M → V₄}
    (hsol : ∀ W : D, (∫ x, inner ℝ (v x) (F.valueL2 f (dirichletTestLaplacian g (-f) W) x) ∂μ) =
      ∫ x, Real.exp (f x) * g.inner x (Q x) (W.val x) ∂μ)
    {χ : C^∞⟮I₄, M; ℝ⟯} {T : G} (hT : T ∈ F.dirichletGraph f univ)
    (hcut : T.1 =ᵐ[μ] fun x => χ x • v x) (W : D) (hone : ∀ x ∈ tsupport W.val, χ x = 1) :
    inner ℝ T.2 (F.derivL2 f W) = -∫ x, Real.exp (f x) * g.inner x (Q x) (W.val x) ∂μ := by
  let L := dirichletTestLaplacian g (-f) W
  have hL : ∀ᵐ x ∂μ, F.valueL2 f L x = Real.exp (f x/2) • F.coords x (L.val x) :=
    (F.weightedCoords_memLp f L.val (dirichletTestFields_hasCompactSupport L)).coeFn_toLp
  rw [← hsol W, ← neg_inj, neg_neg, ← dirichletGraph_testLaplacian F hT W, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hcut, hL] with x hx hl
  change inner ℝ (T.1 x) (F.valueL2 f L x) = inner ℝ (v x) (F.valueL2 f L x)
  rw [hx]
  by_cases hs : x ∈ tsupport W.val
  · rw [hone x hs, one_smul]
  · have hloc : ∀ᶠ y in 𝓝 x, W.val y = (0 : TangentSpace I₄ y) :=
      Filter.eventually_of_mem ((isClosed_tsupport W.val).isOpen_compl.mem_nhds hs)
        fun _ hy => image_eq_zero_of_notMem_tsupport hy
    have hz : L.val x = 0 := weightedVectorLaplacianSection_zero g (-f) W.val hloc
    have hc : F.coords x 0 = 0 := by ext i; exact (g.inner x (F.vec i x)).map_zero
    rw [hl, hz, hc, smul_zero, inner_zero_right, inner_zero_right]

end BryantBlueprint
