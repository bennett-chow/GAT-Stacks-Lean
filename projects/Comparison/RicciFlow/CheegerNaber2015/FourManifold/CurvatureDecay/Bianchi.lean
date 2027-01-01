/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.FourManifold.CurvatureDecay.RefinedKato
import DifferentialGeometry.Geometry.Curvature.Metric.Defs
import DifferentialGeometry.Geometry.Connection.TensorNabla.Iterated.Linearity
import DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.MetricComparison

/-! Closedness and coclosedness of the native curvature tensor of a Ricci-flat metric. -/
noncomputable section
open Bundle
open scoped Manifold ContDiff BigOperators
namespace DifferentialGeometry.FourManifold
open Geometry.Curvature Geometry.Connection Tensor0SBundle Geometry.Operator
local notation "I₄" => Fin 4
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M]

/-- Components of the first covariant derivative of the actual Levi-Civita curvature. -/
def frameNablaCurvature (g : SmoothRiemannianMetric I M) {x : M}
    (b : I₄ → TangentSpace I x) (i a c k l : I₄) : ℝ :=
  totalNabla0SFun 4 (metricCov g) (metricRm04 g) x (vec5 (b i) (b a) (b c) (b k) (b l))

/-- In any orthonormal four-frame the differential Bianchi identity and vanishing
Ricci curvature give both symbol equations, including the contracted equation in the
first curvature slot. -/
theorem frameNablaCurvature_closed_coclosed (g : SmoothRiemannianMetric I M)
    (hflat : ∀ y, metricRicciAt g y = 0) {x : M} (b : Module.Basis I₄ ℝ (TangentSpace I x))
    (hb : ∀ i j, g.inner x (b i) (b j) = if i = j then 1 else 0) :
    let D := frameNablaCurvature g b
    (∀ i a c k l, D i a c k l = -D i c a k l) ∧
      (∀ i a c k l, D i a c k l + D a c i k l + D c i a k l = 0) ∧
      ∀ j k l, ∑ i, D i i j k l = 0 := by
  classical
  intro D
  have hinv := metricInverseInBasis_of_orthonormal g b hb
  obtain ⟨hd,hsk,htr⟩ := levi_civita_bianchi_trace_identities g b _ hinv
  have hRic : metricRicci g = 0 := by ext1 y; exact hflat y
  have hzero : totalNabla0SFun 2 (metricCov g) (metricRicci g) x = 0 := by
    have h := totalNabla0SFun_smul (I := I) (metricCov g) (0:ℝ) (metricRicci g) x
    simpa [hRic] using h
  have htrace (a c k : I₄) : ∑ i, D a i c k i = 0 := by
    have he := htr (b a) (b c) (b k)
    change totalNabla0SFun 2 (metricCov g) (metricRicci g) x _ =
      ∑ i, ∑ j, identityInvMetric i j * D a i c k j at he
    rw [hzero,Tensor0SSpace.zero_apply] at he
    simpa [identityInvMetric,diagonalInvMetric,ite_mul] using he.symm
  have hp (i a c k l : I₄) : D i a c k l = D i k l a c := hsk.2.2 _ _ _ _ _
  have hs (i a c k l : I₄) : D i a c k l = -D i a c l k := hsk.1 _ _ _ _ _
  have hc (i a c k l : I₄) : D i a c k l + D a c i k l + D c i a k l = 0 :=
    hd _ _ _ _ _
  refine ⟨fun i a c k l => hsk.2.1 (b i) (b c) (b a) (b k) (b l),hc,?_⟩
  intro j k l
  have hpoint (i : I₄) : D i i j k l = D l i k j i - D k i j l i := by
    linarith only [hp i i j k l,hc i k l i j,hp k l i i j,hs l i k i j]
  simp_rw [hpoint]
  rw [Finset.sum_sub_distrib,htrace,htrace,sub_self]

set_option maxHeartbeats 800000 in
-- The component estimate elaborates covariant-derivative fibers in the dependent tangent basis.
/-- With the derivative evaluated in any first orthonormal direction, the native
curvature derivative satisfies the strict 2/3 energy fraction of the refined Kato bound. -/
theorem directional_nabla_curvature_bound (g : SmoothRiemannianMetric I M)
    (hflat : ∀ y, metricRicciAt g y = 0) {x : M} (b : Module.Basis I₄ ℝ (TangentSpace I x))
    (hb : ∀ i j, g.inner x (b i) (b j) = if i = j then 1 else 0) (k l : I₄) :
    let D := frameNablaCurvature g b
    3 * (∑ a, ∑ c, D 0 a c k l ^ 2) ≤ 2 * ∑ i, ∑ a, ∑ c, D i a c k l ^ 2 := by
  obtain ⟨hs,hc,ht⟩ := frameNablaCurvature_closed_coclosed g hflat b hb
  exact three_mul_directional_energy_le_two_mul_total
    (fun i a c => frameNablaCurvature g b i a c k l)
    (fun i a c => hs i a c k l)
    (fun i a c => hc i a c k l) (fun j => ht j k l)

end DifferentialGeometry.FourManifold
