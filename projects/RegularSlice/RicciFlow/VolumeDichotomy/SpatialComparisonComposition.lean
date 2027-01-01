/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.SpatialNoncollapseFromCharts
import RicciFlow.VolumeDichotomy.WorldlinePartialMap

/-! # Composing the regular comparison chart with the inverse physical chart -/
noncomputable section
open Set Filter Function TopologicalSpace DifferentialGeometry
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {D : Type*} [TopologicalSpace D] [ChartedSpace F D] [IsManifold 𝓘(ℝ, F) ∞ D]
  {M N : Type*} [TopologicalSpace M] [TopologicalSpace N] [ChartedSpace E M] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ M] [IsManifold 𝓘(ℝ, E) ∞ N]

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [IsManifold 𝓘(ℝ, F) ∞ D]
  [IsManifold 𝓘(ℝ, E) ∞ M] [IsManifold 𝓘(ℝ, E) ∞ N] in
/-- Both differential evaluations are at the same physical representative. -/
theorem push_composed_chart_vector
    (e : PartialDiffeomorph 𝓘(ℝ, F) 𝓘(ℝ, E) D N ∞)
    (Φ : PartialDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) M N ∞)
    {x : D} (hx : x ∈ (e.trans Φ.symm).source) (v : TangentSpace 𝓘(ℝ, F) x) :
    mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) Φ ((e.trans Φ.symm) x)
      (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) (e.trans Φ.symm) x v) = mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) e x v := by
  let ψ := e.trans Φ.symm
  have hnear : ((Φ : M → N) ∘ (ψ : D → M)) =ᶠ[𝓝 x] (e : D → N) := by
    filter_upwards [ψ.open_source.mem_nhds hx] with y hy
    exact Φ.right_inv hy.2
  have h := mfderiv_comp_apply x (Φ.mdifferentiableAt (by simp) (Φ.map_target hx.2))
    (ψ.mdifferentiableAt (by simp) hx) v
  rw [hnear.mfderiv_eq] at h
  exact h.symm

omit [FiniteDimensional ℝ F] in
/-- Compactly contained smooth, twice-comparable charts on both sides of
a common closed flow yield the spatial comparison for scalar noncollapse. -/
theorem spatialScalarComparisonChart_of_common_closed_map
    (g : SmoothRiemannianMetric 𝓘(ℝ, F) D) (G : SmoothRiemannianMetric 𝓘(ℝ, E) N)
    (g₀ : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (e : PartialDiffeomorph 𝓘(ℝ, F) 𝓘(ℝ, E) D N ∞)
    (Φ : PartialDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) M N ∞) (p : D) (r : ℝ)
    (K : Set D) (hK : K = riemannianClosedBallOf g p (3 * r / 4)) (hc : IsCompact K)
    (hsrc : K ⊆ (e.trans Φ.symm).source)
    (hleft : ∀ x ∈ K, ∀ v : TangentSpace 𝓘(ℝ, F) x,
      let w := mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) e x v
      g.inner x v v ≤ 2 * G.inner (e x) w w ∧ G.inner (e x) w w ≤ 2 * g.inner x v v)
    (hright : ∀ x ∈ K, ∀ v : TangentSpace 𝓘(ℝ, E) (Φ.symm (e x)),
      let w := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) Φ (Φ.symm (e x)) v
      let y := Φ.symm (e x)
      g₀.inner y v v ≤ 2 * G.inner (Φ y) w w ∧ G.inner (Φ y) w w ≤ 2 * g₀.inner y v v)
    (hscal : ∀ x ∈ K, metricScalarAt g₀ (Φ.symm (e x)) ≤ ((r/4)⁻¹)^2) :
    Nonempty (SpatialScalarComparisonChart g g₀ p r) := by
  subst K
  let ψ := e.trans Φ.symm
  refine ⟨⟨ψ,hc,hsrc,?_,hscal⟩⟩
  intro x hx v
  let w := mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) ψ x v
  have h₁ := hleft x hx v
  have h₂ := hright x hx w
  dsimp only at h₁ h₂
  have hd := push_composed_chart_vector e Φ (hsrc hx) v
  change mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) Φ (Φ.symm (e x)) w = _ at hd
  have heq : Φ (Φ.symm (e x)) = e x := Φ.right_inv (hsrc hx).2
  rw [hd,heq] at h₂
  change g.inner x v v ≤ 2^2 * g₀.inner (Φ.symm (e x)) w w ∧
    g₀.inner (Φ.symm (e x)) w w ≤ 4*g.inner x v v
  constructor <;> linarith [h₁.1,h₁.2,h₂.1,h₂.2]

end RicciFlow.VolumeDichotomy
