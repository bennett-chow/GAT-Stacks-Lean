/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedSmoothLocalPhysicalTrajectory

/-! # Uniform two-sided existence times for points near a regular spacetime point -/
noncomputable section
open Set Filter Bundle
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [BoundarylessManifold I M] [T2Space M]

/-- A common positive time works for every initial point in one neighborhood.
The existence interval includes its two stated faces, which is needed when a
trajectory approaches a putative finite endpoint. -/
theorem closedCharacteristic_uniform_lifespan_near_regular_point
    (Z : (x : M) → TangentSpace I x)
    (smooth : ContMDiff I I.tangent 1 (fun x => (⟨x, Z x⟩ : TangentBundle I M))) (p : M) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ x in 𝓝 p, Icc (-δ) δ ⊆ maximalIntegralCurveInterval Z x := by
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  have op := TauCeti.isOpen_maximalIntegralCurveFlowDomain smooth
  have zero : (p,(0 : ℝ)) ∈ TauCeti.maximalIntegralCurveFlowDomain Z :=
    zero_mem_maximalIntegralCurveInterval (smooth p)
  obtain ⟨U,near,V,around,prod⟩ := mem_nhds_prod_iff.mp (op.mem_nhds zero)
  obtain ⟨a,b,ab,inside⟩ := mem_nhds_iff_exists_Ioo_subset.mp around
  let δ := min (-a) b / 2
  have hδ : 0 < δ := half_pos (lt_min (neg_pos.mpr ab.1) ab.2)
  refine ⟨δ,hδ,?_⟩
  filter_upwards [near] with x hx
  intro r hr
  apply prod (show (x,r) ∈ U ×ˢ V from ⟨hx,inside ?_⟩)
  have h₁ := min_le_left (-a) b
  have h₂ := min_le_right (-a) b
  change a < r ∧ r < b
  dsimp only [δ] at hδ hr
  constructor <;> linarith only [h₁,h₂,hδ,hr.1,hr.2]

end RicciFlow.VolumeDichotomy
