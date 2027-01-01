/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import DifferentialGeometry.Geometry.Metric.SmoothMapLipschitz
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingColumn

/-! # Ambient distance from immersed chart coordinates -/
noncomputable section
open Set Filter MeasureTheory ContinuousAlternatingMap Manifold Bundle
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.ComplexDifferential.ClosedForm
open DifferentialGeometry.ComplexDifferential.Kahler
open DifferentialGeometry.ComplexDifferential.Semipositive
open DifferentialGeometry.ComplexDifferential.DivisorNormal
open DifferentialGeometry.ComplexDifferential.CoordinateLog
open DifferentialGeometry.ComplexDifferential.CoordinateCrossing
open ComplexManifold ComplexManifold.PotentialCurrent
open ComplexManifold.PotentialCurrent.PositivityStokes
namespace DifferentialGeometry.PDE.RicciFlow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
attribute [local instance] ComplexManifold.realIsManifold
attribute [local instance] DifferentialGeometry.normedAddCommGroupTangentSpace
  DifferentialGeometry.normedSpaceTangentSpace
local notation "II" => 𝓘(ℝ, E)
variable [T2Space M] [SigmaCompactSpace M]
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Geometry.Connection

open DifferentialGeometry.Geometry.Curvature

open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.ComplexDifferential.KahlerDirichletHessian
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.VectorField
open scoped InnerProductSpace ENNReal
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

open DifferentialGeometry.Analysis.Parabolic.TimeSobolev

open scoped NNReal

/-- An injective first derivative in a chart controls ambient
distance by coordinate differences on a single neighborhood. -/
def nativeDiscMarkingInverseContract : Prop :=
  ∀ {E N : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup N] [NormedSpace ℂ N]
    {Y : Type*} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y] [PreconnectedSpace Y]
    [ChartedSpace E Y] [IsManifold 𝓘(ℂ, E) ∞ Y]
    (h : SmoothRiemannianMetric 𝓘(ℝ, E) Y) (c : OpenPartialHomeomorph Y E)
    (p : Y) (Ψ : E → N), c ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ Y → p ∈ c.source →
    ContDiffAt ℂ 1 Ψ (c p) → Function.Injective (fderiv ℂ Ψ (c p)) →
    let : PseudoMetricSpace Y := h.toPseudoMetricSpace
    ∃ V ∈ 𝓝 p, ∃ C : ℝ, 0 ≤ C ∧
      ∀ x ∈ V, ∀ y ∈ V, dist x y ≤ C * dist (Ψ (c x)) (Ψ (c y))

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace DifferentialGeometry.normedAddCommGroupTangentSpace
  DifferentialGeometry.normedSpaceTangentSpace in
/-- Strict differentiability gives a two-point estimate on the
same neighborhood where the inverse chart is Lipschitz. -/
theorem native_disc_marking_inverse : nativeDiscMarkingInverseContract := by
  intro E N _ _ _ _ _ Y _ _ _ _ _ _ h c p Ψ hc hp hd hinj
  let d := fderiv ℂ Ψ (c p)
  obtain ⟨K, hK, hanti⟩ := d.toLinearMap.exists_antilipschitzWith
    (LinearMap.ker_eq_bot.mpr hinj)
  have hh := hd.hasStrictFDerivAt (by simp)
  obtain ⟨s, hs, he⟩ := hh.approximates_deriv_on_nhds (c := K⁻¹ / 2)
    (Or.inr (by positivity))
  have hδ : K⁻¹ / 2 < K⁻¹ := NNReal.half_lt_self (inv_pos.mpr hK).ne'
  let D := (K⁻¹ - K⁻¹ / 2)⁻¹
  have ha : AntilipschitzWith D (s.domRestrict Ψ) := by
    change AntilipschitzWith K ⇑d at hanti
    convert! (hanti.domRestrict s).add_lipschitzWith he.lipschitz_sub hδ
    simp [domRestrict, d]
  let : RiemannianBundle (fun x : Y => TangentSpace 𝓘(ℝ, E) x) := ⟨h.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle E (fun x : Y => TangentSpace 𝓘(ℝ, E) x) :=
    ⟨⟨h.inner, h.contMDiff.continuous, fun _ _ _ => rfl⟩⟩
  let : PseudoMetricSpace Y := h.toPseudoMetricSpace
  let : IsRiemannianManifold 𝓘(ℝ, E) Y := ⟨fun _ _ => rfl⟩
  have hsm : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) 1 c.symm (c p) :=
    (contMDiffAt_symm_of_mem_maximalAtlas (ComplexManifold.maximalAtlas_real hc)
      (c.map_source hp)).of_le (by simp)
  obtain ⟨L, t, ht, hL⟩ := hsm.contMDiffWithinAt.exists_lipschitzOnWith
    (convex_univ : Convex ℝ (univ : Set E))
  rw [nhdsWithin_univ] at ht
  refine ⟨c.source ∩ c ⁻¹' (s ∩ t), inter_mem (c.open_source.mem_nhds hp)
    ((c.continuousAt hp).preimage_mem_nhds (inter_mem hs ht)), (L : ℝ) * D,
    mul_nonneg L.coe_nonneg D.coe_nonneg, ?_⟩
  intro x hx y hy
  have hb := hL.dist_le_mul (c x) hx.2.2 (c y) hy.2.2
  rw [c.left_inv hx.1, c.left_inv hy.1] at hb
  rw [mul_assoc]
  exact hb.trans (mul_le_mul_of_nonneg_left
    (ha.le_mul_dist ⟨c x, hx.2.1⟩ ⟨c y, hy.2.1⟩) L.coe_nonneg)

end DifferentialGeometry.PDE.RicciFlow
end
