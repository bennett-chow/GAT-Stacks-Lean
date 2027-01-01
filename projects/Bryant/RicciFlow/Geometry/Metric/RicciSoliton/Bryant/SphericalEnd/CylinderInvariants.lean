/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Cylinder.CylinderCurvature
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Cylinder.TensorBlocks

/-! # The scalar invariants of the three-sphere times the real line

These are the target values of the two ratios in Bamler–Chow–Deng–Ma–Zhang,
equation (3.19). They hold at every point at every positive horizontal scale.
-/

noncomputable section
open Bundle Manifold
open scoped Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Metric
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Tensor.Coordinates
namespace BryantLaw
private local instance : Fact (Module.finrank ℝ LinkAmbient = 3 + 1) := ⟨by simp [LinkAmbient]⟩
local notation "P" => ModelWithCorners.prod (𝓡 3) 𝓘(ℝ)
local notation "E₃" => EuclideanSpace ℝ (Fin 3)
local notation "g₃" => roundLinkMetric

/-- The scalar curvature is spatially constant on each cylinder slice. -/
theorem scalar_shrinking_cylinder {a : ℝ} (ha : 0 < a) (p : RoundLink × ℝ) :
    metricScalarAt (cylinderMetric (scaleMetric a ha g₃)) p = 6 / a := by
  let G := cylinderMetric (scaleMetric a ha g₃)
  have he : ((ricciSharp G p).toLinearMap : (E₃ × ℝ) →ₗ[ℝ] (E₃ × ℝ)) =
      LinearMap.prodMap ((2 / a) • (LinearMap.id : E₃ →ₗ[ℝ] E₃)) (0 : ℝ →ₗ[ℝ] ℝ) := by
    apply LinearMap.ext
    exact ricciSharp_shrinking_cylinder ha p
  have ht := congrArg (LinearMap.trace ℝ (E₃ × ℝ)) he
  refine (metricScalar_eq_trace_ricciSharp _ p).trans (ht.trans ?_)
  rw [LinearMap.trace_prodMap', map_smul, LinearMap.trace_id, map_zero]
  simp only [finrank_euclideanSpace_fin, smul_eq_mul, add_zero]
  ring

/-- Both scale-invariant curvature ratios at the cylinder limit. -/
theorem curvature_ratios_shrinking_cylinder {a : ℝ} (ha : 0 < a) (x : RoundLink) (z : ℝ) :
    let G := cylinderMetric (scaleMetric a ha g₃)
    let p := (x, z)
    ΔG G ⟨metricScalarAt G, metricScalar_smooth G⟩ p / metricScalarAt G p ^ 2 = 0 ∧
      normSq0S G p 2 (metricRicciAt G p) / metricScalarAt G p ^ 2 = 1 / 3 := by
  let G := cylinderMetric (scaleMetric a ha g₃)
  let p := (x, z)
  have hR : (⟨metricScalarAt G, metricScalar_smooth G⟩ : C^∞⟮P, RoundLink × ℝ; ℝ⟯) =
      ContMDiffMap.const (6 / a) := ContMDiffMap.ext (scalar_shrinking_cylinder ha)
  dsimp only
  change ΔG G _ p / metricScalarAt G p ^ 2 = 0 ∧ _
  constructor
  · rw [hR, Δ_g_const, zero_div]
  have hpair (v w : TangentSpace P (x, z)) : metricRicciAt G p (vec2 (I := P) v w) =
      2 * (g₃).inner x v.1 w.1 :=
    (metricRicciAt_apply_eq_ricciTensor G p v w).trans (ricci_shrinking_cylinder ha p v w)
  have hright (v : TangentSpace (𝓡 3) x) : 2 * (g₃).inner x v 0 = 0 := by
    rw [((g₃).inner x v).map_zero, mul_zero]
  have hleft (v : TangentSpace (𝓡 3) x) : 2 * (g₃).inner x 0 v = 0 := by
    rw [(g₃).symm]
    exact hright v
  have hblock := normSq_cylinder_blocks g₃ ha x z (metricRicciAt G p)
    ((2 : ℝ) • metricTensor0S g₃ x) 0 0
    (fun v w => by
      exact (hpair (v,0) (w,0)).trans (by
        simp [metricTensor0S_apply, vec2]))
    (fun v => ⟨(hpair (v,0) (0,1)).trans (hright v), (hpair (0,1) (v,0)).trans (hleft v)⟩)
    ((hpair (0,1) (0,1)).trans (hright 0))
  obtain ⟨b, hb⟩ := exists_orthonormal_basis g₃ x
  have hid := normSq0S_metricTensor0S_eq_card g₃ b _ (metricInverseInBasis_of_orthonormal g₃ b hb)
  have hz : normSq0S g₃ x 1 0 = 0 := (normSq0S_eq_zero_iff g₃ x 1 0).mpr rfl
  rw [normSq0S_smul, hid, hz] at hblock
  change normSq0S G p 2 (metricRicciAt G p) / metricScalarAt G p ^ 2 = _
  rw [hblock, scalar_shrinking_cylinder]
  have hdim : Module.finrank ℝ (TangentSpace (𝓡 3) x) = 3 := finrank_euclideanSpace_fin
  rw [Fintype.card_fin, hdim]
  field_simp [ha.ne']
  norm_num

end BryantLaw
