/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.Geometry.Metric.EuclideanCone.RoundSphere
import DifferentialGeometry.Geometry.Metric.Sphere.Round.Intrinsic
import DifferentialGeometry.Geometry.Curvature.Sphere.ConstCurvature
import DifferentialGeometry.Geometry.Comparison.BonnetMyers.Diameter
import Mathlib.Analysis.Normed.Module.Connected

/-! The spherical angular metric agrees with the Riemannian length distance of the round metric.
The exponential formula determines the cosine. Bonnet–Myers selects its branch in [0,π]. -/

noncomputable section

open Bundle Manifold Metric InnerProductGeometry
open scoped Manifold ContDiff ENNReal RealInnerProductSpace

namespace DifferentialGeometry.Geometry

open Riemannian Riemannian.Exponential Riemannian.BonnetMyers

local notation "Euc" n => EuclideanSpace ℝ (Fin n)
local notation "Round" n => sphere (0 : Euc (n + 1)) 1

private local instance sphereDimension (n : ℕ) : Fact (Module.finrank ℝ (Euc (n + 1)) = n + 1) :=
  ⟨by simp⟩

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- In dimensions at least two, the intrinsic distance between unit vectors is their angle. -/
theorem riemannianEDistOf_roundMetric_eq_angle {n : ℕ} [NeZero n] (hn : 2 ≤ n)
    (p q : Round n) :
    riemannianEDistOf (roundMetric (E := Euc (n + 1)) (n := n)) p q =
      ENNReal.ofReal (angle p.val q.val) := by
  let g := roundMetric (E := Euc (n + 1)) (n := n)
  let : NeZero (Module.finrank ℝ (Euc n)) := ⟨by simp [NeZero.ne n]⟩
  let : IsManifold (𝓡 n) 1 (Round n) := IsManifold.of_le (n := ∞) (by decide)
  let : TopologicalSpace.MetrizableSpace (Round n) := Manifold.metrizableSpace (𝓡 n) _
  let : T3Space (Round n) := inferInstance
  let : RiemannianBundle (fun z : Round n => TangentSpace (𝓡 n) z) := ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle (Euc n) (fun z : Round n => TangentSpace (𝓡 n) z) :=
    ⟨⟨g.inner, g.contMDiff.continuous, fun _ _ _ => rfl⟩⟩
  let : EMetricSpace (Round n) := EMetricSpace.ofRiemannianMetric (𝓡 n) _
  let : PseudoEMetricSpace (Round n) :=
    (EMetricSpace.ofRiemannianMetric (𝓡 n) _).toPseudoEMetricSpace
  let : @CompleteSpace (Round n)
    (@PseudoEMetricSpace.toUniformSpace _ ‹PseudoEMetricSpace (Round n)›) :=
    (RiemannianMetricComplete.of_compact g).complete
  let : ConnectedSpace (Round n) := by
    apply Subtype.connectedSpace
    apply isConnected_sphere
    · exact Module.one_lt_rank_of_one_lt_finrank (by simp; omega)
    · norm_num
  have hg : IsMetricNorm g := fun x v => tensor0SBundle_enorm_eq_riemannianBundle_enorm g x v
  have hRic : RicciBoundedBelow g (((Module.finrank ℝ (Euc n) : ℝ) - 1) * 1) := by
    intro x v
    simp [g, roundMetric_ricciTensor]
  have hbound := bonnet_myers_pairwise_edist_le_of_ricci_bound g (by simpa) zero_lt_one hRic hg p q
  rw [IsRiemannianManifold.out (I := 𝓡 n) p q] at hbound
  have hfin : riemannianEDist (𝓡 n) p q ≠ ⊤ := riemannianEDist_ne_top p q
  let r := (riemannianEDist (𝓡 n) p q).toReal
  have hπ : r ≤ Real.pi := by
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hbound
    simpa [r, Real.pi_pos.le] using h
  by_cases hr : r = 0
  · have he : riemannianEDist (𝓡 n) p q = 0 := by
      rw [← ENNReal.ofReal_toReal hfin]
      change ENNReal.ofReal r = 0
      simp [hr]
    have hpq := riemannianEDist_eq_zero_imp_eq p q he
    subst q
    rw [riemannianEDistOf_self, angle_self (ne_zero_of_mem_unit_sphere p), ENNReal.ofReal_zero]
  have hrpos : 0 < r := lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hr)
  obtain ⟨v, hvexp, hvnorm⟩ := minExp_of_ne_top g hg p q hfin
  let w : TangentSpace (𝓡 n) p := r⁻¹ • v
  have hnorm : g.inner p v v = r ^ 2 := by
    rw [← Real.sq_sqrt (gInner_self_nonneg g p v), hvnorm]
  have hw : ‖dIncl (n := n) p w‖ = 1 := by
    have hsq : ‖dIncl (n := n) p w‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq, ← roundMetric_inner]
      change g.inner p (r⁻¹ • v) (r⁻¹ • v) = 1
      rw [gInner_smul_self, hnorm, ← mul_pow, inv_mul_cancel₀ hr, one_pow]
    nlinarith [norm_nonneg (dIncl (n := n) p w)]
  have he := round_exp_val hg p w hw r
  have hwv : r • w = v := by simp [w, smul_smul, hr]
  rw [hwv, hvexp] at he
  have hdot := congrArg (fun z : Euc (n + 1) => ⟪p.val, z⟫) he
  have hpp : ⟪p.val, p.val⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere p, one_pow]
  change ⟪p.val, q.val⟫ = ⟪p.val, Real.cos r • p.val + Real.sin r • dIncl (n := n) p w⟫ at hdot
  simp only [inner_add_right, real_inner_smul_right, hpp, dIncl_orth, mul_one,
    mul_zero, add_zero] at hdot
  have hang : angle p.val q.val = r := by
    rw [angle, norm_eq_of_mem_sphere p, norm_eq_of_mem_sphere q, one_mul, div_one, hdot,
      Real.arccos_cos hrpos.le hπ]
  rw [hang, ENNReal.ofReal_toReal hfin, ← riemannianEDistOf_eq_riemannianEDist g hg]

end DifferentialGeometry.Geometry
