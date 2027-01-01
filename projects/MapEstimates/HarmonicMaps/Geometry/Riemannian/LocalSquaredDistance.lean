/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import DifferentialGeometry.Geometry.Comparison.Distance.Eikonal
import DifferentialGeometry.Geometry.Metric.Distance.LocalBall
import DifferentialGeometry.Geometry.Connection.ChartBridge.Scalar.Gradient


/-!
# Actual local squared-distance potentials without source completeness

Source: Chapter3, `l:stationary:local_radial_tests` and its three equations
in the complete working V150 manuscript.

The radius is qualitative at the given center and neighborhood. Existing
local smoothness, local eikonal and compact-ball theorems are reused; no
curvature-controlled or injectivity-controlled radius is asserted.
-/
noncomputable section
open Bundle Manifold Set Filter DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open scoped Manifold ContDiff Topology ENNReal
namespace DifferentialGeometry.Geometry.Riemannian
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [T2Space M] [SigmaCompactSpace M]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- Every center has an actual compact local metric-ball window on which the
half squared-distance potential is smooth and satisfies its exact eikonal
identity, including at the center. The window lies in the prescribed neighborhood. -/
theorem exists_pos_isCompact_closedBall_squaredDistance_potential
    (g : SmoothRiemannianMetric I M) (p : M) {O : Set M} (hO : O ∈ 𝓝 p) :
    let f := fun q => (1 / 2 : ℝ) * (riemannianEDistOf g p q).toReal ^ 2
    ∃ R : ℝ, 0 < R ∧ IsCompact (riemannianClosedBallOf g p R) ∧
      riemannianClosedBallOf g p R ⊆ O ∧
      ContMDiffOn I 𝓘(ℝ) ∞ f (riemannianBallOf g p R) ∧
      ∀ q ∈ riemannianBallOf g p R,
        g.inner q (gradFun g f q) (gradFun g f q) = 2 * f q := by
  obtain ⟨U, hU, hpU, hsqU⟩ := exists_open_contMDiff_riemannianEDistOf_sq g p
  obtain ⟨W, hW, hpW, heik⟩ := exists_open_gradient_riemannianEDistOf_normSq_eq_one g p
  obtain ⟨R, hR, hRc, hRO⟩ := Metric.exists_pos_isCompact_riemannianClosedBallOf_subset_of_mem_nhds
    g p (inter_mem hO (inter_mem (hU.mem_nhds hpU) (hW.mem_nhds hpW)))
  have hsq : ContMDiffOn I 𝓘(ℝ) ∞
      (fun q => (riemannianEDistOf g p q).toReal ^ 2) U :=
    hsqU.comp (contMDiff_const.prodMk contMDiff_id).contMDiffOn (fun q hq => ⟨hpU, hq⟩)
  have hf : ContMDiffOn I 𝓘(ℝ) ∞
      (fun q => (1 / 2 : ℝ) * (riemannianEDistOf g p q).toReal ^ 2) U :=
    contMDiffOn_const.mul hsq
  have hbc : riemannianBallOf g p R ⊆ riemannianClosedBallOf g p R := by
    intro q hq
    change riemannianEDistOf g p q < ENNReal.ofReal R at hq
    change riemannianEDistOf g p q ≤ ENNReal.ofReal R
    exact hq.le
  dsimp only
  refine ⟨R, hR, hRc, fun q hq => (hRO hq).1,
    hf.mono (fun q hq => (hRO (hbc hq)).2.1), ?_⟩
  intro q hq
  have hqU := (hRO (hbc hq)).2.1
  have hqW := (hRO (hbc hq)).2.2
  have hfa := (hf.contMDiffAt (hU.mem_nhds hqU)).mdifferentiableAt (by simp)
  by_cases hpq : p = q
  · subst q
    have hmin : IsLocalMin (fun q => (1 / 2 : ℝ) * (riemannianEDistOf g p q).toReal ^ 2) p := by
      apply Eventually.of_forall
      intro q
      simp only [riemannianEDistOf_self, ENNReal.toReal_zero, zero_pow (by norm_num : 2 ≠ 0),
        mul_zero]
      positivity
    have hz := gradientFun_eq_zero_of_isLocalMin g hmin hfa
    simpa only [gradient_eq_gradFun, hz, map_zero, riemannianEDistOf_self,
      ENNReal.toReal_zero, zero_pow (by norm_num : 2 ≠ 0), mul_zero] using
      congrArg (fun v => g.inner p v v) hz
  · have hfin : riemannianEDistOf g p q ≠ ⊤ := ne_top_of_lt hq
    have hne : riemannianEDistOf g p q ≠ 0 := by
      let : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional (M := M) I
      let : T3Space M := inferInstance
      let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
      let : IsContinuousRiemannianBundle E (TangentSpace I : M → Type _) :=
        ⟨⟨g.inner, g.contMDiff.continuous, fun _ _ _ => rfl⟩⟩
      let : EMetricSpace M := EMetricSpace.ofRiemannianMetric I M
      have hEnorm : IsMetricNorm (I := I) g :=
        fun x v => tensor0SBundle_enorm_eq_riemannianBundle_enorm g x v
      rw [riemannianEDistOf_eq_riemannianEDist g hEnorm]
      change edist p q ≠ 0
      exact fun h => hpq (edist_eq_zero.mp h)
    have hpos := ENNReal.toReal_pos hne hfin
    have hsqa := hsq.contMDiffAt (hU.mem_nhds hqU)
    have hd : MDifferentiableAt I 𝓘(ℝ)
        (fun y => (riemannianEDistOf g p y).toReal) q := by
      have hs := (Real.contDiffAt_sqrt (ne_of_gt (sq_pos_of_pos hpos))).contMDiffAt.comp q hsqa
      have heq : (fun y => Real.sqrt ((riemannianEDistOf g p y).toReal ^ 2)) =
          (fun y => (riemannianEDistOf g p y).toReal) := by
        funext y
        exact Real.sqrt_sq (ENNReal.toReal_nonneg)
      change ContMDiffAt I 𝓘(ℝ) ∞
        (fun y => Real.sqrt ((riemannianEDistOf g p y).toReal ^ 2)) q at hs
      rw [heq] at hs
      exact hs.mdifferentiableAt (by simp)
    have hg := heik p hpW q hqW hpq hd
    have hpder : HasDerivAt (fun s : ℝ => (1 / 2 : ℝ) * s ^ 2)
        (riemannianEDistOf g p q).toReal (riemannianEDistOf g p q).toReal := by
      convert ((hasDerivAt_id (riemannianEDistOf g p q).toReal).pow 2).const_mul
        (1 / 2 : ℝ) using 1 <;> norm_num
      ring
    have hgrad := gradientFun_comp g hpder.differentiableAt hd
    rw [hpder.deriv] at hgrad
    simp only [gradient_eq_gradFun] at hgrad hg
    rw [hgrad]
    simp only [map_smul, smul_apply, smul_eq_mul, hg]
    ring

end DifferentialGeometry.Geometry.Riemannian
end
