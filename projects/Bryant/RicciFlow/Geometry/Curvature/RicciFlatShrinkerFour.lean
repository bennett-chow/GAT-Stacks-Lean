/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Curvature.NullityFour
import DifferentialGeometry.Geometry.Metric.RicciSoliton.ScalarRigidity

/-! # Local flatness of Ricci-flat four-dimensional shrinking solitons

The homothetic gradient lies in curvature nullity by the torsion-free
commutator identity. Its nonzero locus is dense even on incomplete charts.
This is the local flatness step for the regular part of a four-dimensional
Ricci-flat cone with its radial shrinking potential (Bamler III, proof of `Thm_dim4_intro`).
-/
noncomputable section
open Bundle Set Filter Manifold
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection
open scoped Manifold ContDiff Topology
namespace RicciFlow.Geometry.Curvature
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

/-- A Ricci-flat shrinking or expanding gradient soliton chart of dimension
four is flat at every point, including the critical points of its potential. -/
theorem metricRm04At_eq_zero_of_ricciFlat_soliton (g : SmoothRiemannianMetric I M)
    (hd : Module.finrank ℝ E = 4) {f : C^∞⟮I, M; ℝ⟯} {σ : ℝ} (hσ : σ ≠ 0)
    (h : gradientRicciSoliton g f σ) (hr : ∀ x a b, ricciTensor g x a b = 0) :
    ∀ x, metricRm04At g x = 0 := by
  let G := gradFun g f
  have hs := gradFun_contMDiff_total_section g f.contMDiff
  have hc (x : M) (v : TangentSpace I x) : (LeviCivita g) G x v = (σ / 2) • v := by
    apply SmoothRiemannianMetric.eq_of_inner_eq g
    intro w
    change g.inner x ((LeviCivita g) (gradFun g f) x v) w = _
    rw [← hessFun_eq_cov_grad g f.contMDiff, map_smul, smul_apply, smul_eq_mul]
    simpa only [hr, zero_add] using h x v w
  have hn (x : M) (a b : TangentSpace I x) :
      riemannOp (LeviCivita g) x a b (G x) = 0 :=
    riemannOp_apply_eq_zero_of_covApply_eq_smul _ (LeviCivita_torsion_eq_zero g) hs hc x a b
  have hdense : Dense {x : M | G x ≠ 0} := by
    intro x
    by_contra hx
    have hzero : ∀ᶠ y in 𝓝 x, G y = (0 : (z : M) → TangentSpace I z) y := by
      rw [mem_closure_iff_frequently, Filter.not_frequently] at hx
      simpa only [Set.mem_ofPred_eq, not_not, Pi.zero_apply] using hx
    have hd₀ := (LeviCivita g).isCovariantDerivativeOnUniv.congr_of_eventuallyEq
      (hs.contMDiffAt.mdifferentiableAt (by simp)) (mdifferentiableAt_zeroSection ..) univ_mem hzero
    change (LeviCivita g) G x = (LeviCivita g) 0 x at hd₀
    rw [(LeviCivita g).zero] at hd₀
    let _ : Nontrivial (TangentSpace I x) := Module.nontrivial_of_finrank_eq_succ
      (show Module.finrank ℝ (TangentSpace I x) = 3 + 1 from hd)
    obtain ⟨v, hv⟩ := exists_ne (0 : TangentSpace I x)
    have hz := (hc x v).symm.trans (DFunLike.congr_fun hd₀ v)
    exact (smul_ne_zero (div_ne_zero hσ two_ne_zero) hv) hz
  let N := fun x : M => normSq0S g x 4 (metricRm04At g x)
  have hN : Continuous N := (DifferentialGeometry.Tensor.RSTensor.normSq0S_smooth g
    (metricRm04 g)).continuous
  have hreg : EqOn N (fun _ => 0) {x : M | G x ≠ 0} := by
    intro x hx
    dsimp only [N]
    exact (normSq0S_eq_zero_iff g x 4 _).mpr
      (metricRm04At_eq_zero_of_ricciFlat_nonzero_nullity g hd x (G x) hx (hn x) (hr x))
  intro x
  exact (normSq0S_eq_zero_iff g x 4 _).mp
    (hreg.closure hN continuous_const (hdense x))

/-- Vanishing scalar on a chart of a nonsteady four-dimensional gradient
soliton already forces the entire chart to be flat. -/
theorem metricRm04At_eq_zero_of_scalarFlat_soliton (g : SmoothRiemannianMetric I M)
    (hd : Module.finrank ℝ E = 4) {f : C^∞⟮I, M; ℝ⟯} {σ : ℝ} (hσ : σ ≠ 0)
    (h : gradientRicciSoliton g f σ) (hR : ∀ x, metricScalarAt g x = 0) :
    ∀ x, metricRm04At g x = 0 := by
  apply metricRm04At_eq_zero_of_ricciFlat_soliton g hd hσ h
  intro x a b
  let s : C^∞⟮I, M; ℝ⟯ := ⟨fun y => metricScalarAt g y, metricScalar_smooth g⟩
  have hs : s = ContMDiffMap.const (I := I) (I' := 𝓘(ℝ)) (M := M) 0 :=
    ContMDiffMap.ext hR
  have hw := gradientRicciSoliton_weightedLaplacian_scalar h x
  change weightedLaplacian g f s x = _ at hw
  rw [hs, weightedLaplacian_apply, Δ_g_const, hR, mul_zero] at hw
  have hz : gradFun g (ContMDiffMap.const (I := I) (I' := 𝓘(ℝ)) (M := M) (n := ∞) 0) x = 0 :=
    gradFun_zero g x
  rw [hz, map_zero, sub_zero, zero_sub] at hw
  have hn : normSq0S g x 2 (metricRicciAt g x) = 0 := by linarith only [hw]
  rw [← metricRicciAt_apply_eq_ricciTensor, (normSq0S_eq_zero_iff g x 2 _).mp hn]
  rfl

end RicciFlow.Geometry.Curvature
