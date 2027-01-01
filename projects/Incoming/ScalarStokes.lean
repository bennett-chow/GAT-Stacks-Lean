/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the incoming scalar trace in the Chow–Lu argument.
-/
import ScalarEnergy
import RicciFlow.Geometry.Operator.ScalarLaplacianChain
import RicciFlow.Analysis.Calculus.ConvexLogCutoff
import DifferentialGeometry.Analysis.Elliptic.HarmonicRigidity

/-! # A bounded-above harmonic function and a single comparison pole

Take the finite-volume metric induced by a smooth Kähler metric on the
compact resolution. The test ρ(exp(q) + εP + 2) has compact support.
It suffices to apply ordinary compact-support divergence on the open
manifold. The test does not use an initial trace or a limiting flow.
-/

open Bundle Manifold Set MeasureTheory
open DifferentialGeometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.DivergenceTheorem DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Analysis.ConvexLogCutoff
open scoped ContDiff Manifold

noncomputable section
namespace MMPCheck

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

local notation "Sc" => C^∞⟮I, M; ℝ⟯

private def poleTest (q P : Sc) (ε : ℝ) : Sc :=
  let e : Sc := ⟨fun x => Real.exp (q x), Real.contDiff_exp.contMDiff.comp q.contMDiff⟩
  let f : Sc := ⟨fun x => ε * P x, (contDiff_const.mul contDiff_id :
    ContDiff ℝ ∞ (fun s : ℝ => ε * s)).contMDiff.comp P.contMDiff⟩
  e + f + ContMDiffMap.const 2

private def traceEnergy (g : SmoothRiemannianMetric I M) (q : Sc) (x : M) : ℝ :=
  Real.exp (q x) * g.inner x (gradFun g q x) (gradFun g q x)

private theorem poleTest_laplacian (g : SmoothRiemannianMetric I M) (q P : Sc)
    (hq : ∀ x, ΔG g q x = 0) (ε : ℝ) (x : M) :
    ΔG g (poleTest q P ε) x = traceEnergy g q x + ε * ΔG g P x := by
  have he := Δ_g_comp_smooth g q Real.exp Real.contDiff_exp x
  rw [Real.deriv_exp, Real.deriv_exp, hq, mul_zero, zero_add] at he
  have hs := Δ_g_comp_smooth g P (fun s => ε * s) (contDiff_const.mul contDiff_id) x
  rw [deriv_const_mul_id', deriv_const, zero_mul, add_zero] at hs
  let e : Sc := ⟨fun y => Real.exp (q y), Real.contDiff_exp.contMDiff.comp q.contMDiff⟩
  let f : Sc := ⟨fun y => ε * P y, (contDiff_const.mul contDiff_id :
    ContDiff ℝ ∞ (fun s : ℝ => ε * s)).contMDiff.comp P.contMDiff⟩
  change ΔG g e x = traceEnergy g q x at he
  change ΔG g f x = ε * ΔG g P x at hs
  change ΔG g (e + f + ContMDiffMap.const 2) x = _
  rw [Δ_g_add, Δ_g_add, Δ_g_const, add_zero, he, hs]

variable [T2Space M] [SigmaCompactSpace M]

private theorem traceEnergy_test (g : SmoothRiemannianMetric I M) (q P : Sc)
    {B C : ℝ} (hC : 0 ≤ C) (hb : ∀ x, q x ≤ B) (hq : ∀ x, ΔG g q x = 0)
    (hk : ∀ t : ℝ, IsCompact {x | t ≤ P x}) (hp : ∀ x, -C ≤ ΔG g P x)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ L : M → ℝ, Integrable L (riemannianVolumeMeasure I M g) ∧
      (∫ x, L x ∂riemannianVolumeMeasure I M g) = 0 ∧
      (∀ x, 0 ≤ L x + ε * C) ∧
      (∀ x, -1 ≤ ε * P x → traceEnergy g q x ≤ L x + ε * C) := by
  obtain ⟨hr, _, hz, hd, hbnd, hconv, _⟩ := rho_spec
  let Z := poleTest q P ε
  let W : Sc := ⟨fun x => rho (Z x), hr.contMDiff.comp Z.contMDiff⟩
  have hW : HasCompactSupport (W : M → ℝ) := by
    refine HasCompactSupport.of_support_subset_isCompact (hk ((-Real.exp B - 2) / ε)) ?_
    intro x hx
    change (-Real.exp B - 2) / ε ≤ P x
    rw [div_le_iff₀ hε, mul_comm (P x)]
    by_contra! h
    have hx' : Z x ≤ 0 := by
      change Real.exp (q x) + ε * P x + 2 ≤ 0
      linarith only [h, Real.exp_le_exp.mpr (hb x)]
    exact hx (hz _ hx')
  have hgrad := hasCompactSupport_grad_g g W hW
  refine ⟨ΔG g W, ?_, ?_, ?_⟩
  · exact Continuous.integrable_of_hasCompactSupport_riemannianVolumeMeasure g
      (Δ_g_contMDiff g W).continuous (hasCompactSupport_divergence_g g hgrad)
  · exact integral_divergence_eq_zero_of_hasCompactSupport g (gradG g W) hgrad
  have hlow (x : M) : deriv rho (Z x) * traceEnergy g q x ≤ ΔG g W x + ε * C := by
    have h1 : traceEnergy g q x - ε * C ≤ ΔG g Z x := by
      rw [show ΔG g Z x = _ from poleTest_laplacian g q P hq ε x]
      linarith only [mul_le_mul_of_nonneg_left (hp x) hε.le]
    have h2 := mul_le_mul_of_nonneg_left h1 (hbnd (Z x)).1
    have h3 := mul_le_mul_of_nonneg_right (hbnd (Z x)).2 (mul_nonneg hε.le hC)
    have h4 := mul_nonneg (hconv (Z x)) (metric_inner_self_nonneg g x (gradFun g Z x))
    have he := Δ_g_comp_smooth g Z rho hr x
    change ΔG g W x = _ at he
    rw [he]
    linarith only [h2, h3, h4]
  constructor
  · intro x
    exact (mul_nonneg (hbnd (Z x)).1 (mul_nonneg (Real.exp_pos _).le
      (metric_inner_self_nonneg g x (gradFun g q x)))).trans (hlow x)
  · intro x hx
    have hZ : 1 ≤ Z x := by
      change 1 ≤ Real.exp (q x) + ε * P x + 2
      linarith only [hx, Real.exp_pos (q x)]
    simpa only [hd, Real.smoothTransition.one_of_one_le hZ, one_mul] using hlow x

/-- The finite volume and Laplacian bounds refer to the same auxiliary
metric. The pole need only have compact superlevels and ΔP ≥ -C. -/
theorem scalar_constant_of_pole [ConnectedSpace M] (g : SmoothRiemannianMetric I M)
    (hvol : IsFiniteMeasure (riemannianVolumeMeasure I M g))
    (q P : Sc) {B C : ℝ} (hC : 0 ≤ C) (hb : ∀ x, q x ≤ B) (hq : ∀ x, ΔG g q x = 0)
    (hk : ∀ t : ℝ, IsCompact {x | t ≤ P x}) (hp : ∀ x, -C ≤ ΔG g P x) :
    ∃ c : ℝ, ∀ x, q x = c := by
  let μ := riemannianVolumeMeasure I M g
  let : IsFiniteMeasure μ := hvol
  let : μ.IsOpenPosMeasure := riemannianVolumeMeasure_isOpenPosMeasure g
  have hc : Continuous (traceEnergy g q) := (Real.continuous_exp.comp q.contMDiff.continuous).mul
    (DifferentialGeometry.Analysis.Laplacian.continuous_inner_gradFun_self g q)
  have hz := scalar_energy_zero (μ := μ) hc P.contMDiff.continuous
    (fun x => mul_nonneg (Real.exp_pos _).le (metric_inner_self_nonneg g x (gradFun g q x)))
    (traceEnergy_test g q P hC hb hq hk hp)
  have hgrad (x : M) : gradFun g q x = 0 := by
    by_contra hne
    exact (mul_pos (Real.exp_pos (q x)) (g.pos x _ hne)).ne' (hz x)
  have hloc : IsLocallyConstant (q : M → ℝ) := by
    refine isLocallyConstant_of_mfderiv_eq_zero (q.contMDiff.mdifferentiable (by simp)) ?_
    intro x
    ext v
    rw [← inner_gradFun g q x v, hgrad x]
    exact congrArg (fun L : TangentSpace I x →L[ℝ] ℝ => L v) (map_zero (g.inner x))
  obtain ⟨c, h⟩ := hloc.exists_eq_const
  exact ⟨c, fun x => congrFun h x⟩

end MMPCheck
end
