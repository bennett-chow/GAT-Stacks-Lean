/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.Interval
import RicciFlow.Geometry.Operator.DifferentialCotangentGradient
import DifferentialGeometry.Geometry.Operator.Gradient.NormSquared
import DifferentialGeometry.Geometry.Operator.Gradient.Composition
import DifferentialGeometry.Geometry.Operator.Scalar.Calculus
import DifferentialGeometry.Geometry.Operator.Gradient.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.CovariantTimeNorm
import DifferentialGeometry.Geometry.Operator.WeightedLaplacianTensorNorm
import DifferentialGeometry.Geometry.Connection.Laplacian.CovariantTensor
import Mathlib.Geometry.Manifold.VectorBundle.Basic
import Mathlib.Analysis.Calculus.TangentCone.Real

/-! # Positive regularization of raw tensor length on a closed Ricci-flow band

The consumer-local argument uses the actual covariant time norm law and the
canonical spatial norm-square law. The exact squared-gradient term precedes
Cauchy--Schwarz, as required by the correction to Bamler, arXiv:2009.03243v2,
`RF-30-arxiv-2.tex`, `eq_up_eps_der`. The plus Ricci correction agrees with
Chow, GSM235, `tex/Appendix-A.tex`, `sec: append Uhlenbeck`.
-/

set_option autoImplicit false
noncomputable section
open Set Bundle Manifold DifferentialGeometry DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open scoped Manifold ContDiff Topology
universe uE uH uM

namespace DifferentialGeometry.PDE.RicciFlow

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type uH} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type uM} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [I.Boundaryless]

omit [T2Space M] [I.Boundaryless] in
private theorem gradient_eq_grad (g : SmoothRiemannianMetric I M)
    (f : M → ℝ) (x : M) : gradientFun g f x = gradFun g f x := rfl

omit [T2Space M] [I.Boundaryless] in
private theorem differential_energy_eq_gradient (g : SmoothRiemannianMetric I M)
    (f : M → ℝ) (x : M) :
    normSq0S g x 1 (differential1FormFun (I := I) f x) = normGradSqFun g f x := by
  rw [normSq0S_eq_inner, inner0S_one_eq_cotangent, ← cotangentMetricData_inner]
  have h := (differential1FormFun_sharp_inner_apply g f f x).2.1
  simpa only [gradient_eq_grad, normGradSqFun] using h

omit [T2Space M] [I.Boundaryless] in
private theorem raw_time_differentiable {l : ℕ} {x : M}
    (A : ℝ → Tensor0SSpace l I x) (J : Set ℝ) (t : ℝ)
    (hA : ContMDiffWithinAt 𝓘(ℝ) (I.prod 𝓘(ℝ, Tensor0SModel l ℝ E)) ∞
      (fun r => (⟨x, A r⟩ : TotalSpace (Tensor0SModel l ℝ E)
        (fun z : M => Tensor0SSpace l I z))) J t) :
    DifferentiableWithinAt ℝ A J t := by
  let tr := trivializationAt (Tensor0SModel l ℝ E)
    (fun z : M => Tensor0SSpace l I z) x
  have hx : x ∈ tr.baseSet := mem_baseSet_trivializationAt _ _ x
  have hc := (Bundle.contMDiffWithinAt_totalSpace.mp hA).2
  have hcoord : ContDiffWithinAt ℝ ∞
      (fun r => tr.continuousLinearMapAt ℝ x (A r)) J t := by
    apply ContMDiffWithinAt.contDiffWithinAt
    apply hc.congr
    · intro r _
      exact tr.continuousLinearMapAt_apply_of_mem ℝ hx (A r)
    · exact tr.continuousLinearMapAt_apply_of_mem ℝ hx (A t)
  have hd := (tr.symmL ℝ x).differentiableAt.comp_differentiableWithinAt t
    (hcoord.differentiableWithinAt (by simp))
  have heq : (fun r => tr.symmL ℝ x (tr.continuousLinearMapAt ℝ x (A r))) = A := by
    funext r
    exact tr.symmL_continuousLinearMapAt hx (A r)
  simp only [Function.comp_def] at hd
  rw [heq] at hd
  exact hd

private theorem norm_time_derivative_Icc
    (g : ℝ → SmoothRiemannianMetric I M) (l : ℕ)
    (A : (r : ℝ) → (z : M) → Tensor0SSpace l I z)
    (c d : ℝ) (hcd : c < d)
    (hg : RicciFlow.Geometry.Flow.IsRicciFlowOn g (Icc c d))
    (hA : ContMDiffOn (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, Tensor0SModel l ℝ E)) ∞
      (fun p : ℝ × M =>
        (⟨p.2, A p.1 p.2⟩ : TotalSpace (Tensor0SModel l ℝ E)
          (fun z : M => Tensor0SSpace l I z))) (Icc c d ×ˢ (univ : Set M)))
    (x : M) (t : ℝ) (ht : t ∈ Icc c d) :
    HasDerivWithinAt (fun r => normSq0S (g r) x l (A r x))
      (2 * inner0S (g t) x l
        (covariantTimeDerivWithin g (fun r => A r x) (Icc c d) t) (A t x))
      (Icc c d) t := by
  have hcurve : ContMDiffOn 𝓘(ℝ) (I.prod 𝓘(ℝ, Tensor0SModel l ℝ E)) ∞
      (fun r => (⟨x, A r x⟩ : TotalSpace (Tensor0SModel l ℝ E)
        (fun z : M => Tensor0SSpace l I z))) (Icc c d) :=
    hA.comp (contMDiffOn_id.prodMk contMDiffOn_const)
      (fun _ hr => ⟨hr, mem_univ x⟩)
  have hd := raw_time_differentiable (fun r => A r x) (Icc c d) t (hcurve t ht)
  obtain ⟨basis, horth⟩ := exists_orthonormal_basis (g t) x
  apply hasDerivWithinAt_normSq0S_covariantTime g (fun r => A r x)
    (derivWithin (fun r => A r x) (Icc c d) t) (Icc c d) t
    (uniqueDiffOn_Icc hcd t ht) basis horth (hg.equation t ht x)
  intro v
  convert (tensor0SEvalCLM (I := I) v).hasFDerivAt.comp_hasDerivWithinAt
    t hd.hasDerivWithinAt using 1 <;> rfl

private theorem spatial_norm_square (g : SmoothRiemannianMetric I M) {l : ℕ}
    (A : Tensor0SField (𝕜 := ℝ) (I := I) (M := M) (n := ∞) l) (x : M) :
    laplacian (LeviCivita g) g (fun z => normSq0S g z l (A z)) x =
      2 * inner0S g x l
        (rawBundleConnLap g ((LeviCivita g).multilinear l) (fun z => A z) x) (A x) +
      2 * normSq0S g x (l + 1) (metricNabla0S g A x) := by
  let U := fun z => normSq0S g z l (A z)
  have hU := DifferentialGeometry.Tensor.RSTensor.normSq0S_smooth g A
  let u : C^∞⟮I, M; ℝ⟯ := ⟨U, hU⟩
  let f0 : C^∞⟮I, M; ℝ⟯ := ⟨fun _ => 0, contMDiff_const⟩
  have hz : ∀ z : M, gradFun g f0 z = 0 := by
    intro z
    change gradientFun g (fun _ : M => 0) z = 0
    exact gradientFun_const g 0 z
  have hr : weightedRoughLaplacian0S g f0 A x = roughLap0SField g A x := by
    unfold weightedRoughLaplacian0S
    rw [hz x]
    simp only [map_zero, sub_zero]
    rfl
  have hsp := weightedLaplacian_normSq0S g f0 A x
  change weightedLaplacian g f0 u x =
    2 * inner0S g x l (weightedRoughLaplacian0S g f0 A x) (A x) +
      2 * normSq0S g x (l + 1) (metricNabla0S g A x) at hsp
  rw [weightedLaplacian_apply, hz x, hr] at hsp
  simp only [map_zero, zero_apply, sub_zero] at hsp
  rw [← laplacian_levi_eq g hU x] at hsp
  rw [rawBundleConnLap_multilinear_eq_roughLap0SField g A x]
  exact hsp

omit [T2Space M] [I.Boundaryless] in
private theorem laplacian_div_const_smooth (g : SmoothRiemannianMetric I M)
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f) (N : ℝ) (x : M) :
    laplacian (LeviCivita g) g (fun z => f z / N) x =
      laplacian (LeviCivita g) g f x / N := by
  have heq : (fun z => f z / N) = (1 / N) • f := by
    funext z
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  rw [heq, laplacian_const_smul (LeviCivita g) g (1 / N)
    (fun z => hf.mdifferentiable (by simp) z) (gradientFun_mdiffAt g hf x)]
  ring

omit [I.Boundaryless] in
private theorem normalized_gradient_energy (g : SmoothRiemannianMetric I M) {l : ℕ}
    (A : Tensor0SField (𝕜 := ℝ) (I := I) (M := M) (n := ∞) l)
    (N : ℝ) (hN : 0 < N) (x : M) :
    normGradSqFun g (fun z => normSq0S g z l (A z) / N) x ≤
      4 * (normSq0S g x l (A x) / N) *
        normSq0S g x (l + 1) (metricNabla0S g A x) / N := by
  let U := fun z => normSq0S g z l (A z)
  have hU := DifferentialGeometry.Tensor.RSTensor.normSq0S_smooth g A
  have hmc : IsMetricCompatible (LeviCivita g) g := by
    simpa [LeviCivita] using leviCivitaConnectionOfMetric_isMetricCompatible (I := I) g
  have hreal : TotalNabla0SRealizes l (LeviCivita g) A (metricNabla0S g A) :=
    totalNabla0S_realizes l (DifferentialGeometry.Geometry.Curvature.metricCov g) A
      (totalNabla0S_regularity l (DifferentialGeometry.Geometry.Curvature.metricCov g)
        (DifferentialGeometry.Geometry.Curvature.metricCov_smooth g) A)
  have hdu := normSq0S_du_le (LeviCivita g) g hmc A (metricNabla0S g A) hreal
    (duSec U hU) (duSec_realizes U hU) x
  change normSq0S g x 1 (differential1FormFun (I := I) U x) ≤
    4 * U x * normSq0S g x (l + 1) (metricNabla0S g A x) at hdu
  rw [differential_energy_eq_gradient] at hdu
  have hd : HasDerivAt (fun s : ℝ => s / N) (1 / N) (U x) :=
    (hasDerivAt_id (U x)).div_const N
  have hscale := normSq0S_differential1FormFun_comp g hd.differentiableAt
    (hU.mdifferentiable (by simp) x)
  rw [hd.deriv, differential_energy_eq_gradient, differential_energy_eq_gradient] at hscale
  calc
    _ = (1 / N) ^ 2 * normGradSqFun g U x := hscale
    _ ≤ (1 / N) ^ 2 *
        (4 * U x * normSq0S g x (l + 1) (metricNabla0S g A x)) :=
      mul_le_mul_of_nonneg_left hdu (sq_nonneg _)
    _ = _ := by
      dsimp [U]
      field_simp [hN.ne']

/-- The complete positive regularized tensor Kato contract on both original closed faces. -/
private theorem regularized_tensor_kato_at_Icc :
  ∀ {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
      [FiniteDimensional ℝ E]
      {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
      {M : Type uM} [TopologicalSpace M] [ChartedSpace H M]
      [IsManifold I ∞ M] [T2Space M] [I.Boundaryless],
  ∀ (g : ℝ → SmoothRiemannianMetric I M) (l : ℕ)
      (A : (r : ℝ) → (z : M) → Tensor0SSpace l I z)
      (c d : ℝ), c < d →
      RicciFlow.Geometry.Flow.IsRicciFlowOn g (Icc c d) →
  ∀
      (hA : ContMDiffOn (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, Tensor0SModel l ℝ E)) ∞
        (fun p : ℝ × M =>
          (⟨p.2, A p.1 p.2⟩ : TotalSpace (Tensor0SModel l ℝ E)
            (fun z : M => Tensor0SSpace l I z)))
        (Icc c d ×ˢ (univ : Set M)))
      (x : M) (t : ℝ) (ht : t ∈ Icc c d),
    let J : Set ℝ := Icc c d
    let N : ℝ := (l.factorial : ℝ)
    let Q : ℝ → M → ℝ := fun r z => normSq0S (g r) z l (A r z) / N
    let At : Tensor0SField (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M)
        (n := (∞ : WithTop ℕ∞)) l :=
      ⟨A t, contMDiffOn_univ.mp
        (hA.comp (contMDiffOn_const.prodMk contMDiffOn_id)
          (fun _ _ => ⟨ht, mem_univ _⟩))⟩
    let nablaA := metricNabla0S (I := I) (g t) At
    let residual : Tensor0SSpace l I x :=
      @Sub.sub (Tensor0SSpace l I x) inferInstance
        (covariantTimeDerivWithin g (fun r => A r x) J t)
        (rawBundleConnLap (g t) ((LeviCivita (g t)).multilinear l) (A t) x)
    let G : ℝ := normSq0S (g t) x (l + 1) (nablaA x)
    0 < N ∧ (∀ r : ℝ, ∀ z : M, 0 ≤ Q r z) ∧ 0 ≤ G ∧
    ContMDiff I 𝓘(ℝ) ∞ (Q t) ∧
    normGradSqFun (g t) (Q t) x ≤ 4 * Q t x * G / N ∧
    ∀ (η : ℝ), 0 < η →
      let w : ℝ → M → ℝ := fun r z => Real.sqrt (Q r z + η)
      let Lw : ℝ := derivWithin (fun r => w r x) J t -
        laplacian (LeviCivita (g t)) (g t) (w t) x
      (∀ r : ℝ, ∀ z : M, 0 < w r z) ∧
      ContMDiff I 𝓘(ℝ) ∞ (w t) ∧
      HasDerivWithinAt (fun r => w r x)
        (inner0S (g t) x l (covariantTimeDerivWithin g (fun r => A r x) J t)
          (A t x) / (N * w t x)) J t ∧
      normGradSqFun (g t) (w t) x =
        normGradSqFun (g t) (Q t) x / (4 * (w t x) ^ 2) ∧
      Lw = inner0S (g t) x l residual (A t x) / (N * w t x) -
        G / (N * w t x) +
        normGradSqFun (g t) (Q t) x / (4 * (w t x) ^ 3) ∧
      Lw ≤ inner0S (g t) x l residual (A t x) / (N * w t x) -
        η * G / (N * (w t x) ^ 3) ∧
      inner0S (g t) x l residual (A t x) / (N * w t x) -
        η * G / (N * (w t x) ^ 3) ≤
          Real.sqrt (normSq0S (g t) x l residual / N)
 := by
  intro E _ _ _ H _ I M _ _ _ _ _ g l A c d hcd hg hA x t ht
  classical
  extract_lets (config := { descend := false }) J N Q At nablaA residual G
  have hJ : UniqueDiffWithinAt ℝ J t := uniqueDiffOn_Icc hcd t ht
  have hN : 0 < N := by
    dsimp [N]
    exact_mod_cast Nat.factorial_pos l
  have hQ0 : ∀ r : ℝ, ∀ z : M, 0 ≤ Q r z := by
    intro r z
    exact div_nonneg (normSq0S_nonneg (g r) z l (A r z)) hN.le
  have hG0 : 0 ≤ G := normSq0S_nonneg (g t) x (l + 1) (nablaA x)
  have hU := DifferentialGeometry.Tensor.RSTensor.normSq0S_smooth (g t) At
  have hQ : ContMDiff I 𝓘(ℝ) ∞ (Q t) := hU.div_const N
  have hGradQ : normGradSqFun (g t) (Q t) x ≤ 4 * Q t x * G / N :=
    normalized_gradient_energy (g t) At N hN x
  have htimeQ : HasDerivWithinAt (fun r => Q r x)
      (2 * inner0S (g t) x l (covariantTimeDerivWithin g (fun r => A r x) J t)
        (A t x) / N) J t :=
    (norm_time_derivative_Icc g l A c d hcd hg hA x t ht).div_const N
  have hlapQ := laplacian_div_const_smooth (g t) hU N x
  rw [spatial_norm_square (g t) At x] at hlapQ
  change laplacian (LeviCivita (g t)) (g t) (Q t) x =
    (2 * inner0S (g t) x l
      (rawBundleConnLap (g t) ((LeviCivita (g t)).multilinear l) (A t) x) (A t x) +
      2 * G) / N at hlapQ
  have hLQ : derivWithin (fun r => Q r x) J t -
      laplacian (LeviCivita (g t)) (g t) (Q t) x =
      2 * inner0S (g t) x l residual (A t x) / N - 2 * G / N := by
    rw [htimeQ.derivWithin hJ, hlapQ]
    dsimp only [residual]
    erw [inner0S_sub_left]
    ring
  refine ⟨hN, hQ0, hG0, hQ, hGradQ, ?_⟩
  intro η hη
  extract_lets (config := { descend := false }) w Lw
  have hpos : ∀ r : ℝ, ∀ z : M, 0 < Q r z + η :=
    fun r z => add_pos_of_nonneg_of_pos (hQ0 r z) hη
  have hwpos : ∀ r : ℝ, ∀ z : M, 0 < w r z :=
    fun r z => Real.sqrt_pos.mpr (hpos r z)
  have hwsq : ∀ r : ℝ, ∀ z : M, (w r z) ^ 2 = Q r z + η :=
    fun r z => Real.sq_sqrt (hpos r z).le
  have hw : 0 < w t x := hwpos t x
  have hws : ContMDiff I 𝓘(ℝ) ∞ (w t) := by
    intro z
    exact (Real.contDiffAt_sqrt (hpos t z).ne').contMDiffAt.comp z
      ((hQ.add contMDiff_const) z)
  have hwtime : HasDerivWithinAt (fun r => w r x)
      (inner0S (g t) x l (covariantTimeDerivWithin g (fun r => A r x) J t)
        (A t x) / (N * w t x)) J t := by
    have hs := (htimeQ.add_const η).sqrt (hpos t x).ne'
    change HasDerivWithinAt (fun r => w r x)
      ((2 * inner0S (g t) x l (covariantTimeDerivWithin g (fun r => A r x) J t)
        (A t x) / N) / (2 * w t x)) J t at hs
    convert hs using 1
    field_simp [hN.ne', hw.ne']
  have hshift : normGradSqFun (g t) (fun z => Q t z + η) x =
      normGradSqFun (g t) (Q t) x := by
    change (g t).inner x (gradientFun (g t) (fun z => Q t z + η) x)
      (gradientFun (g t) (fun z => Q t z + η) x) =
      (g t).inner x (gradientFun (g t) (Q t) x) (gradientFun (g t) (Q t) x)
    rw [gradientFun_add (g t) (hQ.mdifferentiable (by simp) x) mdifferentiableAt_const,
      gradientFun_const]
    simp only [add_zero]
  have hchain : normGradSqFun (g t) (w t) x =
      normGradSqFun (g t) (Q t) x / (4 * (w t x) ^ 2) := by
    have hs := normSq0S_differential1FormFun_comp (g t)
      (Real.hasDerivAt_sqrt (hpos t x).ne').differentiableAt
      ((hQ.add contMDiff_const).mdifferentiable (by simp) x)
    simp only [Pi.add_def] at hs
    rw [(Real.hasDerivAt_sqrt (hpos t x).ne').deriv,
      differential_energy_eq_gradient, differential_energy_eq_gradient, hshift] at hs
    change normGradSqFun (g t) (w t) x =
      (1 / (2 * w t x)) ^ 2 * normGradSqFun (g t) (Q t) x at hs
    rw [hs]
    field_simp [hw.ne']
    ring
  have hmul := laplacian_mul_at (LeviCivita (g t)) (g t)
    (Filter.Eventually.of_forall (fun z => hws.mdifferentiable (by simp) z))
    (Filter.Eventually.of_forall (fun z => hws.mdifferentiable (by simp) z))
    (gradientFun_mdiffAt (g t) hws x) (gradientFun_mdiffAt (g t) hws x)
  have hww : (fun z => w t z * w t z) = (fun z => Q t z + η) := by
    funext z
    simpa only [pow_two] using hwsq t z
  rw [hww] at hmul
  have hlapadd : laplacian (LeviCivita (g t)) (g t) (fun z => Q t z + η) x =
      laplacian (LeviCivita (g t)) (g t) (Q t) x := by
    simpa only [sub_neg_eq_add] using
      laplacian_sub_const (LeviCivita (g t)) (g t) (-η)
        (fun z => hQ.mdifferentiable (by simp) z) x
  rw [hlapadd] at hmul
  change laplacian (LeviCivita (g t)) (g t) (Q t) x =
    w t x * laplacian (LeviCivita (g t)) (g t) (w t) x +
    w t x * laplacian (LeviCivita (g t)) (g t) (w t) x +
    2 * normGradSqFun (g t) (w t) x at hmul
  have hdt : derivWithin (fun r => Q r x) J t =
      2 * w t x * derivWithin (fun r => w r x) J t := by
    rw [htimeQ.derivWithin hJ, hwtime.derivWithin hJ]
    field_simp [hN.ne', hw.ne']
  have hLW : Lw = ((derivWithin (fun r => Q r x) J t -
      laplacian (LeviCivita (g t)) (g t) (Q t) x) +
      2 * normGradSqFun (g t) (w t) x) / (2 * w t x) := by
    dsimp only [Lw]
    apply (eq_div_iff (mul_ne_zero two_ne_zero hw.ne')).mpr
    nlinarith only [hdt, hmul]
  have hfull : Lw = inner0S (g t) x l residual (A t x) / (N * w t x) -
      G / (N * w t x) + normGradSqFun (g t) (Q t) x / (4 * (w t x) ^ 3) := by
    rw [hLW, hLQ, hchain]
    field_simp [hN.ne', hw.ne']
  have hfrac := div_le_div_of_nonneg_right hGradQ (by positivity : 0 ≤ 4 * (w t x) ^ 3)
  have henergy : -G / (N * w t x) +
      (4 * Q t x * G / N) / (4 * (w t x) ^ 3) =
      -η * G / (N * (w t x) ^ 3) := by
    field_simp [hN.ne', hw.ne']
    nlinarith only [congrArg (fun y : ℝ => G * y) (hwsq t x)]
  have hfirst : Lw ≤ inner0S (g t) x l residual (A t x) / (N * w t x) -
      η * G / (N * (w t x) ^ 3) := by
    calc
      Lw = inner0S (g t) x l residual (A t x) / (N * w t x) +
          (-G / (N * w t x) +
            normGradSqFun (g t) (Q t) x / (4 * (w t x) ^ 3)) := by rw [hfull]; ring
      _ ≤ inner0S (g t) x l residual (A t x) / (N * w t x) +
          (-G / (N * w t x) + (4 * Q t x * G / N) / (4 * (w t x) ^ 3)) := by
        linarith only [hfrac]
      _ = _ := by rw [henergy]; ring
  have hAN : normSq0S (g t) x l (A t x) = N * Q t x := by
    dsimp only [Q]
    field_simp [hN.ne']
  have hsqa : Real.sqrt (normSq0S (g t) x l (A t x)) ≤ Real.sqrt N * w t x := by
    calc
      _ ≤ Real.sqrt (N * (w t x) ^ 2) := by
        apply Real.sqrt_le_sqrt
        rw [hAN]
        calc
          N * Q t x ≤ N * (Q t x + η) :=
            mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hη.le) hN.le
          _ = N * (w t x) ^ 2 := by rw [hwsq t x]
      _ = _ := by rw [Real.sqrt_mul hN.le, Real.sqrt_sq hw.le]
  have hP := normSq0S_nonneg (g t) x l residual
  have hcs := (le_abs_self (inner0S (g t) x l residual (A t x))).trans
    (abs_inner0S_le (g t) x l residual (A t x))
  have hpair : inner0S (g t) x l residual (A t x) / (N * w t x) ≤
      Real.sqrt (normSq0S (g t) x l residual / N) := by
    calc
      _ ≤ (Real.sqrt (normSq0S (g t) x l residual) *
          Real.sqrt (normSq0S (g t) x l (A t x))) / (N * w t x) :=
        div_le_div_of_nonneg_right hcs (mul_nonneg hN.le hw.le)
      _ ≤ (Real.sqrt (normSq0S (g t) x l residual) * (Real.sqrt N * w t x)) /
          (N * w t x) :=
        div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left hsqa (Real.sqrt_nonneg _)) (mul_nonneg hN.le hw.le)
      _ = Real.sqrt (normSq0S (g t) x l residual) * (Real.sqrt N / N) := by
        field_simp [hN.ne', hw.ne']
      _ = Real.sqrt (normSq0S (g t) x l residual) / Real.sqrt N := by
        rw [Real.sqrt_div_self']
        ring
      _ = _ := (Real.sqrt_div hP N).symm
  have hnegative : 0 ≤ η * G / (N * (w t x) ^ 3) :=
    div_nonneg (mul_nonneg hη.le hG0) (mul_nonneg hN.le (pow_nonneg hw.le 3))
  exact ⟨hwpos, hws, hwtime, hchain, hfull, hfirst, (sub_le_self _ hnegative).trans hpair⟩

/-- Factorial-normalized positive tensor length satisfies the actual heat
inequality on both closed time faces. The residual is the original covariant
time derivative minus the original rough Laplacian. No residual estimate or
Kato conclusion is assumed. This exports only the scalar consequence of the
complete regularized tensor computation above. -/
theorem regularized_tensor_norm_heat_le_residual
    (g : ℝ → SmoothRiemannianMetric I M) (l : ℕ)
    (A : (r : ℝ) → (z : M) → Tensor0SSpace l I z)
    (c d : ℝ) (hcd : c < d)
    (hg : RicciFlow.Geometry.Flow.IsRicciFlowOn g (Icc c d))
    (hA : ContMDiffOn (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, Tensor0SModel l ℝ E)) ∞
      (fun p : ℝ × M =>
        (⟨p.2, A p.1 p.2⟩ : TotalSpace (Tensor0SModel l ℝ E)
          (fun z : M => Tensor0SSpace l I z))) (Icc c d ×ˢ (univ : Set M)))
    (x : M) (t : ℝ) (ht : t ∈ Icc c d) {η : ℝ} (hη : 0 < η) :
    derivWithin
        (fun r => Real.sqrt (normSq0S (g r) x l (A r x) / (l.factorial : ℝ) + η))
        (Icc c d) t -
      laplacian (LeviCivita (g t)) (g t)
        (fun z => Real.sqrt (normSq0S (g t) z l (A t z) / (l.factorial : ℝ) + η)) x ≤
      Real.sqrt (normSq0S (g t) x l
        (@Sub.sub (Tensor0SSpace l I x) inferInstance
          (covariantTimeDerivWithin g (fun r => A r x) (Icc c d) t)
          (rawBundleConnLap (g t) ((LeviCivita (g t)).multilinear l) (A t) x)) /
        (l.factorial : ℝ)) := by
  obtain ⟨_hN, _hQ, _hG, _hSmooth, _hGrad, hregularized⟩ :=
    regularized_tensor_kato_at_Icc g l A c d hcd hg hA x t ht
  obtain ⟨_hpos, _hs, _ht, _hgrad, _hformula, hfirst, hsecond⟩ := hregularized η hη
  exact hfirst.trans hsecond

end DifferentialGeometry.PDE.RicciFlow
