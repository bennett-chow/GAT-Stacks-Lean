/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Operator.CovectorHodgeIdentification
import DifferentialGeometry.Geometry.Operator.Scalar.Calculus
import DifferentialGeometry.Geometry.Operator.Laplacian.LeviCivitaIdentification
import Mathlib.Analysis.SpecialFunctions.Sqrt
import DifferentialGeometry.Geometry.Metric.PointwiseInner.Bounds
import DifferentialGeometry.Geometry.Metric.Coordinates.InnerExpansion
import DifferentialGeometry.Tensor.Exterior.Cotangent
import DifferentialGeometry.Geometry.Operator.Gradient.MetricSharpSmoothness

/-! # Covector Kato inequality and regularized norm under Ricci flow

The original cotangent metric, Levi-Civita derivative and physical scalar Laplacian
produce the coefficient-four squared-norm estimate and the smooth scalar subsolution
`sqrt (normSq + ε²) - ε`. The time law consumes the proved covector Hodge/Ricci
cancellation. No positive rank, finite volume or compactness is assumed.

The sign and normalization agree with P37 `hodge25:eq:norm-evolution` and
`hodge25:eq:Dirichlet-bound`; the approximation error is pointwise and at most ε.
-/
noncomputable section
open Bundle Filter Manifold MeasureTheory Set
open scoped BigOperators ContDiff Interval Manifold Matrix Topology
open DifferentialGeometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Tensor.Coordinates
namespace DifferentialGeometry.Geometry.Riemannian.Forms
universe uE uH uM
attribute [local instance] seminormedAddCommGroupTangentSpace
attribute [local instance] normedAddCommGroupTangentSpace normedSpaceTangentSpace
variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type uH} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type uM} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
  [I.Boundaryless] [BoundarylessManifold I M]

/-- Literal original covector regularization. -/
def regularizedNorm (g : SmoothRiemannianMetric I M)
    (α : DifferentialForm I M 1) (ε : ℝ) (x : M) : ℝ :=
  Real.sqrt (normSq g α x + ε ^ 2) - ε

omit [T2Space M] [SigmaCompactSpace M] [I.Boundaryless] [BoundarylessManifold I M] in
/-- The physical one-form norm is nonnegative, also in rank zero. -/
lemma normSq_nonneg (g : SmoothRiemannianMetric I M)
    (α : DifferentialForm I M 1) (x : M) : 0 ≤ normSq g α x :=
  covectorPair_self_nonneg g x (asCovector α x)

omit [T2Space M] [SigmaCompactSpace M] [I.Boundaryless] [BoundarylessManifold I M] in
/-- The original connection energy is a finite sum of nonnegative dual squares. -/
lemma connectionEnergy_nonneg (g : SmoothRiemannianMetric I M)
    (α : DifferentialForm I M 1) (x : M) : 0 ≤ connectionEnergy g α x := by
  unfold connectionEnergy
  exact Finset.sum_nonneg fun i _ => covectorPair_self_nonneg g x _

private lemma sqrt_regularization_bounds {q ε : ℝ} (hq : 0 ≤ q) (he : 0 < ε) :
    0 < Real.sqrt (q + ε ^ 2) ∧
      0 ≤ Real.sqrt (q + ε ^ 2) - ε ∧
      Real.sqrt (q + ε ^ 2) - ε ≤ Real.sqrt q ∧
      Real.sqrt q - (Real.sqrt (q + ε ^ 2) - ε) ≤ ε := by
  have hp : 0 < q + ε ^ 2 := add_pos_of_nonneg_of_pos hq (sq_pos_of_pos he)
  have hl : ε ≤ Real.sqrt (q + ε ^ 2) := Real.le_sqrt_of_sq_le (by linarith)
  have hu : Real.sqrt (q + ε ^ 2) ≤ Real.sqrt q + ε := by
    apply (Real.sqrt_le_left (add_nonneg (Real.sqrt_nonneg _) he.le)).2
    nlinarith [Real.sq_sqrt hq, Real.sqrt_nonneg q]
  have hm : Real.sqrt q ≤ Real.sqrt (q + ε ^ 2) :=
    Real.sqrt_le_sqrt (by nlinarith [sq_nonneg ε])
  exact ⟨Real.sqrt_pos.mpr hp, sub_nonneg.mpr hl, by linarith, by linarith⟩

omit [T2Space M] [SigmaCompactSpace M] [I.Boundaryless] [BoundarylessManifold I M] in
/-- Quantitative pointwise approximation of the actual covector norm. -/
lemma regularizedNorm_bounds (g : SmoothRiemannianMetric I M)
    (α : DifferentialForm I M 1) {ε : ℝ} (he : 0 < ε) (x : M) :
    0 ≤ regularizedNorm g α ε x ∧
      regularizedNorm g α ε x ≤ Real.sqrt (normSq g α x) ∧
      0 ≤ Real.sqrt (normSq g α x) - regularizedNorm g α ε x ∧
      Real.sqrt (normSq g α x) - regularizedNorm g α ε x ≤ ε := by
  obtain ⟨_, hn, hu, he'⟩ := sqrt_regularization_bounds (normSq_nonneg g α x) he
  exact ⟨hn, hu, sub_nonneg.mpr hu, he'⟩

omit [T2Space M] [SigmaCompactSpace M] [I.Boundaryless] [BoundarylessManifold I M] in
/-- Zero physical boundary data stays exactly zero after regularization. -/
lemma regularizedNorm_eq_zero (g : SmoothRiemannianMetric I M)
    (α : DifferentialForm I M 1) {ε : ℝ} (he : 0 < ε) (x : M)
    (ha : asCovector α x = 0) : regularizedNorm g α ε x = 0 := by
  simp [regularizedNorm, normSq, covectorPair, ha, Real.sqrt_sq he.le]

omit [T2Space M] [SigmaCompactSpace M] [I.Boundaryless] [BoundarylessManifold I M] in
/-- The positive-epsilon limit is the original physical norm without volume assumptions. -/
lemma tendsto_regularizedNorm (g : SmoothRiemannianMetric I M)
    (α : DifferentialForm I M 1) (x : M) :
    Tendsto (fun ε : ℝ => regularizedNorm g α ε x) (𝓝[>] (0 : ℝ))
      (𝓝 (Real.sqrt (normSq g α x))) := by
  have h : ContinuousAt (fun ε : ℝ => Real.sqrt (normSq g α x + ε ^ 2) - ε) 0 :=
    (continuousAt_const.add (continuousAt_id.pow 2)).sqrt.sub continuousAt_id
  simpa [regularizedNorm] using h.tendsto.mono_left nhdsWithin_le_nhds

private def scalarReg (ε z : ℝ) : ℝ := Real.sqrt (z + ε ^ 2) - ε

private lemma scalarReg_first {ε z : ℝ} (hz : z + ε ^ 2 ≠ 0) :
    HasDerivAt (scalarReg ε) (1 / (2 * Real.sqrt (z + ε ^ 2))) z := by
  change HasDerivAt (fun y : ℝ => Real.sqrt (y + ε ^ 2) - ε) _ z
  simpa only [id_eq] using
    (((hasDerivAt_id z).add_const (ε ^ 2)).sqrt hz).sub_const ε

private lemma scalarReg_second {ε z : ℝ} (hz : 0 < z + ε ^ 2) :
    HasDerivAt (deriv (scalarReg ε)) (-(1 / (4 * Real.sqrt (z + ε ^ 2) ^ 3))) z := by
  have hr : Real.sqrt (z + ε ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hz).ne'
  have hs : HasDerivAt (fun y : ℝ => 2 * Real.sqrt (y + ε ^ 2))
      (1 / Real.sqrt (z + ε ^ 2)) z := by
    convert (((hasDerivAt_id z).add_const (ε ^ 2)).sqrt hz.ne').const_mul 2 using 1
    · rfl
    · dsimp
      field_simp
  have hc : HasDerivAt (fun y : ℝ => 1 / (2 * Real.sqrt (y + ε ^ 2)))
      (-(1 / (4 * Real.sqrt (z + ε ^ 2) ^ 3))) z := by
    convert hs.inv (mul_ne_zero (by norm_num) hr) using 1
    · ext y
      simp only [one_div, Pi.inv_apply]
    · field_simp
      ring
  have hn : ∀ᶠ y : ℝ in 𝓝 z, y + ε ^ 2 ≠ 0 :=
    (continuousAt_id.add continuousAt_const).eventually_ne hz.ne'
  have heq : deriv (scalarReg ε) =ᶠ[𝓝 z]
      (fun y : ℝ => 1 / (2 * Real.sqrt (y + ε ^ 2))) := by
    filter_upwards [hn] with y hy
    exact (scalarReg_first hy).deriv
  exact hc.congr_of_eventuallyEq heq

omit [SigmaCompactSpace M] [BoundarylessManifold I M] in
/-- Local positive-range square root gives a genuine smooth scalar and exact physical chain rule. -/
lemma scalar_regularization (g : SmoothRiemannianMetric I M)
    (q : C^∞⟮I, M; ℝ⟯) (hq : ∀ x, 0 ≤ q x) {ε : ℝ} (he : 0 < ε) :
    ∃ u : C^∞⟮I, M; ℝ⟯,
      (∀ x, u x = Real.sqrt (q x + ε ^ 2) - ε) ∧
      ∀ x, ΔG g u x = ΔG g q x / (2 * Real.sqrt (q x + ε ^ 2)) -
        g.inner x (gradFun g q x) (gradFun g q x) /
          (4 * Real.sqrt (q x + ε ^ 2) ^ 3) := by
  have hp : ∀ x, 0 < q x + ε ^ 2 :=
    fun x => add_pos_of_nonneg_of_pos (hq x) (sq_pos_of_pos he)
  have hu : ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun x => scalarReg ε (q x)) := by
    intro x
    have hq' : ContMDiffAt I 𝓘(ℝ, ℝ) ∞ (fun y => q y + ε ^ 2) x :=
      q.contMDiff.contMDiffAt.add contMDiffAt_const
    exact ((Real.contDiffAt_sqrt (hp x).ne').comp_contMDiffAt
      (f := fun y => q y + ε ^ 2) hq').sub contMDiffAt_const
  let u : C^∞⟮I, M; ℝ⟯ := ⟨_, hu⟩
  refine ⟨u, fun x => rfl, ?_⟩
  intro x
  have hn : ∀ᶠ z : ℝ in 𝓝 (q x), z + ε ^ 2 ≠ 0 :=
    (continuousAt_id.add continuousAt_const).eventually_ne (hp x).ne'
  have hphi : ∀ᶠ z : ℝ in 𝓝 (q x), DifferentiableAt ℝ (scalarReg ε) z := by
    filter_upwards [hn] with z hz
    exact (scalarReg_first hz).differentiableAt
  have hgrad := (gradFun_contMDiff_total g q.contMDiff).contMDiffAt (x := x) |>.mdifferentiableAt
    (show (∞ : WithTop ℕ∞) ≠ 0 by simp)
  have hchain := laplacian_comp_of_eventually_differentiable (LeviCivita g) g hphi
    (scalarReg_second (hp x)).differentiableAt
    (Eventually.of_forall (fun y => q.contMDiff.mdifferentiable (by simp) y)) hgrad
  rw [laplacian_levi_eq g hu x, laplacian_levi_eq g q.contMDiff x,
    (scalarReg_first (hp x).ne').deriv, (scalarReg_second (hp x)).deriv] at hchain
  change ΔG g u x = _ at hchain
  rw [hchain]
  change 1 / (2 * Real.sqrt (q x + ε ^ 2)) * ΔG g q x +
    -(1 / (4 * Real.sqrt (q x + ε ^ 2) ^ 3)) *
      g.inner x (gradFun g q x) (gradFun g q x) = _
  ring

private lemma regularization_subsolution {q e G d ε : ℝ}
    (hq : 0 ≤ q) (he : 0 ≤ e) (heps : 0 < ε) (hG : G ≤ 4 * q * e) :
    (d - 2 * e) / (2 * Real.sqrt (q + ε ^ 2)) ≤
      d / (2 * Real.sqrt (q + ε ^ 2)) - G / (4 * Real.sqrt (q + ε ^ 2) ^ 3) := by
  let r := Real.sqrt (q + ε ^ 2)
  have hr : 0 < r := Real.sqrt_pos.mpr (add_pos_of_nonneg_of_pos hq (sq_pos_of_pos heps))
  have hs : r ^ 2 = q + ε ^ 2 := Real.sq_sqrt (by positivity)
  have hG' : G ≤ 4 * r ^ 2 * e := by
    nlinarith [mul_nonneg he (sq_nonneg ε)]
  have hb : G / (4 * r ^ 3) ≤ e / r := by
    apply (div_le_div_iff₀ (by positivity) hr).2
    nlinarith [mul_le_mul_of_nonneg_right hG' hr.le]
  have hd : d / (2 * r) - (d - 2 * e) / (2 * r) = e / r := by
    field_simp
    ring
  change (d - 2 * e) / (2 * r) ≤ d / (2 * r) - G / (4 * r ^ 3)
  linarith

private lemma scalarReg_time_derivative {f : ℝ → ℝ} {t D ε : ℝ}
    (hf : HasDerivAt f D t) (hft : 0 ≤ f t) (he : 0 < ε) :
    HasDerivAt (fun s => Real.sqrt (f s + ε ^ 2) - ε)
      (D / (2 * Real.sqrt (f t + ε ^ 2))) t := by
  have hp : f t + ε ^ 2 ≠ 0 :=
    (add_pos_of_nonneg_of_pos hft (sq_pos_of_pos he)).ne'
  exact ((hf.add_const (ε ^ 2)).sqrt hp).sub_const ε

omit [T2Space M] [SigmaCompactSpace M] [I.Boundaryless] [BoundarylessManifold I M] in
/-- Dual-metric symmetry uses the actual metric inverse. -/
lemma covectorPair_symm (g : SmoothRiemannianMetric I M) (x : M)
    (a b : Covector (I := I) x) : covectorPair g x a b = covectorPair g x b a := by
  have h := g.symm x (metricSharp g x a.toLinearMap) (metricSharp g x b.toLinearMap)
  simpa only [inner_metricSharp, ContinuousLinearMap.coe_coe, covectorPair] using h

omit [T2Space M] [SigmaCompactSpace M] [I.Boundaryless] [BoundarylessManifold I M] in
/-- Pointwise dual Cauchy--Schwarz in the original tangent topology. -/
lemma covectorPair_sq_le (g : SmoothRiemannianMetric I M) (x : M)
    (a b : Covector (I := I) x) :
    covectorPair g x a b ^ 2 ≤ covectorPair g x a a * covectorPair g x b b := by
  have h := SmoothRiemannianMetric.metric_inner_cauchy_schwarz_sq g x
    (metricSharp g x a.toLinearMap) (metricSharp g x b.toLinearMap)
  simpa only [inner_metricSharp, ContinuousLinearMap.coe_coe, covectorPair] using h

omit [SigmaCompactSpace M] [I.Boundaryless] in
/-- The native first derivative of the physical squared covector norm. -/
lemma squared_norm_gradient (g : SmoothRiemannianMetric I M)
    (α : DifferentialForm I M 1) :
    ∃ q : C^∞⟮I, M; ℝ⟯, (∀ x, q x = normSq g α x) ∧
      ∀ (x : M) (v : TangentSpace I x), mvfderiv I (q : M → ℝ) x v =
        2 * covectorPair g x (asCovector α x)
          ((cotangentCov (LeviCivita g)).toFun (asCovector α) x v) := by
  let X := fun x => metricSharp g x (asCovector α x).toLinearMap
  have hX : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ (T% X) := (raiseForm g α).contMDiff_toFun
  have hq : ContMDiff I 𝓘(ℝ, ℝ) ∞ (normSq g α) :=
    cotangentCov_pairing_contMDiff (asCovector_contMDiff α) hX
  let q : C^∞⟮I, M; ℝ⟯ := ⟨_, hq⟩
  refine ⟨q, fun _ => rfl, ?_⟩
  intro x v
  have hm : MDiffAt (T% X) x := (hX x).mdifferentiableAt (by simp)
  have hflat : metricFlat g X = asCovector α := by
    funext y
    ext w
    exact inner_metricSharp g y (asCovector α y).toLinearMap w
  have hnorm : (fun y => g.inner y (X y) (X y)) = (q : M → ℝ) := by
    funext y
    exact inner_metricSharp g y (asCovector α y).toLinearMap (X y)
  have hd := LeviCivita_isMetricCompatible g hm hm (Set.mem_univ x) v
  rw [hnorm] at hd
  have hc := cotangentCov_metricDuality g hm v (X x)
  rw [hflat] at hc
  change mvfderiv I (q : M → ℝ) x v = _ at hd
  rw [hd, covectorPair_symm]
  change g.inner x ((LeviCivita g).toFun X x v) (X x) +
    g.inner x (X x) ((LeviCivita g).toFun X x v) =
      2 * ((cotangentCov (LeviCivita g)).toFun (asCovector α) x v) (X x)
  rw [hc, g.symm x (X x) ((LeviCivita g).toFun X x v)]
  ring

omit [T2Space M] [SigmaCompactSpace M] [I.Boundaryless] [BoundarylessManifold I M] in
/-- Native Kato estimate from the physical norm derivative, with rank zero included. -/
private lemma gradient_bound (g : SmoothRiemannianMetric I M) (α : DifferentialForm I M 1)
    (q : C^∞⟮I, M; ℝ⟯) (hq : ∀ x, q x = normSq g α x)
    (hd : ∀ (x : M) (v : TangentSpace I x), mvfderiv I (q : M → ℝ) x v =
      2 * covectorPair g x (asCovector α x)
        ((cotangentCov (LeviCivita g)).toFun (asCovector α) x v)) (x : M) :
    g.inner x (gradFun g q x) (gradFun g q x) ≤ 4 * q x * connectionEnergy g α x := by
  classical
  by_cases hz : Module.finrank ℝ E = 0
  · let : Subsingleton (TangentSpace I x) :=
      (Module.finrank_eq_zero_iff_of_free ℝ (TangentSpace I x)).mp hz
    have hg0 : gradFun g q x = 0 := Subsingleton.elim _ _
    rw [hg0]
    simp [connectionEnergy, hz]
  · let : NeZero (Module.finrank ℝ E) := ⟨hz⟩
    let e := fun i : Fin (Module.finrank ℝ E) => smoothOrthoFrame g x i x
    have hcard : Fintype.card (Fin (Module.finrank ℝ E)) =
        Module.finrank ℝ (TangentSpace I x) := by rw [Fintype.card_fin]; rfl
    have he : ∀ i j, g.inner x (e i) (e j) = if i = j then 1 else 0 :=
      fun i j => smoothOrthoFrame_orthonormal_at_center g x i j
    rw [DifferentialGeometry.Geometry.Riemannian.inner_self_eq_sum_sq g x hcard e he]
    calc
      _ = ∑ i, (2 * covectorPair g x (asCovector α x)
          ((cotangentCov (LeviCivita g)).toFun (asCovector α) x (e i))) ^ 2 := by
        apply Finset.sum_congr rfl
        intro i _
        rw [inner_gradFun_right]
        change (mvfderiv I (q : M → ℝ) x (e i)) ^ 2 = _
        rw [hd]
      _ ≤ ∑ i, 4 * normSq g α x * covectorPair g x
          ((cotangentCov (LeviCivita g)).toFun (asCovector α) x (e i))
          ((cotangentCov (LeviCivita g)).toFun (asCovector α) x (e i)) := by
        apply Finset.sum_le_sum
        intro i _
        have hc := covectorPair_sq_le g x (asCovector α x)
          ((cotangentCov (LeviCivita g)).toFun (asCovector α) x (e i))
        change _ ≤ 4 * covectorPair g x (asCovector α x) (asCovector α x) * _
        nlinarith
      _ = 4 * q x * connectionEnergy g α x := by
        rw [hq]
        simp only [connectionEnergy, Finset.mul_sum]
        rfl

omit [SigmaCompactSpace M] [I.Boundaryless] in
/-- Produced physical squared norm, exact derivative and coefficient-four Kato bound. -/
lemma covector_gradient (g : SmoothRiemannianMetric I M) (α : DifferentialForm I M 1) :
    ∃ q : C^∞⟮I, M; ℝ⟯, (∀ x, q x = normSq g α x) ∧
      (∀ (x : M) (v : TangentSpace I x), mvfderiv I (q : M → ℝ) x v =
        2 * covectorPair g x (asCovector α x)
          ((cotangentCov (LeviCivita g)).toFun (asCovector α) x v)) ∧
      ∀ x, 0 ≤ q x ∧ 0 ≤ connectionEnergy g α x ∧
        g.inner x (gradFun g q x) (gradFun g q x) ≤ 4 * q x * connectionEnergy g α x := by
  obtain ⟨q, hq, hd⟩ := squared_norm_gradient g α
  exact ⟨q, hq, hd, fun x => ⟨by rw [hq]; exact normSq_nonneg g α x,
    connectionEnergy_nonneg g α x, gradient_bound g α q hq hd x⟩⟩

omit [SigmaCompactSpace M] in
/-- Actual smooth epsilon regularization of any native one-form, with physical Laplacian. -/
lemma covector_regularization (g : SmoothRiemannianMetric I M)
    (α : DifferentialForm I M 1) {ε : ℝ} (he : 0 < ε) :
    ∃ (q u : C^∞⟮I, M; ℝ⟯), (∀ x, q x = normSq g α x) ∧
      (∀ x, u x = regularizedNorm g α ε x) ∧
      ∀ x, 0 < Real.sqrt (q x + ε ^ 2) ∧
        ΔG g u x = ΔG g q x / (2 * Real.sqrt (q x + ε ^ 2)) -
          g.inner x (gradFun g q x) (gradFun g q x) /
            (4 * Real.sqrt (q x + ε ^ 2) ^ 3) ∧
        0 ≤ u x ∧ u x ≤ Real.sqrt (normSq g α x) ∧
        (asCovector α x = 0 → u x = 0) := by
  obtain ⟨q, hq, _, hb⟩ := covector_gradient g α
  obtain ⟨u, hu, hl⟩ := scalar_regularization g q (fun x => (hb x).1) he
  have heq : ∀ x, u x = regularizedNorm g α ε x := by
    intro x
    rw [hu x, hq x]
    rfl
  refine ⟨q, u, hq, heq, fun x => ⟨?_, hl x, ?_, ?_, ?_⟩⟩
  · exact (sqrt_regularization_bounds (hb x).1 he).1
  · rw [heq]
    exact (regularizedNorm_bounds g α he x).1
  · rw [heq]
    exact (regularizedNorm_bounds g α he x).2.1
  · intro ha
    rw [heq, regularizedNorm_eq_zero g α he x ha]

omit [SigmaCompactSpace M] in
/-- The actual covector heat equation and Ricci variation produce a scalar subsolution. -/
lemma covector_evolution (g : ℝ → SmoothRiemannianMetric I M)
    (α : ℝ → DifferentialForm I M 1) (t : ℝ)
    (hg : ActualRicciVariation g t) (hα : SolvesCovectorHeatAt g α t)
    {ε : ℝ} (he : 0 < ε) :
    ∃ (q u : C^∞⟮I, M; ℝ⟯),
      (∀ x, q x = normSq (g t) (α t) x) ∧
      (∀ x, u x = regularizedNorm (g t) (α t) ε x) ∧
      ∀ x,
        HasDerivAt (fun s => regularizedNorm (g s) (α s) ε x)
          ((ΔG (g t) q x - 2 * connectionEnergy (g t) (α t) x) /
            (2 * Real.sqrt (q x + ε ^ 2))) t ∧
        (ΔG (g t) q x - 2 * connectionEnergy (g t) (α t) x) /
            (2 * Real.sqrt (q x + ε ^ 2)) ≤ ΔG (g t) u x ∧
        0 ≤ u x ∧ u x ≤ Real.sqrt (normSq (g t) (α t) x) ∧
        (asCovector (α t) x = 0 → u x = 0) := by
  obtain ⟨q, hq, hD⟩ := DifferentialGeometry.Geometry.Riemannian.Forms.normEvolution g α t hg hα
  obtain ⟨q', hq', _, hb⟩ := covector_gradient (g t) (α t)
  have heqq : q' = q := by ext x; exact (hq' x).trans (hq x).symm
  subst q'
  obtain ⟨u, hu, hl⟩ := scalar_regularization (g t) q (fun x => (hb x).1) he
  have heq : ∀ x, u x = regularizedNorm (g t) (α t) ε x := by
    intro x
    rw [hu x, hq x]
    rfl
  refine ⟨q, u, hq, heq, fun x => ⟨?_, ?_, ?_, ?_, ?_⟩⟩
  · have ht := scalarReg_time_derivative (hD x) (normSq_nonneg (g t) (α t) x) he
    change HasDerivAt (fun s => regularizedNorm (g s) (α s) ε x)
      ((ΔG (g t) q x - 2 * connectionEnergy (g t) (α t) x) /
        (2 * Real.sqrt (normSq (g t) (α t) x + ε ^ 2))) t at ht
    rw [hq]
    exact ht
  · rw [hl]
    exact regularization_subsolution (hb x).1 (hb x).2.1 he (hb x).2.2
  · rw [heq]
    exact (regularizedNorm_bounds (g t) (α t) he x).1
  · rw [heq]
    exact (regularizedNorm_bounds (g t) (α t) he x).2.1
  · intro ha
    rw [heq, regularizedNorm_eq_zero (g t) (α t) he x ha]


end DifferentialGeometry.Geometry.Riemannian.Forms
