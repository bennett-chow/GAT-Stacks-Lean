/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Sobolev.VectorInverseMassTimeTest
import RicciFlow.Analysis.Parabolic.MovingMass.Helpers.GeometricTimeDerivatives
import RicciFlow.Analysis.Parabolic.MovingMass.Proof.CovectorDerivative

/-! # Actual inverse-mass derivative and native test rate -/
noncomputable section
open Bundle Manifold Set MeasureTheory Filter DifferentialGeometry
open scoped Manifold ContDiff Topology InnerProductSpace
namespace DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [T2Space M] [SigmaCompactSpace M]
variable {D : Geometry.Curvature.RealTimeInterval}
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.Curvature

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
attribute [local instance] normedAddCommGroupTangentSpace normedSpaceTangentSpace

private lemma inverse_density_derivative
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    (q : SmoothRiemannianMetric I M) (c r : ℝ) (hr : c - r ∈ D.regular) (x : M) :
    HasDerivAt (fun s => Pro.MovingMass.density (S.family.metric (c - s)) q x)
      (-metricScalarAt (S.family.metric (c - r)) x *
        Pro.MovingMass.density (S.family.metric (c - r)) q x) r := by
  have hd := Pro.MovingMass.reversed_density_derivative_source S hS q c r hr x
  change HasDerivAt (fun s => Pro.MovingMass.density q (S.family.metric (c - s)) x)
    (metricScalarAt (S.family.metric (c - r)) x *
      Pro.MovingMass.density q (S.family.metric (c - r)) x) r at hd
  have hn := ne_of_gt (Pro.MovingMass.density_positive q (S.family.metric (c - r)) x)
  have hi := hd.inv hn
  have he (s : ℝ) : Pro.MovingMass.density (S.family.metric (c - s)) q x =
      (Pro.MovingMass.density q (S.family.metric (c - s)) x)⁻¹ :=
    eq_inv_of_mul_eq_one_right (Pro.MovingMass.density_reciprocal q
      (S.family.metric (c - s)) x)
  simp only [he]
  exact hi.congr_deriv (by field_simp)

/-- The actual inverse-mass coefficient has the Ricci-flow derivative in its original fiber. -/
def vectorInverseMassFiberDerivativeContract
    (S : SolutionOn (I := I) (M := M) D) (q : SmoothRiemannianMetric I M) (c : ℝ) : Prop :=
  ∀ (r : ℝ) (_hr : c - r ∈ D.regular) (x : M) (v : TangentSpace I x),
    let h := S.family.metric (c - r)
    let W := Pro.MovingMass.vecCoefficient h q x v
    HasDerivAt (fun s => Pro.MovingMass.vecCoefficient (S.family.metric (c - s)) q x v)
      ((-2 : ℝ) • ricciSharp h x W - metricScalarAt h x • W) r

/-- The original Ricci flow differentiates the physical inverse coefficient in its own fiber. -/
theorem vector_inverse_mass_fiber_derivative
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    (q : SmoothRiemannianMetric I M) (c : ℝ) :
    vectorInverseMassFiberDerivativeContract S q c := by
  intro r hr x v
  let g := fun s => S.family.metric (c - s)
  let B : ℝ → E →L[ℝ] E →L[ℝ] ℝ := fun s => (g s).inner x
  let W : ℝ → TangentSpace I x := fun s => Pro.MovingMass.vecCoefficient (g s) q x v
  let B0 : ℝ → E →L[ℝ] E →L[ℝ] ℝ := fun s => (S.family.metric s).inner x
  have hB0 : ContDiffOn ℝ ∞ B0 D.regular :=
    Pro.MovingMass.metric_inner_contDiffOn S.family.metric hS.smoothMetric x
  have hB : DifferentiableAt ℝ B r :=
    ((hB0.contDiffAt (D.regular_isOpen.mem_nhds hr)).comp r
      (contDiffAt_const.sub contDiffAt_id)).differentiableAt (by norm_num)
  have hv : DifferentiableAt ℝ
      (fun s => Geometry.Operator.metricSharp (g s) x (q.inner x v).toLinearMap) r :=
    ((Pro.MovingMass.metricSharp_contDiffAt S.family.metric hS.smoothMetric hr x
      (q.inner x v)).comp r (contDiffAt_const.sub contDiffAt_id)).differentiableAt
        (by norm_num)
  have hρ := inverse_density_derivative S hS q c r hr x
  have hW : DifferentiableAt ℝ W r := hρ.differentiableAt.smul hv
  have hdB (a b : E) : deriv B r a b = 2 * ricciTensor (g r) x a b := by
    have hd := (hB.hasDerivAt.clm_apply (hasDerivAt_const r a)).clm_apply
      (hasDerivAt_const r b)
    have hp := Pro.MovingMass.reversed_metric_pair_derivative_source S hS c r hr x a b
    simpa only [map_zero, add_zero, _root_.add_apply, zero_apply, g,
      SolutionOn.family_metric] using hd.unique hp
  have he (w : TangentSpace I x) :
      (g r).inner x (deriv W r) w =
        -2 * ricciTensor (g r) x (W r) w -
          metricScalarAt (g r) x * (g r).inner x (W r) w := by
    have hd := (hB.hasDerivAt.clm_apply hW.hasDerivAt).clm_apply (hasDerivAt_const r w)
    have hp : (fun s => B s (W s) w) =
        fun s => Pro.MovingMass.density (g s) q x * q.inner x v w := by
      funext s
      exact Pro.MovingMass.vecCoefficient_pair (g s) q x v w
    rw [hp] at hd
    have hz := hd.unique (hρ.mul_const (q.inner x v w))
    change deriv B r (W r) w + (g r).inner x (deriv W r) w +
        B r (W r) (0 : E) =
      (-metricScalarAt (g r) x * Pro.MovingMass.density (g r) q x) * q.inner x v w at hz
    have hzero : B r (W r) (0 : E) = 0 := map_zero _
    rw [hzero, add_zero] at hz
    have hDb := hdB (W r) w
    have hpair := Pro.MovingMass.vecCoefficient_pair (g r) q x v w
    change (g r).inner x (W r) w = _ at hpair
    rw [hpair]
    nlinarith only [hz, hDb]
  have hder : deriv W r =
      (-2 : ℝ) • ricciSharp (g r) x (W r) - metricScalarAt (g r) x • W r := by
    apply (Pro.MovingMass.metric_inner_isInvertible (g r) x).injective
    ext w
    rw [he]
    simp only [map_sub, map_smul, _root_.sub_apply,
      _root_.smul_apply, smul_eq_mul, inner_ricciSharp]
  exact hW.hasDerivAt.congr_deriv hder

/-- The actual derivative test pairs as minus the existing completed physical mass-rate form. -/
def vectorInverseMassTestRateContract
    (S : SolutionOn (I := I) (M := M) D) (q : SmoothRiemannianMetric I M)
    {c T C KR KS : ℝ}
    (hb : ∀ r ∈ Icc (c - T) c,
      MetricUniformEquivalentOn (univ : Set M) q (S.family.metric r) C)
    (hR : ∀ r ∈ Icc (c - T) c, ∀ (x : M) (v : TangentSpace I x),
      |ricciTensor (S.family.metric r) x v v| ≤ KR * (S.family.metric r).inner x v v)
    (hSc : ∀ r ∈ Icc (c - T) c, ∀ x : M, |metricScalarAt (S.family.metric r) x| ≤ KS) : Prop :=
  ∀ (X : compactlySupportedSmoothTangentSections (I := I) (M := M))
    (W : ℝ → compactlySupportedSmoothTangentSections (I := I) (M := M))
    (Wdot : Icc (0 : ℝ) T → compactlySupportedSmoothTangentSections (I := I) (M := M)),
    (∀ r x, (W r).val x =
      Pro.MovingMass.vecCoefficient (S.family.metric (c - r)) q x (X.val x)) →
    (∀ t x, (Wdot t).val x = deriv (fun r => (W r).val x) t) →
    ∀ (t : Icc (0 : ℝ) T) (a : TensorL2 1 0 q),
      let p : Icc (c - T) c :=
        ⟨c - t, sub_le_sub_left t.property.2 c, sub_le_self c t.property.1⟩
      vectorL2FamilyMass q S.family.metric hb p a (compactVectorToL2 q (Wdot t)) =
        -vectorL2FamilyMassRate q S.family.metric hb hR hSc p a (compactVectorToL2 q (W t))

/-- The actual inverse coefficient derivative is the negative native mass-rate pairing. -/
theorem vector_inverse_mass_test_rate
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    (q : SmoothRiemannianMetric I M) {c T C KR KS : ℝ}
    (hKD : Icc (c - T) c ⊆ D.regular)
    (hb : ∀ r ∈ Icc (c - T) c,
      MetricUniformEquivalentOn (univ : Set M) q (S.family.metric r) C)
    (hR : ∀ r ∈ Icc (c - T) c, ∀ (x : M) (v : TangentSpace I x),
      |ricciTensor (S.family.metric r) x v v| ≤ KR * (S.family.metric r).inner x v v)
    (hSc : ∀ r ∈ Icc (c - T) c, ∀ x : M, |metricScalarAt (S.family.metric r) x| ≤ KS) :
    vectorInverseMassTestRateContract S q hb hR hSc := by
  intro X W Wdot hW hD t a p
  have hdot (x : M) : (Wdot t).val x =
      (-2 : ℝ) • ricciSharp (S.family.metric p) x ((W t).val x) -
        metricScalarAt (S.family.metric p) x • (W t).val x := by
    have he : (fun r => (W r).val x) = fun r =>
        Pro.MovingMass.vecCoefficient (S.family.metric (c - r)) q x (X.val x) :=
      funext (fun r => hW r x)
    calc
      (Wdot t).val x = deriv (fun r => (W r).val x) t := hD t x
      _ = deriv (fun r =>
          Pro.MovingMass.vecCoefficient (S.family.metric (c - r)) q x (X.val x)) t :=
        congrArg (fun f : ℝ → TangentSpace I x => deriv f t) he
      _ = (-2 : ℝ) • ricciSharp (S.family.metric (c - t)) x
          (Pro.MovingMass.vecCoefficient (S.family.metric (c - t)) q x (X.val x)) -
          metricScalarAt (S.family.metric (c - t)) x •
            Pro.MovingMass.vecCoefficient (S.family.metric (c - t)) q x (X.val x) :=
        (vector_inverse_mass_fiber_derivative S hS q c t
          (hKD p.property) x (X.val x)).deriv
      _ = _ := by rw [← hW t x]
  refine (denseRange_compactTangentTensorL2 q).induction_on a
    (isClosed_eq (by fun_prop) (by fun_prop)) ?_
  intro U
  have hd := vectorL2FamilyMass_core q S.family.metric hb hR hSc p U (Wdot t)
  have hw := vectorL2FamilyMass_core q S.family.metric hb hR hSc p U (W t)
  change vectorL2FamilyMass q S.family.metric hb p
      (compactTangentTensorEquiv q U : TensorL2 1 0 q)
      (compactTangentTensorEquiv q (Wdot t) : TensorL2 1 0 q) =
    -vectorL2FamilyMassRate q S.family.metric hb hR hSc p
      (compactTangentTensorEquiv q U : TensorL2 1 0 q)
      (compactTangentTensorEquiv q (W t) : TensorL2 1 0 q)
  rw [hd.2.2.1, hw.2.2.2, ← integral_neg]
  apply integral_congr_ae
  filter_upwards [] with x
  rw [hdot x]
  simp only [map_sub, map_smul, smul_eq_mul, inner_ricciSharp_right]
  rw [ricciTensor_symm (S.family.metric p) x ((W t).val x) (U.val x)]
  ring

end DifferentialGeometry.Analysis.Parabolic.TensorSpectral
end
