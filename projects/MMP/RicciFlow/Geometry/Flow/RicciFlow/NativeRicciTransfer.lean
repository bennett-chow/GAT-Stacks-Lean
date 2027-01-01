/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeCompactFlux

/-! # The signed drift in the longitudinal Ricci transfer -/
noncomputable section
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.VectorField
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Analysis.Sobolev DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Laplacian.MetricExtension
open scoped Manifold ContDiff Topology InnerProductSpace NNReal
namespace DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.ComplexDifferential.KahlerDirichletHessian
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
variable [T2Space M] [SigmaCompactSpace M]
private local instance : IsManifold 𝓘(ℝ, E) ∞ M := ComplexManifold.realIsManifold
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
local notation "II" => 𝓘(ℝ, E)
local notation "Sc" => C^∞⟮II, M; ℝ⟯

open DifferentialGeometry.Geometry DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Integral.DivergenceTheorem
local notation "Met" => SmoothRiemannianMetric II M
local notation "Vec" => Cₛ^∞⟮II; E, (fun p : M => TangentSpace II p)⟯

local notation "PP" => ModelWithCorners.prod 𝓘(ℝ, ℝ) 𝓘(ℝ, E)

open ComplexManifold

attribute [local instance] normedAddCommGroupTangentSpace normedSpaceTangentSpace

/-- Differentiate the centered drift in the longitudinal field. The
half metric term cancels before any estimates. -/
def nativeRicciTransferContract (g : Met) : Prop :=
  ∀ (ρ u : Sc) (q w : ℝ), (∀ x, 0 < ρ x) → 0 < q →
    let m : ℝ := Module.finrank ℝ E
    let V := gradG g u
    let L := fun x => Real.log (ρ x)
    let T := nativeScaledAction V (Real.sqrt q)
    let X := fun x => (u x - w) / Real.sqrt q
    let r := fun x => Real.sqrt q * nativeRowDiv g ρ V x + X x / 2
    let A := frobeniusSqGradVector g V
    let C := fun x => mvfderiv II L x (LeviCivita g V x (V x))
    let S := nativeSolitonDefect g ρ q
    (∀ x, normGradSqFun g u x ≤ 1) →
    ∃ z : Sc, (∀ x, z x = -(T L x) - X x / 2) ∧
      (∀ x, z x ^ 2 ≤ 2 * (q * (m * A x) + r x ^ 2)) ∧
      ∀ x, T z x = q * (S x (V x) (V x) - ricciBilinear g x (V x) (V x) - C x)

private lemma lag_cancellation (q h d a e r : ℝ) (hp : 0 < q)
    (hs : h = Real.sqrt q) :
    h * ((-h) * (a + e) - (1 / (2 * h)) * d) =
      q * (r - e - (1 / (2 * q)) * d - r - a) := by
  subst h
  have h := Real.sqrt_pos.mpr hp
  field_simp
  nlinarith only [congrArg (fun t => t * (a + e)) (Real.sq_sqrt hp.le)]

omit [SigmaCompactSpace M] in
private lemma signed_drift (g : Met) (ρ u : Sc) (q w : ℝ)
    (hp : ∀ x, 0 < ρ x) (hq : 0 < q) :
    let V := gradG g u
    let T := nativeScaledAction V (Real.sqrt q)
    let L := fun x => Real.log (ρ x)
    ∃ z : Sc, (∀ x, z x = -(T L x) - (u x - w) / Real.sqrt q / 2) ∧
      ∀ x, T z x = q * (nativeSolitonDefect g ρ q x (V x) (V x) -
        ricciBilinear g x (V x) (V x) - mvfderiv II L x (LeviCivita g V x (V x))) := by
  intro V T L
  let l : Sc := ⟨L, fun x =>
    (Real.contDiffAt_log.mpr (hp x).ne').contMDiffAt.comp x (ρ.contMDiff x)⟩
  let p := fun x => g.inner x (V x) (gradG g l x)
  have hm : ContMDiff II 𝓘(ℝ, ℝ) ∞ p := contMDiff_g_inner_of_smooth_sections g V (gradG g l)
  let b := (⇑u) - fun _ : M => w
  have hb : ContMDiff II 𝓘(ℝ, ℝ) ∞ b := u.contMDiff.sub contMDiff_const
  let h := Real.sqrt q
  let f := fun x => (-h) * p x
  let j := fun x => (1 / (2 * h)) * b x
  have hf : ContMDiff II 𝓘(ℝ, ℝ) ∞ f := contMDiff_const.mul hm
  have hj : ContMDiff II 𝓘(ℝ, ℝ) ∞ j := contMDiff_const.mul hb
  refine ⟨⟨f - j, hf.sub hj⟩, ?_, ?_⟩
  · intro x
    have he : p x = mvfderiv II L x (V x) := by
      change g.inner x (V x) (gradFun g L x) = _
      rw [inner_gradFun_right]
      rfl
    change -h * p x - 1 / (2 * h) * (u x - w) =
      -(h * mvfderiv II L x (V x)) - (u x - w) / h / 2
    rw [he]
    ring
  intro x
  have hd := (LeviCivita_isMetricCompatible g).mvfderiv_inner (V x)
    (V.contMDiff.mdifferentiable (by simp) x)
    ((gradG g l).contMDiff.mdifferentiable (by simp) x)
  rw [g.symm x (V x)] at hd
  have he : mvfderiv II p x (V x) =
      mvfderiv II L x (LeviCivita g V x (V x)) + hessFun g L x (V x) (V x) := by
    have hl : ContMDiff II 𝓘(ℝ, ℝ) ∞ L := l.contMDiff
    rw [hessFun_eq_cov_grad g hl, mvfderiv_real_eq_mfderiv II L, ← inner_gradFun_right]
    exact hd
  have hv : mvfderiv II b x (V x) = g.inner x (V x) (V x) := by
    unfold b
    rw [mvfderiv_sub (u.contMDiff.mdifferentiable (by simp) x) mdifferentiableAt_const,
      mvfderiv_const, sub_zero]
    change _ = g.inner x (V x) (gradFun g u x)
    rw [inner_gradFun_right]
    rfl
  have hs : nativeSolitonDefect g ρ q x (V x) (V x) =
      ricciBilinear g x (V x) (V x) - hessFun g L x (V x) (V x) -
      (1 / (2 * q)) * g.inner x (V x) (V x) := by
    simp only [nativeSolitonDefect, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
    rfl
  change h * mvfderiv II (f - j) x (V x) = _
  rw [hs, mvfderiv_sub (hf.mdifferentiable (by simp) x) (hj.mdifferentiable (by simp) x),
    sub_apply]
  unfold f j
  rw [mvfderiv_const_mul II _ (hm.mdifferentiable (by simp) x),
    mvfderiv_const_mul II _ (hb.mdifferentiable (by simp) x)]
  change h * ((-h) * mvfderiv II p x (V x) - 1 / (2 * h) * mvfderiv II b x (V x)) = _
  rw [he, hv]
  exact lag_cancellation q h _ _ _ _ hq rfl

private lemma drift_square (a b c : ℝ) (ha : a ^ 2 ≤ c) :
    (a - b) ^ 2 ≤ 2 * (c + b ^ 2) := by
  nlinarith only [ha, sq_nonneg (a + b)]

omit [SigmaCompactSpace M] in
/-- The drift is the ordinary scaled divergence minus the score.
It can be controlled before pairing its derivative with any test. -/
theorem native_ricci_transfer (g : Met) : nativeRicciTransferContract g := by
  intro ρ u q w hp hq m V L T X r A C S hu
  obtain ⟨z, hz, hd⟩ := signed_drift g ρ u q w hp hq
  refine ⟨z, hz, ?_, hd⟩
  obtain ⟨_, _, he, hb, _⟩ := native_row_divergence g ρ V hp hu
  intro x
  have h : z x = Real.sqrt q * divergenceG g V x - r x := by
    rw [hz]
    unfold r X nativeScaledAction
    rw [he]
    ring
  rw [h]
  apply drift_square
  rw [mul_pow, Real.sq_sqrt hq.le]
  exact mul_le_mul_of_nonneg_left (hb x).1 hq.le

end DifferentialGeometry.PDE.RicciFlow
end
