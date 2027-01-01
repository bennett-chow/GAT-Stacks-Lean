/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscPhysicalEnergy

/-! # One-sided Levi margin and monotonicity for the convex logarithmic tests -/
noncomputable section
open Bundle Manifold Set Filter DifferentialGeometry
open DifferentialGeometry.DifferentialForm DifferentialGeometry.ComplexDifferential
open ComplexManifold ComplexManifold.PotentialCurrent
open ComplexManifold.PotentialCurrent.PositivityStokes
open MeasureTheory DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.VectorField
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Analysis.ConvexLogCutoff
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.PDE.RicciFlow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
attribute [local instance] ComplexManifold.realIsManifold
local notation "II" => 𝓘(ℝ, E)
private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
local notation "Sc" => C^∞⟮𝓘(ℝ, E), M; ℝ⟯
variable [T2Space M] [SigmaCompactSpace M]

/-- Convex truncation preserves the one-sided Hessian
margin and decreases the energy against any positive power. -/
def nativeDiscLogProfileContract (h : SmoothRiemannianMetric II M) : Prop :=
  let B := canonicalFundamentalForm h
  CanonicalKahlerPotential.IsKahler h →
  ∀ (L : Sc) (C : ℝ), (∀ z : ℝ, IsCompact {x | L x ≤ z}) →
    0 ≤ C → C < 1 → IsSemipositive11 (manifoldDdc J (-L) (-L).contMDiff + C • B) →
    ∀ r : ℝ, ∃ f : Sc, (∀ x, f x = rho (r - L x)) ∧ HasCompactSupport (⇑f) ∧
      (∀ x v, v ≠ 0 → 0 < (manifoldDdc J f f.contMDiff + B) x ![v, J x v]) ∧
      ∀ k : ℕ, ∀ b : Module.Basis (Fin ((k + 1) * 2)) ℝ E, IsComplexOriented b →
        ∀ W : Form E M 2, IsClosedReal11 W → (∀ x v, v ≠ 0 → 0 < W x ![v, J x v]) →
          let R (a : Sc) : Form E M ((k + 1) * 2) := castForm (by omega)
            (wedge (formWedgePow W k) (differentialWedge a (manifoldDc J a a.contMDiff)))
          ∀ x, R f x (fun i => (b i : TangentSpace II x)) ≤
            R L x (fun i => (b i : TangentSpace II x))

open private differential_scalar_comp from DifferentialGeometry.Geometry.Operator.HessianComposition
open private cutoff_apply cutoff_invariant
  from RicciFlow.Analysis.Complex.NativePhysicalEnergyIntegral
open private eval_nonneg from RicciFlow.Geometry.Flow.RicciFlow.NativeOpenMass
open private even_comm from RicciFlow.Analysis.Complex.LocalPotentialVolumeConvergence
open private dd translate translated_support moving_lower
  from RicciFlow.Geometry.Flow.RicciFlow.NativeLeviCutoffs

private def log_square (u : Sc) := differentialWedge u (manifoldDc J u u.contMDiff)

omit [T2Space M] [SigmaCompactSpace M] in
private lemma square_diagonal (u : Sc) (x : M) (v : TangentSpace II x) :
    log_square u x ![v, J x v] =
      ((mvfderiv II u x (J x v)) ^ 2 + (mvfderiv II u x v) ^ 2) / 2 := by
  rw [log_square, cutoff_apply]
  simp only [J, canonicalRealTangentJ_sq, map_neg]
  ring

omit [T2Space M] [SigmaCompactSpace M] in
private lemma log_contraction (L f : Sc) (r : ℝ) (hf : ∀ x, f x = rho (r - L x)) :
    IsSemipositive11 (log_square L - log_square f) := by
  rw [sub_eq_add_neg, ← neg_one_smul ℝ (log_square f)]
  constructor
  · intro x v w
    change log_square L x ![J x v, J x w] + (-1) * log_square f x ![J x v, J x w] =
      log_square L x ![v, w] + (-1) * log_square f x ![v, w]
    unfold log_square
    rw [cutoff_invariant L, cutoff_invariant f]
  intro x v
  change 0 ≤ log_square L x ![v, J x v] + (-1) * log_square f x ![v, J x v]
  let F := fun z : ℝ => rho (r - z)
  let c := deriv rho (r - L x)
  have hd : HasDerivAt F (-c) (L x) := by
    have h := (rho_spec.1.differentiable (by simp) _).hasDerivAt.comp (L x)
      ((hasDerivAt_id' (L x)).const_sub r)
    rw [mul_neg_one] at h
    exact h
  have he (w : TangentSpace II x) : mvfderiv II f x w = -c * mvfderiv II L x w := by
    rw [show (⇑f) = fun y => F (L y) from funext hf,
      differential_scalar_comp (I := II) x hd.differentiableAt
        (L.contMDiff.mdifferentiable (by simp) x) w, hd.deriv]
  have hc : c ^ 2 ≤ 1 := pow_le_one₀ (rho_spec.2.2.2.2.1 _).1 (rho_spec.2.2.2.2.1 _).2
  rw [square_diagonal, square_diagonal, he, he, mul_pow, mul_pow, neg_sq]
  linarith only [mul_le_mul_of_nonneg_right hc (sq_nonneg (mvfderiv II L x (J x v))),
    mul_le_mul_of_nonneg_right hc (sq_nonneg (mvfderiv II L x v))]

omit [T2Space M] [SigmaCompactSpace M] in
private lemma log_mono (L f : Sc) (h : IsSemipositive11 (log_square L - log_square f))
    (k : ℕ) (b : Module.Basis (Fin ((k + 1) * 2)) ℝ E) (hb : IsComplexOriented b)
    (W : Form E M 2) (hw : IsClosedReal11 W) (hp : ∀ x v, v ≠ 0 → 0 < W x ![v, J x v])
    (x : M) :
    let R (a : Sc) : Form E M ((k + 1) * 2) := castForm (by omega)
      (wedge (formWedgePow W k) (log_square a))
    R f x (fun i => (b i : TangentSpace II x)) ≤ R L x (fun i => (b i : TangentSpace II x)) := by
  have ht := PositiveCone.isStronglyPositive_formWedgePow W hw.2 hp k
  have hn := eval_nonneg (by omega) b hb h ht x
  rw [sub_eq_add_neg, ← neg_one_smul ℝ (log_square f), add_wedge, smul_wedge, castForm_add,
    castForm_smul] at hn
  let T (a : Sc) : Form E M ((k + 1) * 2) := castForm (by omega)
    (wedge (log_square a) (formWedgePow W k))
  let e := fun i => (b i : TangentSpace II x)
  change 0 ≤ T L x e + (-1) * T f x e at hn
  dsimp only
  rw [even_comm (formWedgePow W k) (log_square f), castForm_castForm,
    even_comm (formWedgePow W k) (log_square L), castForm_castForm]
  change T f x e ≤ T L x e
  linarith only [hn]

omit [SigmaCompactSpace M] in
/-- Use the same convex function both for the Levi lower bound
and the contractive differential. The strict margin is fixed
before any translation. -/
theorem native_disc_log_profile (h : SmoothRiemannianMetric II M) :
    nativeDiscLogProfileContract h := by
  unfold nativeDiscLogProfileContract
  intro B hh L C hk hc hc' he r
  let f := translate (-L) r
  have hf (x) : f x = rho (r - L x) := by
    change rho (-L x + r) = _
    rw [sub_eq_add_neg, add_comm]
  refine ⟨f, hf, translated_support L hk r, ?_, log_mono L f (log_contraction L f r hf)⟩
  intro x v hv
  have hp : 0 < B x ![v, J x v] := by
    rw [show B = canonicalFundamentalForm h from rfl, canonicalFundamentalForm_apply h hh.1, hh.1]
    exact h.pos x v hv
  have hl : -(C * B x ![v, J x v]) ≤ dd f x ![v, J x v] :=
    moving_lower h hh (-L) C hc he r x v
  change 0 < dd f x ![v, J x v] + B x ![v, J x v]
  linarith only [hl, mul_lt_mul_of_pos_right hc' hp]

end DifferentialGeometry.PDE.RicciFlow
end
