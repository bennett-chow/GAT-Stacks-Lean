/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscSchwarzMass
import OriginalDiscTraceMarginSources

/-! # Cubic Schwarz moments from the original affine path -/
noncomputable section
open Set Filter MeasureTheory ContinuousAlternatingMap Manifold Bundle
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.ComplexDifferential.ClosedForm
open DifferentialGeometry.ComplexDifferential.Kahler
open DifferentialGeometry.ComplexDifferential.Semipositive
open DifferentialGeometry.ComplexDifferential.DivisorNormal
open DifferentialGeometry.ComplexDifferential.CoordinateLog
open DifferentialGeometry.ComplexDifferential.CoordinateCrossing
open ComplexManifold ComplexManifold.PotentialCurrent
open ComplexManifold.PotentialCurrent.PositivityStokes
namespace DifferentialGeometry.PDE.RicciFlow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
attribute [local instance] ComplexManifold.realIsManifold
attribute [local instance] DifferentialGeometry.normedAddCommGroupTangentSpace
  DifferentialGeometry.normedSpaceTangentSpace
local notation "II" => 𝓘(ℝ, E)
variable [T2Space M] [SigmaCompactSpace M]
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Geometry.Connection

open DifferentialGeometry.Geometry.Curvature

open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.ComplexDifferential.KahlerDirichletHessian
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.VectorField
open scoped InnerProductSpace ENNReal
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

open DifferentialGeometry.Analysis.Parabolic.TimeSobolev

/-- On a proper slab use the original interior poles and the
same affine potential to obtain uniform cubic moments. -/
def nativeDiscSchwarzMomentContract (h : SmoothRiemannianMetric II M) : Prop :=
  ∀ (f : ℝ → C^∞⟮II, M; ℝ⟯) (g : ℝ → SmoothRiemannianMetric II M)
    (R : M → ℝ) (B χ : Form E M 2) (T : ℝ),
    nativeDiscAffineClockPath h f g R B χ T →
    (∀ t ∈ Ioo 0 T, CanonicalKahlerPotential.IsKahler (g t)) →
    ∀ (Q : ℝ → M → ℝ) (s b r U V : ℝ), 0 < s → s ≤ b → b < T → 0 < r → 0 ≤ U →
      let d : ℝ := Module.finrank ℝ E
      let μ := fun t => riemannianVolumeMeasure II M (g t)
      let c := 4 * (1 - b / T) * r
      let M₁ := 2 * d * V / c
      (∀ t ∈ Icc s b, IsFiniteMeasure (μ t) ∧ (μ t).real univ ≤ V ∧ Continuous (Q t) ∧
        ∀ x, |f t x| ≤ U ∧ 0 ≤ Q t x ∧
          ΔG (g t) (f t) x + (1 - t / T) * r * (4 * Q t x) ≤ d) →
      0 < c ∧ ∀ t ∈ Icc s b, Integrable (Q t) (μ t) ∧ (∫ x, Q t x ∂μ t) ≤ M₁ ∧
        ∀ A : ℝ, 0 ≤ A →
          let Y := fun x => Real.log (1 + Q t x) - A * f t x + (1 + A * U)
          Integrable (fun x => Y x ^ 3) (μ t) ∧
            (∫ x, Y x ^ 3 ∂μ t) ≤ SchwarzPotential.momentConstant A U V M₁

/-- Freeze the coefficient at the right endpoint of the slab.
Each slice uses its own interior pole. The integral estimate is
independent of that choice. -/
theorem native_disc_schwarz_moment (h : SmoothRiemannianMetric II M) :
    nativeDiscSchwarzMomentContract h := by
  intro f g R B χ T path hg Q s b r U V hs hsb hb hr hU d μ c M₁ hdata
  have hT := hs.trans_le (hsb.trans hb.le)
  have hc : 0 < c := mul_pos (mul_pos (by norm_num)
    (sub_pos.mpr ((div_lt_one hT).mpr hb))) hr
  refine ⟨hc, ?_⟩
  intro t ht
  have hw : t ∈ Ioo 0 T := ⟨hs.trans_le ht.1, ht.2.trans_lt hb⟩
  obtain ⟨hμ, hV, hQ, hq⟩ := hdata t ht
  obtain ⟨P, hk, _, hp⟩ := path.2.2.2.2.2 t hw
  have ha (x) : -d ≤ ΔG (g t) P x - ΔG (g t) (f t) x := by
    rw [← one_mul (ΔG (g t) P x)]
    apply native_disc_clock_laplacian (g t) (hg t hw) P (f t) 1 x
    intro w e
    rw [(path.2.2.2.1 t hw).2, one_mul]
    change 0 ≤ B x e + t * χ x e + manifoldDdc J (f t) (f t).contMDiff x e +
      manifoldDdc J P P.contMDiff x e - manifoldDdc J (f t) (f t).contMDiff x e
    rw [add_right_comm, add_sub_cancel_right]
    exact hp x w
  have hle (x) : ΔG (g t) (f t) x + c * Q t x ≤ d := by
    have h₁ := mul_le_mul_of_nonneg_right
      (sub_le_sub_left (div_le_div_of_nonneg_right ht.2 hT.le) 1)
      (mul_nonneg hr.le (hq x).2.1)
    unfold c
    linarith only [(hq x).2.2, h₁]
  have hd : 0 ≤ d := Nat.cast_nonneg _
  obtain ⟨hi, hm⟩ := native_disc_schwarz_mass (g t) hμ P (f t) (Q t) d c U hd hc hk
    (fun x => (abs_le.mp (hq x).1).1) hQ (fun x => (hq x).2.1) ha hle
  have hM : (∫ x, Q t x ∂μ t) ≤ M₁ := hm.trans
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hV (by positivity)) hc.le)
  refine ⟨hi, hM, ?_⟩
  intro A hA Y
  let K := 4 * (2 * A * U + 1) ^ 3
  have hK : 0 ≤ K := by unfold K; positivity
  have hc₁ : Integrable (fun _ : M => (1 : ℝ)) (μ t) := integrable_const _
  have hc₂ : Integrable (fun _ : M => K) (μ t) := integrable_const _
  have hu : Integrable (fun x => 24 * (1 + Q t x)) (μ t) := (hc₁.add hi).const_mul _
  have hB : Integrable (fun x => 24 * (1 + Q t x) + K) (μ t) := hu.add hc₂
  have hpoint (x) : 0 ≤ Y x ^ 3 ∧ Y x ^ 3 ≤ 24 * (1 + Q t x) + K :=
    SchwarzPotential.schwarz_cube_le (hq x).2.1 hA hU (hq x).1
  have hy : Continuous Y := by
    have hp' (x) : 0 < 1 + Q t x := add_pos_of_pos_of_nonneg one_pos (hq x).2.1
    exact (((continuous_const.add hQ).log (fun x => (hp' x).ne')).sub
      (continuous_const.mul (f t).contMDiff.continuous)).add continuous_const
  have hy' : Integrable (fun x => Y x ^ 3) (μ t) :=
    hB.mono' (hy.pow 3).aestronglyMeasurable (ae_of_all _ fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hpoint x).1]
      exact (hpoint x).2)
  refine ⟨hy', (integral_mono hy' hB (fun x => (hpoint x).2)).trans ?_⟩
  rw [integral_add hu hc₂, integral_const_mul, integral_add hc₁ hi,
    integral_const, integral_const, smul_eq_mul, smul_eq_mul, mul_one]
  change _ ≤ 24 * (V + M₁) + K * V
  linarith only [hM, hV, mul_le_mul_of_nonneg_left hV hK]

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_disc_schwarz_moment))

end DifferentialGeometry.PDE.RicciFlow
end
