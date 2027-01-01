/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscAdaptedPatch

/-! # Action under constant changes of the logarithm -/
noncomputable section
open Bundle Manifold Set Filter DifferentialGeometry
open DifferentialGeometry.DifferentialForm DifferentialGeometry.ComplexDifferential
open ComplexManifold ComplexManifold.PotentialCurrent
open ComplexManifold.PotentialCurrent.PositivityStokes
open MeasureTheory DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.VectorField
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Analysis.ConvexLogCutoff
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.Geometry.Curvature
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

/-- Scale the log internally for the cutoff margin, preserving
the physical volume and undoing the square on the action. -/
def nativeDiscScaleActionContract (h : SmoothRiemannianMetric II M) : Prop :=
  let B := canonicalFundamentalForm h
  ∀ (L : Sc) (C : ℝ), (∀ z : ℝ, IsCompact {x | L x ≤ z}) →
    0 ≤ C → IsSemipositive11 (manifoldDdc J (-L) (-L).contMDiff + C • B) →
    let c := (1 + C)⁻¹
    let f := c • L
    (0 < c) ∧ (0 ≤ c * C) ∧ (c * C < 1) ∧
    (∀ z : ℝ, IsCompact {x | f x ≤ z}) ∧
    IsSemipositive11 (manifoldDdc J (-f) (-f).contMDiff + (c * C) • B) ∧
    (∀ (W : Form E M 2) (k : ℕ),
      let R (u : Sc) : Form E M ((k + 1) * 2) := castForm (by omega)
        (wedge (formWedgePow W k) (differentialWedge u (manifoldDc J u u.contMDiff)))
      R f = (c ^ 2) • R L) ∧
    ∀ {D : RealTimeInterval} (S : SolutionOn (I := II) (M := M) D) (a T Y : ℝ),
      let g := fun r => S.family.metric (a + r)
      let A (u : Sc) := ∫ r, ∫ x, normGradSqFun (g r) u x ∂riemannianVolumeMeasure II M (g r)
        ∂timeMeasure T
      slabAction S a T (fun t => normGradSqFun (S.family.metric t) f) → A f ≤ Y →
      slabAction S a T (fun t => normGradSqFun (S.family.metric t) L) ∧
        A L ≤ (1 + C) ^ 2 * Y

open private cutoff_apply from RicciFlow.Analysis.Complex.NativePhysicalEnergyIntegral

omit [T2Space M] [SigmaCompactSpace M] in
private lemma scale_square (L : Sc) (c : ℝ) :
    let Q (f : Sc) := differentialWedge f (manifoldDc J f f.contMDiff)
    Q (c • L) = (c ^ 2) • Q L := by
  intro Q
  apply ContMDiffSection.ext
  intro x
  ext v
  have hv : v = ![v 0, v 1] := by ext i; fin_cases i <;> rfl
  rw [hv]
  change Q (c • L) x ![v 0, v 1] = c ^ 2 * Q L x ![v 0, v 1]
  unfold Q
  rw [cutoff_apply, cutoff_apply]
  have he (w : TangentSpace II x) :
      mvfderiv II (c • L) x w = c * mvfderiv II L x w :=
    mvfderiv_const_smul_apply c (L.contMDiff.mdifferentiable (by simp) x) w
  simp only [he]
  ring

omit [T2Space M] [SigmaCompactSpace M] in
private lemma scale_norm (g : SmoothRiemannianMetric II M) (L : Sc) (c : ℝ) (x : M) :
    normGradSqFun g (⇑(c • L)) x = c ^ 2 * normGradSqFun g L x := by
  have hd : HasDerivAt (fun z : ℝ => c * z) c (L x) := by
    simpa using (hasDerivAt_id' (L x)).const_mul c
  change normGradSqFun g (fun y => c * L y) x = _
  rw [normGradSqFun_def, gradFun_comp g hd.differentiableAt
    (L.contMDiff.mdifferentiable (by simp) x), hd.deriv, normGradSqFun_def]
  simp only [map_smul, _root_.smul_apply, smul_eq_mul]
  ring

private lemma unscale_slab {D : RealTimeInterval} (S : SolutionOn (I := II) (M := M) D)
    (a T : ℝ) (F G : ℝ → M → ℝ) (d : ℝ) (hd : 0 ≤ d)
    (he : ∀ t x, F t x = d * G t x) (h : slabAction S a T G) (Y : ℝ) :
    let μ := fun r => riemannianVolumeMeasure II M (S.family.metric (a + r))
    (∫ r, ∫ x, G (a + r) x ∂μ r ∂timeMeasure T) ≤ Y →
      slabAction S a T F ∧ (∫ r, ∫ x, F (a + r) x ∂μ r ∂timeMeasure T) ≤ d * Y := by
  intro μ hY
  have hf (t) : F t = fun x => d * G t x := funext (he t)
  have hi (r) : (∫ x, F (a + r) x ∂μ r) = d * ∫ x, G (a + r) x ∂μ r := by
    rw [hf, integral_const_mul]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · filter_upwards [h.1] with r hr
    rw [hf]
    exact hr.const_mul d
  · change Integrable (fun r => ∫ x, F (a + r) x ∂μ r) (timeMeasure T)
    simp only [hi]
    exact h.2.const_mul d
  simp only [hi, integral_const_mul]
  exact mul_le_mul_of_nonneg_left hY hd

/-- Changing only the auxiliary logarithm gives a strict
margin for the Levi test and scales both energies quadratically. -/
theorem native_disc_scale_action (h : SmoothRiemannianMetric II M) :
    nativeDiscScaleActionContract h := by
  unfold nativeDiscScaleActionContract
  intro B L C hk hC he c f
  have hp : 0 < 1 + C := by positivity
  have hc : 0 < c := inv_pos.mpr hp
  have h₁ : c * C < 1 := by
    rw [show c = (1 + C)⁻¹ from rfl, inv_mul_lt_iff₀ hp]
    linarith
  refine ⟨hc, mul_nonneg hc.le hC, h₁, ?_, ?_, ?_, ?_⟩
  · intro z
    have hz : {x | f x ≤ z} = {x | L x ≤ z / c} := by
      ext x
      change c * L x ≤ z ↔ L x ≤ z / c
      rw [le_div_iff₀ hc, mul_comm]
    rw [hz]
    exact hk _
  · have hs : manifoldDdc J (-f) (-f).contMDiff + (c * C) • B =
        c • (manifoldDdc J (-L) (-L).contMDiff + C • B) := by
      have hneg : -f = c • (-L) := (smul_neg c L).symm
      rw [hneg, smul_add, smul_smul]
      exact congrArg (· + (c * C) • B)
        (manifoldDdc_smul J c (-L).contMDiff (c • (-L)).contMDiff)
    rw [hs]
    exact ⟨fun x v w => congrArg (c * ·) (he.1 x v w), fun x v => mul_nonneg hc.le (he.2 x v)⟩
  · intro W k R
    have hq := scale_square L c
    dsimp only at hq
    dsimp only [R, f]
    rw [hq, wedge_smul, castForm_smul]
  intro D S a T Y g A h hy
  refine unscale_slab S a T _ _ ((1 + C) ^ 2) (sq_nonneg _) ?_ h Y hy
  intro t x
  dsimp only [f]
  rw [scale_norm, ← mul_assoc, ← mul_pow, show (1 + C) * c = 1 from mul_inv_cancel₀ hp.ne',
    one_pow, one_mul]

end DifferentialGeometry.PDE.RicciFlow
end
