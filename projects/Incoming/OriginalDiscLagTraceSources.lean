/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscLagTrace
import OriginalDiscGapPowerSources

/-! # Horizontal trace margins on the physical affine clock -/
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

/-- On one positive restart use the original scalar cap, a local
terminal chart margin and the exact lag identity. The coefficient
of the horizontal trace in the evolution stays fixed up to T. -/
def nativeDiscLagMarginContract {D : RealTimeInterval}
    (S : SolutionOn (I := II) (M := M) D) : Prop :=
  IsSolutionOn S → ∀ (h : SmoothRiemannianMetric II M) (R : M → ℝ) (B χ : Form E M 2)
    (T p a r : ℝ) (f v : ℝ → C^∞⟮II, M; ℝ⟯) (Q : ℝ → M → ℝ),
    let g := S.family.metric
    let W := fun t => (T - t) • v t + f t
    let d : ℝ := Module.finrank ℝ E
    0 < p → p < a → a < T → 0 < r →
    nativeDiscAffineClockPath h f g R B χ T → nativeAffinePotentialPath S p T f v →
    (∀ x, ∀ u : TangentSpace II x, let e := ![u, J x u]
      0 ≤ B x e ∧ 0 ≤ B x e + T * χ x e) →
    (∀ x, ∃ F : C^∞⟮II, M; ℝ⟯,
      (∀ u : TangentSpace II x, let e := ![u, J x u]
        r * manifoldDdc J F F.contMDiff x e ≤ B x e + T * χ x e) ∧
      ∀ t ∈ Ioo p T, 4 * Q t x = laplacian (LeviCivita (g t)) (g t) F x) →
    ContMDiffOn (𝓘(ℝ, ℝ).prod II) 𝓘(ℝ) ∞
      (fun z : ℝ × M => W z.1 z.2) (Ioo p T ×ˢ univ) ∧
    ∃ U : ℝ, 0 < U ∧ ∀ t ∈ Ico a T, ∀ x,
      |f t x| ≤ U ∧ |W t x| ≤ U ∧
      ΔG (g t) (f t) x + t / T * r * (4 * Q t x) ≤ d ∧
      4 * r * Q t x - d ≤ deriv (fun s => W s x) t - ΔG (g t) (W t) x

open private clock_lap_sum from RicciFlow.Geometry.Flow.RicciFlow.NativeDiscClockLaplacian

/-- Keep the margin r fixed. The factor t/T arises in the spatial
estimate for f alone and is absent in the lag field evolution. -/
theorem native_disc_lag_margin {D : RealTimeInterval}
    (S : SolutionOn (I := II) (M := M) D) : nativeDiscLagMarginContract S := by
  intro hS h R B χ T p a r f v Q g W d hp hpa ha hr path hv hsign hchart
  have hp' (t) (ht : t ∈ Ioo p T) : t ∈ Ioo 0 T := ⟨hp.trans ht.1, ht.2⟩
  obtain ⟨hs, he⟩ := native_disc_lag_trace S hS p T f v B χ hv
    (fun t ht => (path.2.2.2.1 t (hp' t ht)).2)
  have ha₀ := hp.trans hpa
  have hT := ha₀.trans ha
  obtain ⟨U, hU, hu, _⟩ := native_disc_affine_speed h f g R B χ T path
    (fun x u => (hsign x u).2) a ⟨ha₀, ha⟩
  refine ⟨hs, U, hU, ?_⟩
  intro t ht x
  have ht' : t ∈ Ioo p T := ⟨hpa.trans_le ht.1, ht.2⟩
  have hv' := (hv.2.2.2.1 t ht' x).unique (path.2.2.1 t (hp' t ht') x)
  have hcap : |W t x| ≤ U := by
    change |(T - t) * v t x + f t x| ≤ U
    rw [hv']
    exact (hu t ht x).2.2.2
  have hk := hv.2.1 t ht'
  obtain ⟨F, hm, hF⟩ := hchart x
  have hΔ : 4 * Q t x = ΔG (g t) F x :=
    (hF t ht').trans (laplacian_levi_eq (g t) F.contMDiff x)
  refine ⟨(hu t ht x).1, hcap, ?_, ?_⟩
  · have hw := div_nonneg (hp' t ht').1.le hT.le
    have hz := sub_nonneg.mpr ((div_le_one hT).mpr ht.2.le)
    have h₁ := native_disc_clock_laplacian (g t) hk F (f t) (-(t / T * r)) x (by
      intro u e
      have h₂ := mul_nonneg hz (hsign x u).1
      have h₃ := mul_le_mul_of_nonneg_left (hm u) hw
      have h₄ := congrArg (fun z => z * χ x e) (div_mul_cancel₀ t hT.ne')
      rw [(path.2.2.2.1 t (hp' t ht')).2]
      change 0 ≤ B x e + t * χ x e + manifoldDdc J (f t) (f t).contMDiff x e +
        -(t / T * r) * manifoldDdc J F F.contMDiff x e - manifoldDdc J (f t) (f t).contMDiff x e
      linarith only [h₂, h₃, h₄])
    rw [hΔ]
    unfold d
    linarith only [h₁]
  let e := smoothOrthoFrameBasis (g t) x
  have ho : ∀ i j, (g t).inner x (e i) (e j) = if i = j then (1 : ℝ) else 0 := by
    intro i j
    simpa only [e, smoothOrthoFrameBasis_apply, CurvedMapEnergy.frame] using
      CurvedMapEnergy.frame_orthonormal (g t) x i j
  rw [(he t ht' x).2, show 4 * r * Q t x = r * (4 * Q t x) by ring, hΔ,
    clock_lap_sum (g t) hk x e ho F, Finset.mul_sum]
  exact sub_le_sub (Finset.sum_le_sum fun i _ => hm (e i)) le_rfl

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_disc_lag_margin))

end DifferentialGeometry.PDE.RicciFlow
end
