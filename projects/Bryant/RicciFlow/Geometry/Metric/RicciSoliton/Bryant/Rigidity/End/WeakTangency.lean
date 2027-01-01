/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.End.HarmonicDivergence
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.End.WeightedTail

/-! # Weighted tangency before removing the constant

Law's global weighted-square estimate on the corrected strain suffices to control
the radial coefficient modulo one constant. This version uses the actual soliton model
in every dimension and does not require pointwise exponential estimates on the strain.
-/

noncomputable section
open Bundle Filter Manifold MeasureTheory Set Topology
open scoped ContDiff Manifold
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.DeTurck DifferentialGeometry.PDE.RicciFlow.Pullback
open DifferentialGeometry.Integral.DivergenceTheorem DifferentialGeometry.Tensor0SBundle

namespace BryantBlueprint

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

local notation "Vec" => Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯
local notation "TwoField" =>
  Tensor0SField (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M) (n := ∞) 2

/-- The square of ordinary divergence is controlled by the square of the actual
strain. The dimension factor allows a frame-free use of Law's weighted bound. -/
theorem divergence_sq_le_strain (g : SmoothRiemannianMetric I M) (W : Vec) (x : M)
    (h : Tensor0SSpace 2 I x)
    (hh : ∀ u v, h (vec2 (I := I) u v) = lieDerivMetric g W x u v) :
    (divergenceG g W x) ^ 2 ≤ (Module.finrank ℝ E : ℝ) / 4 * normSq0S g x 2 h := by
  classical
  let e := Module.finBasis ℝ (TangentSpace I x)
  have hsq := metricTracePair0SAt_sq_le_card_mul_normSq0S g e _ (basisInvMetric_isInverse g x e) h
  rw [trace_strain_eq_two_divergence g W x h hh] at hsq
  simp only [Fintype.card_fin] at hsq
  change (2 * divergenceG g W x) ^ 2 ≤ (Module.finrank ℝ E : ℝ) * normSq0S g x 2 h at hsq
  linarith only [hsq]

/-- Before the constant is removed, Liouville identifies the *same* constant on every
end slice. Weighted square integrability controls its difference from the radial
coefficient exponentially in the weighted absolute integral. -/
theorem exists_drift_constant_weighted_action [NeZero (Module.finrank ℝ E)] [ConnectedSpace M]
    [MeasurableSpace M] [BorelSpace M] (g : SmoothRiemannianMetric I M)
    (f : C^∞⟮I, M; ℝ⟯) (W : Vec) (U : ∀ x : M, TangentSpace I x)
    (h : TwoField) (hh : ∀ x u v, h x (vec2 (I := I) u v) = lieDerivMetric g W x u v)
    (hsol : gradientRicciSoliton g (-f) 0) (hc : ∀ t : ℝ, IsCompact {x : M | f x ≤ t})
    (hf₀ : ∀ x, 0 ≤ f x) (hE : ∀ x, normGradSqFun g f x ≤ 1)
    (hL : ∀ x, weightedLaplacian g (-f) f x = 1)
    (hW : ∀ x, weightedVectorLaplacian g (-f) W x = 0)
    (hstab : SteadyStabilityEquation g (-f) h)
    {B K S : ℝ} (hB : 0 ≤ B) (hdiv : ∀ x, S ≤ f x → |divergenceG g W x| ≤ K)
    (hU : ∀ x, S ≤ f x → mvfderiv I f x (U x) = 0)
    (hd : ∀ x, S ≤ f x → g.inner x (W x - U x) (W x - U x) ≤ B ^ 2)
    (μ : Measure M) (hi : Integrable (fun x => Real.exp (f x) * normSq0S g x 2 (h x)) μ)
    (hf : Integrable (fun x => Real.exp (-(f x / 2))) μ) :
    ∃ c : ℝ, (∀ x, mvfderiv I f x (W x) = c - divergenceG g W x) ∧
      Integrable (fun x => Real.exp (f x / 4) * |mvfderiv I f x (W x) - c|) μ := by
  let D := outwardDriftDivergence g f W
  obtain ⟨K₀, hK₀⟩ := (hc S).bddAbove_image D.contMDiff.continuous.abs.continuousOn
  let B₀ := max 0 (max K₀ (K + B))
  have hbound (x : M) : |D x| ≤ B₀ := by
    by_cases hx : f x ≤ S
    · exact (hK₀ ⟨x, hx, rfl⟩).trans ((le_max_left _ _).trans (le_max_right _ _))
    have hx' := (lt_of_not_ge hx).le
    have ha := abs_action_le_of_tangent_approximation g f x (W x) (U x) hB (hE x)
      (hU x hx') (hd x hx')
    change |divergenceG g W x + mvfderiv I f x (W x)| ≤ B₀
    exact (abs_add_le _ _).trans ((add_le_add (hdiv x hx') ha).trans
      ((le_max_right _ _).trans (le_max_right _ _)))
  obtain ⟨c, hconst⟩ := bounded_drift_harmonic_eq_const g (-f) f D hsol hc hf₀ hE hL
    (driftDivergence_harmonic g f hsol hL W hW h hh hstab) (le_max_left _ _) hbound
  have hc' x : mvfderiv I f x (W x) = c - divergenceG g W x := by
    have hh' := hconst x
    change divergenceG g W x + mvfderiv I f x (W x) = c at hh'
    linarith only [hh']
  refine ⟨c, hc', ?_⟩
  have hsq : Integrable (fun x => Real.exp (f x) * (divergenceG g W x) ^ 2) μ := by
    apply (hi.const_mul ((Module.finrank ℝ E : ℝ) / 4)).mono'
      (((Real.continuous_exp.comp f.contMDiff.continuous).mul
        ((divergence_g_contMDiff g W).continuous.pow 2)).aestronglyMeasurable)
    filter_upwards with x
    change ‖Real.exp (f x) * (divergenceG g W x) ^ 2‖ ≤ _
    rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (sq_nonneg _))]
    have hpt := mul_le_mul_of_nonneg_left (divergence_sq_le_strain g W x (h x) (hh x))
      (Real.exp_pos (f x)).le
    exact hpt.trans_eq (by ring)
  have hwt := weighted_abs_integrable_of_weighted_sq
    (((Real.continuous_exp.comp (f.contMDiff.continuous.div_const 4)).mul
      (divergence_g_contMDiff g W).continuous.abs).aestronglyMeasurable) hsq hf
  refine hwt.congr (Eventually.of_forall fun x => ?_)
  dsimp only
  rw [hc', sub_sub_cancel_left, abs_neg]

end BryantBlueprint
