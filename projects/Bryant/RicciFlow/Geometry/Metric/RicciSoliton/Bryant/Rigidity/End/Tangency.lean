/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.End.DriftLiouville
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.End.ExponentialIntegrability
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.End.StrainTrace
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.End.TangencyFlux
import DifferentialGeometry.Geometry.Metric.Coordinates.InnerExpansion

/-! # Exponential tangency of a corrected field

The scalar drift divergence is tied to the actual field at every point. Its harmonicity
is an explicit differential identity in the hypothesis. The boundedness, integrability,
Liouville, and flux arguments are discharged here from the exterior estimates. The
reference lift is used only on the exterior.
-/

noncomputable section
open Bundle Filter Manifold MeasureTheory Set Topology
open scoped Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.DivergenceTheorem DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Topology.Morse DifferentialGeometry.Tensor0SBundle

namespace BryantBlueprint

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

/-- The scalar `div_g W + df(W)` used in the Liouville and ordinary flux arguments. -/
def outwardDriftDivergence (g : SmoothRiemannianMetric I M)
    (f : C^∞⟮I, M; ℝ⟯) (W : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) : C^∞⟮I, M; ℝ⟯ :=
  ⟨fun x => divergenceG g W x + tangentSectionAction W f x,
    (divergence_g_contMDiff g W).add (tangentSectionAction_contMDiff W f.contMDiff)⟩

omit [I.Boundaryless] [T2Space M] in
/-- If `W` differs from a field tangent to the level by at most `B` in metric norm, the
normal component is bounded by `B` wherever `|df| ≤ 1`. -/
theorem abs_action_le_of_tangent_approximation (g : SmoothRiemannianMetric I M)
    (f : C^∞⟮I, M; ℝ⟯) (x : M) (W U : TangentSpace I x) {B : ℝ} (hB : 0 ≤ B)
    (hf : normGradSqFun g f x ≤ 1) (hU : mvfderiv I f x U = 0)
    (hd : g.inner x (W - U) (W - U) ≤ B ^ 2) : |mvfderiv I f x W| ≤ B := by
  have hcs := Riemannian.abs_inner_le_sqrt_mul_sqrt g x (gradFun g f x) (W - U)
  have hdf : g.inner x (gradFun g f x) (W - U) = mvfderiv I f x W := by
    have he : g.inner x (gradFun g f x) (W - U) = mvfderiv I f x (W - U) :=
      inner_gradFun g f x (W - U)
    rw [he, map_sub, hU, sub_zero]
  rw [hdf] at hcs
  have hg' := Real.sqrt_le_sqrt hf
  rw [Real.sqrt_one] at hg'
  have hd' := Real.sqrt_le_sqrt hd
  rw [Real.sqrt_sq hB] at hd'
  exact hcs.trans ((mul_le_mul hg' hd' (Real.sqrt_nonneg _) zero_le_one).trans_eq (one_mul _))

end

section

variable {m : ℕ} {H : Type} [TopologicalSpace H] {M : Type} [TopologicalSpace M]
  [ChartedSpace H M] (I : ModelWithCorners ℝ (MorseModel (m + 1)) H)
  [I.Boundaryless] [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Tangency from the harmonic drift-divergence identity and the decay of the ordinary
divergence on a polynomial-volume exhaustion with growing regular-level area. -/
theorem action_eq_neg_divergence_of_harmonic_drift_divergence
    (g : SmoothRiemannianMetric I M) (p f : C^∞⟮I, M; ℝ⟯)
    (W : Cₛ^∞⟮I; MorseModel (m + 1), (TangentSpace I : M → Type)⟯)
    (U : ∀ x : M, TangentSpace I x)
    (hsol : gradientRicciSoliton g p 0)
    (hc : ∀ t : ℝ, IsCompact {x : M | f x ≤ t}) (hf₀ : ∀ x, 0 ≤ f x)
    (hE : ∀ x, normGradSqFun g f x ≤ 1) (hL : ∀ x, weightedLaplacian g p f x = 1)
    (hharm : ∀ x, weightedLaplacian g p (outwardDriftDivergence g f W) x = 0)
    (s : ℕ → ℝ) (hs : Tendsto s atTop atTop)
    (hr : ∀ n x, f x = s n → ¬ IsCriticalPointAt I f x)
    (ha : Tendsto (fun n => (regularLevelMeasure I g f (s n) (hr n)).real univ) atTop atTop)
    (hq : ∀ n (y : LevelSetSpace f (s n)), 0 < Real.sqrt (normGradSqFun g f y.1))
    {B C b K S : ℝ} (hB : 0 ≤ B) (hC : 0 ≤ C) (hb : 0 < b) (hK : 0 ≤ K) (N : ℕ)
    (hvol : ∀ᶠ n : ℕ in atTop, (riemannianVolumeMeasure (I := I) (M := M) g).real
      {x : M | f x ≤ n + 1} ≤ K * (n + 1 : ℝ) ^ N)
    (hdecay : ∀ x, S ≤ f x → |divergenceG g W x| ≤ C * Real.exp (-b * f x))
    (hU : ∀ x, S ≤ f x → mvfderiv I f x (U x) = 0)
    (hd : ∀ x, S ≤ f x → g.inner x (W x - U x) (W x - U x) ≤ B ^ 2) :
    ∀ x, mvfderiv I f x (W x) = -divergenceG g W x := by
  let D := outwardDriftDivergence g f W
  obtain ⟨K₀, hK₀⟩ := (hc S).bddAbove_image D.contMDiff.continuous.abs.continuousOn
  let B₀ := max 0 (max K₀ (C + B))
  have hD (x : M) : |D x| ≤ B₀ := by
    by_cases hx : f x ≤ S
    · exact (hK₀ ⟨x, hx, rfl⟩).trans ((le_max_left _ _).trans (le_max_right _ _))
    have he := lt_of_not_ge hx
    have hd₁ := hdecay x he.le
    have he' : Real.exp (-b * f x) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hb.le) (hf₀ x))
    have hd₂ := abs_action_le_of_tangent_approximation g f x (W x) (U x) hB
      (hE x) (hU x he.le) (hd x he.le)
    change |divergenceG g W x + mvfderiv I f x (W x)| ≤ B₀
    apply (abs_add_le _ _).trans
    exact (add_le_add (hd₁.trans ((mul_le_mul_of_nonneg_left he' hC).trans_eq (mul_one _)))
      hd₂).trans ((le_max_right _ _).trans (le_max_right _ _))
  obtain ⟨c, hconst⟩ := bounded_drift_harmonic_eq_const g p f D hsol hc hf₀ hE hL hharm
    (show 0 ≤ B₀ from le_max_left _ _) hD
  let vol := riemannianVolumeMeasure (I := I) (M := M) g
  let : IsFiniteMeasureOnCompacts vol := riemannianVolumeMeasure_isFiniteMeasureOnCompacts g
  have hi := integrable_of_exp_decay_of_polynomial_volume vol f (divergenceG g W)
    f.contMDiff.continuous (divergence_g_contMDiff g W).continuous hf₀ hc hb hC hK N hvol hdecay
  have htol : Tendsto (fun n => C * Real.exp (-b * s n)) atTop (𝓝 0) := by
    have h := (Real.tendsto_exp_neg_atTop_nhds_zero.comp
      ((tendsto_const_mul_atTop_of_pos hb).mpr hs)).const_mul C
    simpa only [Function.comp_def, neg_mul, mul_zero] using h
  have hc₀ := constant_drift_divergence_eq_zero I g f W s hr (fun n => hc (s n)) ha
    zero_lt_one (fun n y => ⟨hq n y, (Real.sqrt_le_sqrt (hE y.1)).trans_eq Real.sqrt_one⟩)
    (fun ε hε => by
      filter_upwards [htol.eventually_lt_const hε, hs.eventually_ge_atTop S] with n hn hsn y
      exact ((hdecay y.1 (y.2.symm ▸ hsn)).trans (by rw [y.2]; exact hn.le)))
    hi hconst
  intro x
  have hx := hconst x
  change divergenceG g W x + mvfderiv I f x (W x) = c at hx
  rw [hc₀] at hx
  linarith

end
end BryantBlueprint
