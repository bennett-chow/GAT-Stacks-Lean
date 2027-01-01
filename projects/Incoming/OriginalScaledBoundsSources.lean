/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeScaledBounds
import OriginalFluxRemainderSources

/-! # Both pointwise energy factors for the spatial estimate -/
noncomputable section
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.VectorField
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Analysis.Sobolev DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Laplacian.MetricExtension
open DifferentialGeometry.Geometry.Riemannian
open scoped BoundedContinuousFunction ENNReal Manifold ContDiff Topology InnerProductSpace NNReal
namespace DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.ComplexDifferential.KahlerDirichletHessian
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
variable [T2Space M] [SigmaCompactSpace M]
private local instance : IsManifold 𝓘(ℝ, E) ∞ M := ComplexManifold.realIsManifold
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

private local instance (U : TopologicalSpace.Opens M) : MeasurableSpace U := borel U
private local instance (U : TopologicalSpace.Opens M) : BorelSpace U := ⟨rfl⟩

local notation "II" => 𝓘(ℝ, E)

open DifferentialGeometry.Geometry DifferentialGeometry.Integral.DivergenceTheorem
local notation "Sc" => C^∞⟮II, M; ℝ⟯

local notation "PP" => ModelWithCorners.prod 𝓘(ℝ, ℝ) 𝓘(ℝ, E)
local notation "Vec" => Cₛ^∞⟮II; E, (fun p : M => TangentSpace II p)⟯

open Tensor0SBundle

local notation "Met" => SmoothRiemannianMetric II M

attribute [local instance] normedAddCommGroupTangentSpace normedSpaceTangentSpace

/-- The first factor adds only the scaled cutoff energy to the sampled
small terms. The second can also use the bounded Fisher and potential terms. -/
def nativePhysicalFactorsContract (g : Met) : Prop :=
  CanonicalKahler.Hermitian g →
  DifferentialForm.exteriorDerivative (ComplexManifold.canonicalFundamentalForm g) = 0 →
  ∀ (ρ u v : Sc) (q w : ℝ), 0 < q → ∀ (x : M), normGradSqFun g u x ≤ 1 →
    let V := gradG g u
    let H := nativeQuarterTurn V
    let Z := gradFun g v x - H x
    let L := fun y => Real.log (ρ y)
    let r := Real.sqrt q * nativeRowDiv g ρ V x + (u x - w) / Real.sqrt q / 2
    let t := Real.sqrt q * nativeRowDiv g ρ H x + v x / Real.sqrt q / 2
    let m : ℝ := Module.finrank ℝ E
    let B := nativeProfileEnergy g ρ u v q w x
    let S := nativeSolitonDefect g ρ q x (V x) (V x)
    let T := fun (X : Vec) => nativeScaledAction X (Real.sqrt q)
    let A := fun (X : Vec) (f : M → ℝ) => mvfderiv II f x (LeviCivita g X x (X x))
    0 ≤ B ∧ ∀ χ θ τ : Sc,
      let e := Real.sqrt (B + q * normGradSqFun g χ x)
      let F := Real.sqrt (1 + e ^ 2 + q * normGradSqFun g L x +
        q * normGradSqFun g θ x + q * normGradSqFun g τ x)
      0 ≤ e ∧ 1 ≤ F ∧ e ≤ F ∧
      1 - normGradSqFun g u x ≤ e ∧ |r| ≤ e ∧ |t| ≤ e ∧
      |g.inner x (V x) Z| ≤ e ∧ |g.inner x (H x) Z| ≤ e ∧
      |T V χ x| ≤ e ∧ |T H χ x| ≤ e ∧ |T V θ x| ≤ F ∧ |T V τ x| ≤ F ∧ |T H τ x| ≤ F ∧
      |q * A V τ| ≤ e * F ∧ |q * A H τ| ≤ e * F ∧ |q * (S - A V L)| ≤ 2 * e * F ∧
      ∀ z : ℝ, z ^ 2 ≤ 2 * (q * (m * frobeniusSqGradVector g V x) + r ^ 2) →
        |z| ≤ Real.sqrt (2 * (m + 1)) * e

private lemma small_terms {m a r t u v c : ℝ} (hm : 0 ≤ m) (hm' : m ≤ 1)
    (ha : 0 ≤ a) (hu : 0 ≤ u) (hv : 0 ≤ v) (hc : 0 ≤ c) :
    let B := 1 - m + a + r ^ 2 + t ^ 2 + u + v
    let e := Real.sqrt (B + c)
    0 ≤ B ∧ 0 ≤ e ∧ 1 - m ≤ e ∧ |r| ≤ e ∧ |t| ≤ e ∧
    a ≤ e ^ 2 ∧ r ^ 2 ≤ e ^ 2 ∧ u ≤ e ^ 2 ∧ v ≤ e ^ 2 ∧ c ≤ e ^ 2 := by
  intro B e
  have hr := sq_nonneg r
  have ht := sq_nonneg t
  have hb : 0 ≤ B := by unfold B; linarith
  have he : 0 ≤ e := Real.sqrt_nonneg _
  have h : e ^ 2 = B + c := Real.sq_sqrt (add_nonneg hb hc)
  unfold B at h
  refine ⟨hb, he, (sq_le_sq₀ (sub_nonneg.mpr hm') he).mp ?_,
    abs_le_of_sq_le_sq ?_ he, abs_le_of_sq_le_sq ?_ he, ?_, ?_, ?_, ?_, ?_⟩
  · nlinarith only [h, hr, ht, ha, hu, hv, hc, mul_nonneg hm (sub_nonneg.mpr hm')]
  all_goals linarith only [h, hr, ht, ha, hu, hv, hc, hm']

private lemma large_terms {e a b c : ℝ} (he : 0 ≤ e)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    let F := Real.sqrt (1 + e ^ 2 + a + b + c)
    1 ≤ F ∧ e ≤ F ∧ a ≤ F ^ 2 ∧ b ≤ F ^ 2 ∧ c ≤ F ^ 2 := by
  intro F
  have h0 : 0 ≤ F := Real.sqrt_nonneg _
  have h : F ^ 2 = 1 + e ^ 2 + a + b + c := Real.sq_sqrt (by positivity)
  refine ⟨(sq_le_sq₀ zero_le_one h0).mp ?_, (sq_le_sq₀ he h0).mp ?_, ?_, ?_, ?_⟩
  all_goals linarith only [sq_nonneg e, h, ha, hb, hc]

private lemma drift_factor {z m q a r e : ℝ} (hm : 0 ≤ m) (he : 0 ≤ e)
    (ha : q * a ≤ e ^ 2) (hr : r ^ 2 ≤ e ^ 2)
    (hz : z ^ 2 ≤ 2 * (q * (m * a) + r ^ 2)) :
    |z| ≤ Real.sqrt (2 * (m + 1)) * e := by
  apply abs_le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  linarith only [hz, hr, mul_le_mul_of_nonneg_left ha hm]

omit [SigmaCompactSpace M] in
/-- Both directions share one small square. In particular there is no
pointwise upper bound assumed on the transverse gradient. -/
theorem native_physical_factors (g : Met) : nativePhysicalFactorsContract g := by
  intro hg hclosed ρ u v q w hq x hu V H Z L r t m B S T A
  obtain ⟨hh, _, heq, _⟩ := native_score_pair g hg hclosed V
  have hv : g.inner x (V x) (V x) ≤ 1 := hu
  have hh' : g.inner x (H x) (H x) ≤ 1 := (hh x).1.trans_le hv
  have hG := normGradSqFun_nonneg g u x
  have hZ := metric_inner_self_nonneg g x Z
  have ha : 0 ≤ q * frobeniusSqGradVector g V x :=
    mul_nonneg hq.le (Finset.sum_nonneg fun _ _ => metric_inner_self_nonneg g x _)
  have hs : 0 ≤ q ^ 2 * nativeSolitonSquare g ρ q x :=
    mul_nonneg (sq_nonneg _) (tensorSq_nonneg _ _ _)
  have h0 (f : M → ℝ) := mul_nonneg hq.le (normGradSqFun_nonneg g f x)
  refine ⟨(small_terms (r := r) (t := t) hG hu hZ ha hs (le_refl (0 : ℝ))).1, ?_⟩
  intro χ θ τ e F
  obtain ⟨_, he, hm, hr, ht, hZ', hr', ha', hs', hc⟩ :=
    small_terms (r := r) (t := t) hG hu hZ ha hs (h0 χ)
  obtain ⟨hf, hef, hl, hθ, hτ⟩ := large_terms he (h0 L) (h0 θ) (h0 τ)
  have hf' : 0 ≤ F := zero_le_one.trans hf
  obtain ⟨hV, hS, hVZ⟩ := native_scaled_bounds g V x q e hq he hv ha'
  have haH : q * frobeniusSqGradVector g H x ≤ e ^ 2 := by
    change q * frobeniusSqGradVector g (nativeQuarterTurn V) x ≤ e ^ 2
    rw [heq]
    exact ha'
  obtain ⟨hH, _, hHZ⟩ := native_scaled_bounds g H x q e hq he hh' haH
  refine ⟨he, hf, hef, hm, hr, ht, hVZ Z hZ', hHZ Z hZ', (hV χ e he hc).1,
    (hH χ e he hc).1, (hV θ F hf' hθ).1, (hV τ F hf' hτ).1, (hH τ F hf' hτ).1,
    (hV τ F hf' hτ).2, (hH τ F hf' hτ).2, ?_,
    fun _ hz => drift_factor (show 0 ≤ m by unfold m; positivity) he ha' hr' hz⟩
  have h₁ : |q * S| ≤ e := hS (nativeSolitonDefect g ρ q) hs'
  have h₂ : |q * A V L| ≤ e * F := (hV L F hf' hl).2
  rw [mul_sub]
  refine (abs_sub _ _).trans ?_
  have h₃ : e * 1 ≤ e * F := mul_le_mul_of_nonneg_left hf he
  linarith only [h₁, h₂, h₃]

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_physical_factors))

end DifferentialGeometry.PDE.RicciFlow
end
