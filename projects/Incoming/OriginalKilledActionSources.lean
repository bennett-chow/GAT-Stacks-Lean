/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeKilledAction
import OriginalTimeActionSources

/-! # Interior Hermitian action with ambient constants -/
noncomputable section
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.VectorField
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Analysis.Sobolev DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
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
attribute [local instance] normedAddCommGroupTangentSpace normedSpaceTangentSpace


/-- The moving Dirichlet action estimate. The time identities and spatial
approximation are inputs on the same scalar representative. -/
def nativeKilledHermitianContract (g : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) M) : Prop :=
  ∀ (ρ : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) (l : ℝ), IsCompact (domain ρ l) →
    RegularLevel (E := E) ρ l →
    ∀ (u : ℝ → M → ℝ) (s c K V B : ℝ), s < c → 0 ≤ K → 0 ≤ V →
    let ν := volume.restrict (Ioo s c)
    let m := fun t => riemannianVolumeMeasure 𝓘(ℝ, E) M (g t)
    let μ := fun t => (m t).restrict (domain ρ l)
    let R := fun t => metricScalarAt (g t)
    let C := fun t x => R t x ^ 2 / 2 + tensorSq (g t) (ricciBilinear (g t)) x
    let F := fun t => ∫ x, C t x ∂m t
    let Y := fun t => ∫ x, u t x ^ 2 ∂μ t
    let G := fun t => ∫ x, normGradSqFun (g t) (u t) x ∂μ t
    let U := fun t => ∫ x, R t x * u t x ^ 2 ∂μ t
    let W := fun t => ∫ x, 2 * ricciTensor (g t) x (gradFun (g t) (u t) x)
      (gradFun (g t) (u t) x) - R t x * normGradSqFun (g t) (u t) x ∂μ t
    let Z := fun t => ∫ x, (laplacian (LeviCivita (g t)) (g t) (u t) x) ^ 2 ∂μ t
    let H := fun t => tensorSq (g t) (hermitianHessian (g t) (u t))
    let J := fun t => ∫ x, H t x ∂μ t
    (∀ᵐ t ∂ν, IsKahler (g t) ∧ LeviNonnegative (g t) ρ l ∧ IsFiniteMeasure (m t) ∧
      (m t).real univ ≤ V ∧ Integrable (C t) (m t) ∧ (∀ᵐ x ∂μ t, -K ≤ R t x) ∧
      AEStronglyMeasurable (u t) (μ t) ∧ (∀ᵐ x ∂μ t, |u t x| ≤ B) ∧
      nativeDirichletApproximation (g t) ρ l (u t)) →
    Integrable F ν → Integrable G ν → Integrable Z ν → AEStronglyMeasurable Y ν →
    AEStronglyMeasurable U ν → AEStronglyMeasurable W ν → AEStronglyMeasurable J ν →
    nativeInteriorDissipation s c Y (fun t => 2 * G t + U t) →
    nativeInteriorDissipation s c G (fun t => 2 * Z t - W t) →
    let A := (1 + K * (c - s)) * (V * B ^ 2) / 2
    let D := A + (c - s) * B ^ 2 * ∫ t, F t ∂ν
    (∀ᵐ t ∂ν, Integrable (H t) (μ t)) ∧ Integrable J ν ∧ (∫ t, G t ∂ν) ≤ A ∧
    ∀ a b : ℝ, s < a → a < b → b < c →
      (∫ t in Icc a b, J t) ≤ D / (2 * (a - s))

/-- Estimate the Dirichlet action on every interior interval with ambient constants. -/
theorem native_killed_hermitian (g : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) M) :
    nativeKilledHermitianContract g := by
  intro ρ l hd hr u s c K V B hsc hk hv ν m μ R C F Y G U W Z H J ht
    hf hg hz hym hum hwm hjm hY hG A D
  have hslice : ∀ᵐ t ∂ν, Integrable (H t) (μ t) ∧ Y t ≤ V * B ^ 2 ∧
      -K * Y t ≤ U t ∧ |U t| ≤ B ^ 2 * (V + F t) ∧ 2 * J t ≤ Z t ∧
      |W t| ≤ Z t + B ^ 2 * F t := by
    filter_upwards [ht] with t h
    obtain ⟨hkg, hl, hfin, hvol, hci, hR, hme, hb, happ⟩ := h
    obtain ⟨_, _, hy, hu, hu', hcost⟩ :=
      native_killed_cost (g t) (domain ρ l) (u t) K V B hfin hvol hci hR hme hb
    obtain ⟨hi, hi', v, hv', he, hj, hh, hz'⟩ := happ
    obtain ⟨_, hH, _, hh', hw⟩ :=
      native_weak_dirichlet_variation (g t) hkg ρ l hd (u t) v hi he hj hr hl hv' hh hi' hz' B hb
    exact ⟨hH, hy, hu, hu', hh', hw.trans (add_le_add_right
      (mul_le_mul_of_nonneg_left hcost (sq_nonneg B)) _)⟩
  have hyn (t) : 0 ≤ Y t := integral_nonneg fun _ => sq_nonneg _
  have hgn (t) : 0 ≤ G t := integral_nonneg fun _ => metric_inner_self_nonneg _ _ _
  have hjn (t) : 0 ≤ J t := integral_nonneg fun _ => tensorSq_nonneg _ _ _
  have hfn (t) : 0 ≤ F t := integral_nonneg fun _ =>
    add_nonneg (div_nonneg (sq_nonneg _) zero_le_two) (tensorSq_nonneg _ _ _)
  have hy : Integrable Y ν := by
    refine (integrable_const (V * B ^ 2)).mono' hym ?_
    filter_upwards [hslice] with t h
    rw [Real.norm_eq_abs, abs_of_nonneg (hyn t)]
    exact h.2.1
  have hu : Integrable U ν := by
    refine (((integrable_const V).add hf).const_mul (B ^ 2)).mono' hum ?_
    filter_upwards [hslice] with t h
    rw [Real.norm_eq_abs]
    exact h.2.2.2.1
  have hw : Integrable W ν := by
    refine (hz.add (hf.const_mul (B ^ 2))).mono' hwm ?_
    filter_upwards [hslice] with t h
    rw [Real.norm_eq_abs]
    exact h.2.2.2.2.2
  obtain ⟨hA, hJ, _, hD⟩ := native_killed_energy s c K V B Y G Z J U W F hsc hk hv
    hy hg hz hu hw hf hjm (hslice.mono fun t h =>
      ⟨hyn t, h.2.1, h.2.2.1, hgn t, hjn t, h.2.2.2.2.1, hfn t,
        (le_abs_self _).trans h.2.2.2.2.2⟩) hY hG
  refine ⟨hslice.mono fun _ h => h.1, hJ, hA, ?_⟩
  intro a b ha hab hb
  obtain ⟨h₁, h₂⟩ := hD a b ha hab hb
  rw [le_div_iff₀ (mul_pos zero_lt_two (sub_pos.mpr ha)), ← mul_assoc, mul_comm _ (2 : ℝ)]
  exact (le_div_iff₀ (sub_pos.mpr ha)).mp (h₁.trans h₂)

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_killed_hermitian))

end DifferentialGeometry.PDE.RicciFlow
end
