/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscSpeedOffset

/-! # Identifying the limiting fundamental form -/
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

open FCapacityPotentialRicciFlow FCapacityPotentialRicciFlowProof

/-- A limit of tangent pairings and the second spatial derivatives
of the potential suffices for equality of the smooth forms. -/
def nativeDiscLimitFormContract (h : SmoothRiemannianMetric II M) : Prop :=
  CanonicalKahlerPotential.IsKahler h →
    ∀ (T : ℝ) (A χ : Form E M 2) (g : ℝ → SmoothRiemannianMetric II M)
      (f : ℝ → C^∞⟮II, M; ℝ⟯) (φ : M → ℝ), 0 < T →
    (∀ t ∈ Ioo 0 T, CanonicalKahlerPotential.IsKahler (g t) ∧
      canonicalFundamentalForm (g t) = A + t • χ + manifoldDdc J (f t) (f t).contMDiff) →
    (∀ (x : M) (u w : TangentSpace II x),
      Tendsto (fun t => (g t).inner x u w) (𝓝[<] T) (𝓝 (h.inner x u w))) →
    (∀ x : M, let q := chartAt E x
      ContDiffAt ℝ ∞ (φ ∘ q.symm) (q x) ∧
      Tendsto (fun t => iteratedFDeriv ℝ 2 (⇑(f t) ∘ q.symm) (q x))
        (𝓝[<] T) (𝓝 (iteratedFDeriv ℝ 2 (φ ∘ q.symm) (q x)))) →
    ∃ hφ : ContMDiff II 𝓘(ℝ) ∞ φ,
      canonicalFundamentalForm h = A + T • χ + manifoldDdc J φ hφ

omit [T2Space M] [SigmaCompactSpace M] in
private theorem hessian_limit (T : ℝ) (f : ℝ → C^∞⟮II, M; ℝ⟯)
    (φ : M → ℝ) (hp : ContMDiff II 𝓘(ℝ) ∞ φ) (x : M)
    (hl : let q := chartAt E x
      Tendsto (fun t => iteratedFDeriv ℝ 2 (⇑(f t) ∘ q.symm) (q x))
        (𝓝[<] T) (𝓝 (iteratedFDeriv ℝ 2 (φ ∘ q.symm) (q x))))
    (u w : TangentSpace II x) :
    Tendsto (fun t => manifoldDdc J (f t) (f t).contMDiff x ![u, w])
      (𝓝[<] T) (𝓝 (manifoldDdc J φ hp x ![u, w])) := by
  let q := chartAt E x
  have he (a b : E) :
      Tendsto (fun t => fderiv ℝ (fderiv ℝ (⇑(f t) ∘ q.symm)) (q x) a b)
        (𝓝[<] T) (𝓝 (fderiv ℝ (fderiv ℝ (φ ∘ q.symm)) (q x) a b)) := by
    have h := hl.eval_const ![a, b]
    simpa only [iteratedFDeriv_two_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one] using h
  let uE : E := u
  let wE : E := w
  simp only [manifoldDdc_eq_modelDdc, modelDdc]
  exact ((he uE (Complex.I • wE)).sub (he wE (Complex.I • uE))).neg.div_const 2

omit [T2Space M] [SigmaCompactSpace M] in
/-- Pass to the limit on ordered pairs and recover the whole
smooth form by its intrinsic evaluation rule. -/
theorem native_disc_limit_form (h : SmoothRiemannianMetric II M) :
    nativeDiscLimitFormContract h := by
  intro hh T A χ g f φ ht hg hlim hφ
  have hp : ContMDiff II 𝓘(ℝ) ∞ φ := by
    intro x
    exact contMDiffAt_iff_source.mpr (hφ x).1.contMDiffAt.contMDiffWithinAt
  refine ⟨hp, (canonicalFundamentalForm_unique h hh.1 _ ?_).symm⟩
  intro x u w
  have ht' : Tendsto (fun t : ℝ => t) (𝓝[<] T) (𝓝 T) := nhdsWithin_le_nhds
  have ha : Tendsto (fun t => (A + t • χ) x ![u, w]) (𝓝[<] T)
      (𝓝 ((A + T • χ) x ![u, w])) :=
    tendsto_const_nhds.add (ht'.mul_const (χ x ![u, w]))
  have hd := hessian_limit T f φ hp x (hφ x).2 u w
  apply tendsto_nhds_unique_of_eventuallyEq (ha.add hd) (hlim x (J x u) w)
  filter_upwards [Ioo_mem_nhdsLT ht] with t htime
  change (A + t • χ + manifoldDdc J (f t) (f t).contMDiff) x ![u, w] = _
  rw [← (hg t htime).2, canonicalFundamentalForm_apply (g t) (hg t htime).1.1]

end DifferentialGeometry.PDE.RicciFlow
end
