/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeScoreGreen

/-! # The centered coordinate and the parallel rotation -/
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

/-- The smooth canonical rotation on the same tangent bundle. -/
def nativeQuarterTurn (V : Vec) : Vec :=
  ⟨fun x => canonicalRealTangentJ x (V x),
    fun x => CanonicalKahler.canonicalJ_apply_contMDiffAt V x (V.contMDiff x)⟩

/-- Center in the physical scale and rotate before taking covariant
derivatives. Recover the energy inequality for the unscaled input. -/
def nativeScorePairContract (g : Met) : Prop :=
  CanonicalKahler.Hermitian g →
  DifferentialForm.exteriorDerivative (canonicalFundamentalForm g) = 0 →
  ∀ (V : Vec),
    let H := nativeQuarterTurn V
    (∀ x, g.inner x (H x) (H x) = g.inner x (V x) (V x) ∧
      g.inner x (V x) (H x) = 0) ∧
    (∀ x, ∀ u : TangentSpace II x,
      LeviCivita g H x u = canonicalRealTangentJ x (LeviCivita g V x u)) ∧
    frobeniusSqGradVector g H = frobeniusSqGradVector g V ∧
    ∀ (ν : Measure M) (q w : ℝ) (u : Sc), 0 < q →
      let X := fun x => (u x - w) / Real.sqrt q
      Integrable (fun x => X x ^ 2) ν →
      (∫ x, X x ^ 2 ∂ν) ≤ 2 * (∫ x, normGradSqFun g u x ∂ν) →
      ∃ f : Sc, (∀ x, f x = u x - w) ∧ gradG g f = gradG g u ∧
        Integrable (fun x => f x ^ 2) ν ∧
        (∫ x, f x ^ 2 ∂ν) ≤ 2 * q * (∫ x, normGradSqFun g f x ∂ν)

omit [SigmaCompactSpace M] in
/-- Kähler parallelism preserves the full covariant energy. Centering
changes neither the smooth gradient nor its norm. -/
theorem native_score_pair (g : Met) : nativeScorePairContract g := by
  intro hg hc V H
  have hd (x : M) (u : TangentSpace II x) :
      LeviCivita g H x u = canonicalRealTangentJ x (LeviCivita g V x u) :=
    CanonicalKahler.localParallel_of_closed g hg hc V x (V.contMDiff x) u
  refine ⟨?_, hd, ?_, ?_⟩
  · intro x
    refine ⟨hg x (V x) (V x), ?_⟩
    have hh := hg x (V x) (canonicalRealTangentJ x (V x))
    rw [canonicalRealTangentJ_sq, map_neg, g.symm x _ (V x)] at hh
    change g.inner x (V x) (canonicalRealTangentJ x (V x)) = 0
    linarith only [hh]
  · funext x
    apply Finset.sum_congr rfl
    intro i _
    rw [hd, hg]
  intro ν q w u hq X hi hp
  let f : Sc := ⟨fun x => u x - w, u.contMDiff.sub contMDiff_const⟩
  have hd' (x : M) : gradFun g f x = gradFun g u x := by
    have hh := (hasDerivAt_id' (u x)).sub_const w
    have ht := gradFun_comp g hh.differentiableAt (u.contMDiff.mdifferentiable (by simp) x)
    rw [hh.deriv, one_smul] at ht
    exact ht
  have he : (fun x => f x ^ 2) = fun x => q * X x ^ 2 := by
    funext x
    change (u x - w) ^ 2 = q * ((u x - w) / Real.sqrt q) ^ 2
    rw [div_pow, Real.sq_sqrt hq.le, mul_div_cancel₀ _ hq.ne']
  refine ⟨f, fun _ => rfl, ContMDiffSection.ext hd', ?_, ?_⟩
  · rw [he]
    exact hi.const_mul q
  have hG : normGradSqFun g f = normGradSqFun g u := by
    funext x
    rw [normGradSqFun_def, hd', normGradSqFun_def]
  rw [he, integral_const_mul, hG, mul_comm 2 q, mul_assoc]
  exact mul_le_mul_of_nonneg_left hp hq.le

end DifferentialGeometry.PDE.RicciFlow
end
