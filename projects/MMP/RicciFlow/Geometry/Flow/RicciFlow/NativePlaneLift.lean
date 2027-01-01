/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeTransferProduct

/-! # Smooth plane tests on the two sampled coordinates -/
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

/-- One-dimensional derivative with Gaussian drift of variance two. -/
def nativePlaneDerivative (f : ℝ → ℝ) (x : ℝ) : ℝ := deriv f x - x / 2 * f x

/-- The action is on the physical manifold. Only the scalar test is separated. -/
def nativePlaneLiftContract (g : Met) : Prop :=
  ∀ (u v : Sc) (q w : ℝ), 0 < q → ∀ (f h : ℝ → ℝ),
    ContDiff ℝ ∞ f → ContDiff ℝ ∞ h →
    let X := fun x => (u x - w) / Real.sqrt q
    let Y := fun x => v x / Real.sqrt q
    ∃ W : Sc, (∀ x, W x = f (X x) * h (Y x)) ∧
      ∀ (V : Vec) (x : M), nativeScaledAction V (Real.sqrt q) W x =
        deriv f (X x) * h (Y x) * g.inner x (V x) (gradFun g u x) +
        f (X x) * deriv h (Y x) * g.inner x (V x) (gradFun g v x)

omit [T2Space M] [SigmaCompactSpace M] in
private lemma one_plane_coordinate (g : Met) (u : Sc) (q w : ℝ) (hq : 0 < q)
    (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f) :
    let X := fun x => (u x - w) / Real.sqrt q
    ∃ a : Sc, (∀ x, a x = f (X x)) ∧ ∀ (V : Vec) (x : M),
      nativeScaledAction V (Real.sqrt q) a x =
        deriv f (X x) * g.inner x (V x) (gradFun g u x) := by
  intro X
  let P := fun t : ℝ => (t - w) / Real.sqrt q
  have hp : ContDiff ℝ ∞ P := (contDiff_id.sub contDiff_const).div_const _
  let a : Sc := ⟨fun y => f (P (u y)), (hf.comp hp).contMDiff.comp u.contMDiff⟩
  refine ⟨a, fun _ => rfl, ?_⟩
  intro V x
  have h₁ : HasDerivAt P (1 / Real.sqrt q) (u x) :=
    ((hasDerivAt_id' (u x)).sub_const w).div_const _
  have h₂ := (hf.differentiable (by simp) (P (u x))).hasDerivAt.comp (u x) h₁
  have ht := gradFun_comp g h₂.differentiableAt (u.contMDiff.mdifferentiable (by simp) x)
  rw [h₂.deriv] at ht
  have hd : mvfderiv II a x (V x) = g.inner x (V x) (gradFun g a x) := by
    rw [inner_gradFun_right]
    rfl
  change gradFun g a x = (deriv f (X x) * (1 / Real.sqrt q)) • gradFun g u x at ht
  unfold nativeScaledAction
  rw [hd, ht, map_smul, smul_eq_mul]
  have h := Real.sqrt_pos.mpr hq
  field_simp

omit [T2Space M] [SigmaCompactSpace M] in
/-- The scaling in the vector action cancels the denominator in each
coordinate before the product rule is combined. -/
theorem native_plane_lift (g : Met) : nativePlaneLiftContract g := by
  intro u v q w hq f h hf hh X Y
  obtain ⟨a, ha, da⟩ := one_plane_coordinate g u q w hq f hf
  obtain ⟨b, hb, db⟩ := one_plane_coordinate g v q 0 hq h hh
  simp only [sub_zero] at hb db
  let W : Sc := ⟨fun x => a x * b x, a.contMDiff.mul b.contMDiff⟩
  refine ⟨W, fun x => congrArg₂ (· * ·) (ha x) (hb x), ?_⟩
  intro V x
  have hp : mvfderiv II W x (V x) =
      mvfderiv II a x (V x) * b x + a x * mvfderiv II b x (V x) :=
    tangentSectionAction_mul V a.contMDiff b.contMDiff x
  calc
    _ = nativeScaledAction V (Real.sqrt q) a x * b x +
        a x * nativeScaledAction V (Real.sqrt q) b x := by
          unfold nativeScaledAction
          rw [hp]
          ring
    _ = _ := by
      rw [da, db, ha, hb]
      unfold X Y
      ring

end DifferentialGeometry.PDE.RicciFlow
end
