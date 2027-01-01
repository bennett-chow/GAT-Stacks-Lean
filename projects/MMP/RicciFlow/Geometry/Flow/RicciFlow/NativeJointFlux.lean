/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeRicciTransfer

/-! # A common cutoff for the spatial transfers -/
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

/-- Hessian transfer integrand with model terms P and Q. -/
def nativeHessianFlux (g : Met) (ρ : Sc) (V : Vec) (q : ℝ)
    (χ τ W P : Sc) (Q : M → ℝ) (x : M) : ℝ :=
  let T := nativeScaledAction V (Real.sqrt q)
  let D := nativeScaledFlux g ρ V (Real.sqrt q)
  let A := mvfderiv II τ x (LeviCivita g V x (V x))
  χ x * (q * W x * hessFun g τ x (V x) (V x) - τ x * Q x +
    q * W x * A + T τ x * (D W x - P x) - τ x * (D P x - Q x)) +
    T χ x * (T τ x * W x - τ x * P x)

/-- Ricci transfer integrand with weight θW and centered drift z. -/
def nativeRicciFlux (g : Met) (ρ : Sc) (V : Vec) (q : ℝ) (χ θ W z : Sc) (x : M) : ℝ :=
  let T := nativeScaledAction V (Real.sqrt q)
  let D := nativeScaledFlux g ρ V (Real.sqrt q)
  let S := nativeSolitonDefect g ρ q
  let C := mvfderiv II (fun y => Real.log (ρ y)) x (LeviCivita g V x (V x))
  χ x * (q * (θ x * W x) * (S x (V x) (V x) - ricciBilinear g x (V x) (V x) - C) +
    z x * D (fun y => θ y * W y) x) + T χ x * z x * (θ x * W x)

/-- Distance transfer with an unscaled smooth approximation Y and
the shifted and normalized scalar difference U. -/
def nativeDistanceFlux (g : Met) (ρ : Sc) (V : Vec) (q : ℝ) (χ θ W Y U : Sc) (x : M) : ℝ :=
  let T := nativeScaledAction V (Real.sqrt q)
  let D := nativeScaledFlux g ρ V (Real.sqrt q)
  χ x * (W x * (θ x * (mvfderiv II Y x (V x) - g.inner x (V x) (V x)) + U x * T θ x) +
    θ x * U x * D W x) + T χ x * U x * (θ x * W x)

/-- Any smooth test Y admits the exact centered difference. The same
test works for all smooth weights, profiles and compact cutoffs. -/
def nativeJointFluxContract (g : Met) : Prop :=
  let μ := riemannianVolumeMeasure II M g
  ∀ (ρ : Sc) (k : Lp ℝ 2 μ), (∀ x, 0 < ρ x) → ⇑ρ =ᵐ[μ] k →
  let ν := nativeRowMeasure μ k
  ∀ (u Y : Sc) (q w d : ℝ), 0 < q →
    let V := gradG g u
    let T := nativeScaledAction V (Real.sqrt q)
    let D := nativeScaledFlux g ρ V (Real.sqrt q)
    ∃ U : Sc, (∀ x, U x = Y x / Real.sqrt q - (u x - w) / Real.sqrt q - d) ∧
      ∀ (χ θ W : Sc), HasCompactSupport χ →
        let F := nativeDistanceFlux g ρ V q χ θ W Y U
        (∀ x, D (fun y => θ y * W y) x = T θ x * W x + θ x * D W x) ∧
        Integrable F ν ∧ (∫ x, F x ∂ν) = 0

omit [T2Space M] [SigmaCompactSpace M] in
private lemma scaled_product (g : Met) (ρ : Sc) (V : Vec) (h : ℝ) (θ W : Sc) (x : M) :
    let T := nativeScaledAction V h
    let D := nativeScaledFlux g ρ V h
    D (fun y => θ y * W y) x = T θ x * W x + θ x * D W x := by
  intro T D
  have he : mvfderiv II (fun y => θ y * W y) x (V x) =
      mvfderiv II θ x (V x) * W x + θ x * mvfderiv II W x (V x) :=
    tangentSectionAction_mul V θ.contMDiff W.contMDiff x
  unfold T D nativeScaledFlux nativeScaledAction
  rw [he]
  ring

omit [T2Space M] [SigmaCompactSpace M] in
private lemma centered_test (g : Met) (u Y : Sc) (q w d : ℝ) (hq : 0 < q) :
    let V := gradG g u
    let T := nativeScaledAction V (Real.sqrt q)
    ∃ U : Sc, (∀ x, U x = Y x / Real.sqrt q - (u x - w) / Real.sqrt q - d) ∧
      ∀ x, T U x = mvfderiv II Y x (V x) - g.inner x (V x) (V x) := by
  intro V T
  let f := (⇑Y) - (⇑u)
  let h := Real.sqrt q
  let a := fun x => h⁻¹ * f x
  let c := fun _ : M => d - w / h
  have hf : ContMDiff II 𝓘(ℝ, ℝ) ∞ f := Y.contMDiff.sub u.contMDiff
  have ha : ContMDiff II 𝓘(ℝ, ℝ) ∞ a := contMDiff_const.mul hf
  refine ⟨⟨a - c, ha.sub contMDiff_const⟩, ?_, ?_⟩
  · intro x
    change h⁻¹ * (Y x - u x) - (d - w / h) = Y x / h - (u x - w) / h - d
    ring
  intro x
  change h * mvfderiv II (a - c) x (V x) = _
  unfold c
  rw [mvfderiv_sub (ha.mdifferentiable (by simp) x) mdifferentiableAt_const,
    mvfderiv_const, sub_zero]
  unfold a
  rw [mvfderiv_const_mul II _ (hf.mdifferentiable (by simp) x)]
  change h * (h⁻¹ * mvfderiv II f x (V x)) = _
  rw [mul_inv_cancel_left₀ (Real.sqrt_pos.mpr hq).ne']
  unfold f
  rw [mvfderiv_sub (Y.contMDiff.mdifferentiable (by simp) x)
    (u.contMDiff.mdifferentiable (by simp) x), sub_apply]
  change _ = _ - g.inner x (V x) (gradFun g u x)
  rw [inner_gradFun_right]
  rfl

/-- The compact test uses the same centered scalar difference as the
endpoint calculation. The differentiated constant shift disappears. -/
theorem native_joint_flux (g : Met) : nativeJointFluxContract g := by
  unfold nativeJointFluxContract
  intro μ ρ k hp he ν u Y q w d hq V T D
  obtain ⟨U, hu, hv⟩ := centered_test g u Y q w d hq
  refine ⟨U, hu, ?_⟩
  intro χ θ W hc F
  let ψ : Sc := ⟨fun y => θ y * W y, θ.contMDiff.mul W.contMDiff⟩
  let f := fun x => χ x * (T U x * ψ x + U x * D ψ x) + T χ x * U x * ψ x
  have hf : Integrable f ν ∧ (∫ x, f x ∂ν) = 0 :=
    native_compact_flux g ρ k hp he V (Real.sqrt q) χ U ψ hc
  have hd (x) : D ψ x = T θ x * W x + θ x * D W x :=
    scaled_product g ρ V (Real.sqrt q) θ W x
  refine ⟨hd, ?_⟩
  have hid : f = F := by
    funext x
    have ht : T U x = mvfderiv II Y x (V x) - g.inner x (V x) (V x) := hv x
    unfold f
    rw [ht, hd, show ψ x = θ x * W x from rfl]
    change _ = χ x * (W x * (θ x * (mvfderiv II Y x (V x) - g.inner x (V x) (V x)) +
      U x * T θ x) + θ x * U x * D W x) + T χ x * U x * (θ x * W x)
    ring
  rw [← hid]
  exact hf

end DifferentialGeometry.PDE.RicciFlow
end
