/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeSignedTransfer
import OriginalPlaneBoundsSources

/-! # Integrate the actual signed distance comparison -/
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

/-- The physical square is needed only on the active part of one compact.
The majorant may use all clocks and rows, but is integrated at the actual base pole. -/
def nativeIntegratedProfileContract : Prop :=
  ∀ (f h : ℝ → ℝ), ContDiff ℝ ∞ f → ContDiff ℝ ∞ h →
    HasCompactSupport f → HasCompactSupport h → (∀ x, 0 ≤ f x) → (∀ y, 0 ≤ h y) →
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (g : Met), CanonicalKahler.Hermitian g →
    DifferentialForm.exteriorDerivative (ComplexManifold.canonicalFundamentalForm g) = 0 →
    let μ := riemannianVolumeMeasure II M g
    ∀ (ρ : Sc) (k : Lp ℝ 2 μ), (∀ x, 0 < ρ x) → ⇑ρ =ᵐ[μ] k →
    let ν := nativeRowMeasure μ k
    IsProbabilityMeasure ν →
    ∀ (u v : Sc) (q w : ℝ), 0 < q → (∀ x, normGradSqFun g u x ≤ 1) →
    ∀ (Y χ θ τ : Sc) (d b A loss δ : ℝ) (J : M → ℝ),
      let X := fun x => (u x - w) / Real.sqrt q
      let Z := fun x => v x / Real.sqrt q
      let V := gradG g u
      let H := nativeQuarterTurn V
      let D := nativePlaneDerivative
      let U := fun x => Y x / Real.sqrt q - X x - d
      let e := fun x => Real.sqrt (nativeProfileEnergy g ρ u v q w x + q * normGradSqFun g χ x)
      let F := fun x => Real.sqrt (1 + e x ^ 2 +
        q * normGradSqFun g (fun y => Real.log (ρ y)) x +
        q * normGradSqFun g θ x + q * normGradSqFun g τ x)
      C ≤ A → Real.sqrt (2 * ((Module.finrank ℝ E : ℝ) + 1)) ≤ A → 0 ≤ loss → |b| ≤ 1 →
      HasCompactSupport χ → (∀ x, χ x ∈ Icc 0 1) →
      (∀ x ∉ tsupport (χ : M → ℝ), χ x = 0 ∧ mvfderiv II χ x = 0) →
      (∀ x, |θ x| ≤ 1) → (∀ x, |τ x| ≤ A) →
      Integrable (fun x => e x * F x) ν → (∫ x, e x * F x ∂ν) ≤ δ →
      (∀ x ∈ tsupport (χ : M → ℝ), f (X x) * h (Z x) ≠ 0 →
        let m := g.inner x (V x) (V x)
        |U x| ≤ A ∧
        θ x * (mvfderiv II Y x (V x) - m) + U x * nativeScaledAction V (Real.sqrt q) θ x ≤
          (1 - m) / 2 + loss - θ x * (b * q * ricciBilinear g x (V x) (V x)) -
            q * (hessFun g τ x (V x) (V x) + hessFun g τ x (H x) (H x)) / 4) →
      Integrable J ν →
      (∀ᵐ x ∂ν, χ x * θ x * U x * (D f (X x) * h (Z x)) -
        χ x * τ x * (D (D f) (X x) * h (Z x) + f (X x) * D (D h) (Z x)) / 4 ≤ J x) →
      0 ≤ C * loss + (∫ x, J x ∂ν) + 12 * A ^ 2 * δ

/-- The compact identity is applied once. Its integrable flux has mean
zero even though the individual uncut Hessians need no global bound. -/
theorem native_integrated_profile : nativeIntegratedProfileContract (E := E) (M := M) := by
  intro f h hf hh hfc hhc hf0 hh0
  obtain ⟨C, hC, hprof⟩ := native_profile_fluxes (E := E) (M := M) f h hf hh hfc hhc hf0 hh0
  refine ⟨C, hC, ?_⟩
  intro g hg hc μ ρ k hρ hk ν hν u v q w hq hu Y χ θ τ d b A loss δ J
    X Z V H D U e F hA hdim hl hb hχ hχ' hχ0 hθ hτ hi hd hsq hj hm
  obtain ⟨W, P, R, hW⟩ := hprof g hg hc ρ u v q w hq hu
  obtain ⟨z, hz, ht⟩ := native_joint_transfer g ρ k hρ hk u q w hq hu
  obtain ⟨U', hU, ht'⟩ := ht Y d
  let Q := fun x => D (D f) (X x) * h (Z x)
  let S := fun x => f (X x) * D (D h) (Z x)
  obtain ⟨hprod, hiG, hG⟩ := ht' χ θ τ W P R Q S b hχ
  refine native_signed_transfer ν hν _ J e F C A loss δ hC hA hl hiG hG hj hi hd ?_
  filter_upwards [hm] with x hx
  let m := g.inner x (V x) (V x)
  let B := (1 - m) / 2 + loss
  obtain ⟨hw, hp, hr, hw0, hw', hp', hr', hzero, herr⟩ := hW x
  obtain ⟨hwv, hwh, hpv, hrh⟩ := herr χ
  obtain ⟨he, hF, hef, hdef, _, _, _, _, hcV, hcH, hθV, hτV, hτH, ha, ha', hS, hz'⟩ :=
    (native_physical_factors g hg hc ρ u v q w hq x (hu x)).2 χ θ τ
  have hχx := hχ' x
  have hχa : |χ x| ≤ 1 := (abs_of_nonneg hχx.1).trans_le hχx.2
  have hwa : χ x * W x ≤ C := (mul_le_of_le_one_left hw0 hχx.2).trans
    ((le_abs_self _).trans hw')
  have hzx : |z x| ≤ A * e x :=
    (hz' (z x) (hz x)).trans (mul_le_mul_of_nonneg_right hdim he)
  have hca : C * e x ≤ A * e x := mul_le_mul_of_nonneg_right hA he
  refine ⟨he, hF, χ x * W x, m, χ x * θ x * U' x * P x, χ x * τ x * (Q x + S x) / 4,
    mul_nonneg hχx.1 hw0, hwa, hdef, ?_, ?_⟩
  · rw [hp, hU]
    exact hx
  refine native_transfer_estimate g ρ V H q b χ θ τ W P R Y U' z Q S x A (e x) (F x) B
    (hC.trans hA) he hF hef hχx.1 hχa (hθ x) hw0 (hw'.trans hA) hb
    (hp'.trans hA) (hr'.trans hA) (hτ x) hcV hcH hθV hτV hτH hzx hS ha ha'
    (hwv.trans hca) (hwh.trans hca) (hpv.trans hca) (hrh.trans hca) (hprod x) ?_
  by_cases hmem : x ∈ tsupport (χ : M → ℝ)
  · right
    by_cases htest : W x = 0
    · exact Or.inl ⟨htest, hzero htest⟩
    right
    rw [hU]
    exact hsq x hmem (fun h0 => htest (hw.trans h0))
  left
  obtain ⟨h0, hd0⟩ := hχ0 x hmem
  refine ⟨h0, ?_⟩
  change Real.sqrt q * mvfderiv II χ x (V x) = 0
  rw [hd0]
  exact mul_zero _

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_integrated_profile))

end DifferentialGeometry.PDE.RicciFlow
end
