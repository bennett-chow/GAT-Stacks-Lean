/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeFluxRemainder
import OriginalJointFluxSources

/-! # Pointwise estimate after the four compact transfers -/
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

/-- The scalar square is needed only where the cutoff and profile contribute.
The loss H is multiplied by the weight itself, separately from the error constant. -/
def nativeTransferEstimateContract (g : Met) : Prop :=
  ∀ (ρ : Sc) (V J : Vec) (q b : ℝ) (χ θ τ W P R Y U z : Sc) (Q Z : M → ℝ)
      (x : M) (M₀ E₀ F H : ℝ),
    let T := fun (v : Vec) => nativeScaledAction v (Real.sqrt q)
    let D := fun (v : Vec) => nativeScaledFlux g ρ v (Real.sqrt q)
    let A := fun (v : Vec) (f : M → ℝ) => mvfderiv II f x (LeviCivita g v x (v x))
    let L := fun y => Real.log (ρ y)
    let S := nativeSolitonDefect g ρ q x (V x) (V x)
    let c := ricciBilinear g x (V x) (V x)
    let m := g.inner x (V x) (V x)
    let p := D V W x
    let r := D J W x
    let h := fun (v : Vec) => hessFun g τ x (v x) (v x)
    let G := nativeDistanceFlux g ρ V q χ θ W Y U x - b * nativeRicciFlux g ρ V q χ θ W z x +
      (nativeHessianFlux g ρ V q χ τ W P Q x + nativeHessianFlux g ρ J q χ τ W R Z x) / 4
    1 ≤ M₀ → 0 ≤ E₀ → 1 ≤ F → E₀ ≤ F →
    0 ≤ χ x → |χ x| ≤ 1 → |θ x| ≤ 1 → 0 ≤ W x → |W x| ≤ M₀ → |b| ≤ 1 →
    |P x| ≤ M₀ → |R x| ≤ M₀ → |τ x| ≤ M₀ →
    |T V χ x| ≤ E₀ → |T J χ x| ≤ E₀ →
    |T V θ x| ≤ F → |T V τ x| ≤ F → |T J τ x| ≤ F →
    |z x| ≤ M₀ * E₀ → |q * (S - A V L)| ≤ 2 * E₀ * F →
    |q * A V τ| ≤ E₀ * F → |q * A J τ| ≤ E₀ * F →
    |p - P x| ≤ M₀ * E₀ → |r - R x| ≤ M₀ * E₀ →
    |D V P x - Q x| ≤ M₀ * E₀ → |D J R x - Z x| ≤ M₀ * E₀ →
    D V (fun y => θ y * W y) x = T V θ x * W x + θ x * p →
    (χ x = 0 ∧ T V χ x = 0 ∨ W x = 0 ∧ p = 0 ∧ P x = 0 ∨
      |U x| ≤ M₀ ∧ θ x * (mvfderiv II Y x (V x) - m) + U x * T V θ x ≤
        H - θ x * (b * q * c) - q * (h V + h J) / 4) →
    G ≤ χ x * W x * H + χ x * θ x * U x * P x - χ x * τ x * (Q x + Z x) / 4 +
      11 * (M₀ ^ 2 * E₀ * F)

private lemma flux_size {M E F p P : ℝ} (hm : 1 ≤ M) (hf : 1 ≤ F) (he : E ≤ F)
    (hp : |p - P| ≤ M * E) (hP : |P| ≤ M) : |p| ≤ 2 * M * F := by
  have hm' := zero_le_one.trans hm
  have hh := abs_add_le (p - P) P
  rw [sub_add_cancel] at hh
  linarith only [hh, hP, hp, mul_le_mul_of_nonneg_left he hm',
    mul_le_mul_of_nonneg_left hf hm']

private lemma flux_total {B G I J a d e f b : ℝ}
    (hB : 0 ≤ B) (hb : |b| ≤ 1) (hI : I ≤ J)
    (ha : |a| ≤ 2 * B) (hd : |d| ≤ 6 * B) (he : |e| ≤ 5 * B) (hf : |f| ≤ 5 * B)
    (hg : G = I + a - b * d + (e + f) / 4) : G ≤ J + 11 * B := by
  have hbd : |b * d| ≤ 6 * B := by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg d) hb).trans hd
  linarith only [hB, hI, hg, (abs_le.mp ha).2, (abs_le.mp hbd).1, (abs_le.mp he).2,
    (abs_le.mp hf).2]

omit [SigmaCompactSpace M] in
/-- Keep the weight on the loss separate from the size of the derivative
bounds. The comparison is local to the intersection of the supports. -/
theorem native_transfer_estimate (g : Met) : nativeTransferEstimateContract g := by
  intro ρ V J q b χ θ τ W P R Y U z Q Z x M₀ E₀ F H T D A L S c m p r h G
    hm he hf hef hc hc' ht hw hw' hb hP hR hτ hd hd' hθ hv hj hz hs ha ha'
    hp hr hQ hZ hprod hactive
  obtain ⟨h₁, h₂, h₃⟩ := native_flux_remainder M₀ E₀ F hm he hf hef
  have hU : χ x = 0 ∧ T V χ x = 0 ∨ W x = 0 ∧ p - P x = 0 ∨ |U x| ≤ M₀ := by
    rcases hactive with h0 | ⟨h0, h1, h2⟩ | h0
    · exact Or.inl h0
    · exact Or.inr (Or.inl ⟨h0, by rw [h1, h2, sub_self]⟩)
    · exact Or.inr (Or.inr h0.1)
  let I := θ x * (mvfderiv II Y x (V x) - m) + U x * T V θ x +
    θ x * (b * q * c) + q * (h V + h J) / 4
  have hi : χ x * W x * I ≤ χ x * W x * H := by
    rcases hactive with h0 | h0 | h0
    · rw [h0.1, zero_mul, zero_mul, zero_mul]
    · rw [h0.1, mul_zero, zero_mul, zero_mul]
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg hc hw)
    unfold I
    linarith only [h0.2]
  have hd₁ := h₁ _ _ _ _ _ _ hc' ht hw' hp hd hU
  have hd₂ := h₂ _ _ _ _ _ _ _ _ hc' ht hw' hz hs hθ (flux_size hm hf hef hp hP) hd
  have hd₃ := h₃ _ _ _ _ _ _ _ _ _ hc' hw' hτ hP ha hv hp hQ hd
  have hd₄ := h₃ _ _ _ _ _ _ _ _ _ hc' hw' hτ hR ha' hj hr hZ hd'
  refine flux_total (by positivity) hb
    (sub_le_sub (add_le_add hi le_rfl) le_rfl) hd₁ hd₂ hd₃ hd₄ ?_
  unfold G nativeDistanceFlux nativeRicciFlux nativeHessianFlux
  dsimp only
  change nativeScaledFlux g ρ V (Real.sqrt q) (fun y => θ y * W y) x = _ at hprod
  rw [hprod]
  unfold I p r m c S L h A T D
  ring

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_transfer_estimate))

end DifferentialGeometry.PDE.RicciFlow
end
