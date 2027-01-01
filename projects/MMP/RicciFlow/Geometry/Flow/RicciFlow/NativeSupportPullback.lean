/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeSupportGain
import RicciFlow.Analysis.Complex.SchwarzPotentialRealization

/-! # Volume transfer for the auxiliary class -/
noncomputable section
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.VectorField
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Analysis.Sobolev DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Geometry.Riemannian
open scoped BoundedContinuousFunction ENNReal Manifold ContDiff Topology InnerProductSpace NNReal
namespace DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.ComplexDifferential.KahlerDirichletHessian
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
private local instance : IsManifold 𝓘(ℝ, E) ∞ M := ComplexManifold.realIsManifold

open FCapacityCanonicalApproximation
local notation "II" => 𝓘(ℝ, E)
local notation "Sc" => C^∞⟮II, M; ℝ⟯
variable {U : Type*} [TopologicalSpace U] [ChartedSpace E U] [IsManifold 𝓘(ℂ, E) ∞ U]
private local instance : IsManifold 𝓘(ℝ, E) ∞ U := ComplexManifold.realIsManifold

/-- Pull the compact comparison form and reference form back by the
same map. No choice of basis in a chart occurs in the statement. -/
def nativeSupportPullbackContract (θ h : DifferentialForm II M 2)
    (g : SmoothRiemannianMetric II U) (j : U → M) : Prop :=
  ∀ hj : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ j,
  (∀ x, Function.Injective (mfderiv II II j x)) → IsReal11 h → (∀ x, PosAt h x) →
  let J := ComplexManifold.canonicalRealTangentJ (E := E) (M := M)
  let J' := ComplexManifold.canonicalRealTangentJ (E := E) (M := U)
  let α := ComplexManifold.canonicalFundamentalForm g
  let P := fun a : DifferentialForm II M 2 =>
    DifferentialForm.pullback j (SchwarzPotential.contMDiff_real_of_complex hj) a
  let η := P h
  IsReal11 η ∧ (∀ x, PosAt η x) ∧
  ∀ φ : C^∞⟮II, U; ℝ⟯, α = P θ + manifoldDdc J' φ φ.contMDiff →
  ∀ (ε c : ℝ) (v : Sc) (Y : C^∞⟮II, U; ℝ⟯), (∀ y, Y y = c + φ y - v (j y)) →
    let Ω := θ + ε • h + manifoldDdc J v v.contMDiff
    let β := α + ε • η - manifoldDdc J' Y Y.contMDiff
    β = P Ω ∧ ∀ x, PosAt Ω (j x) →
      PosAt β x ∧ volumeRatio β η x = volumeRatio Ω h (j x)

open ComplexManifold SchwarzPotential
local notation "JJ" => canonicalRealTangentJ (E := E) (M := M)
local notation "JU" => canonicalRealTangentJ (E := E) (M := U)

variable {j : U → M}

omit [FiniteDimensional ℂ E] in
private lemma support_pull_eval (hj : ContMDiff II II ∞ j) (h : DifferentialForm II M 2)
    (x : U) (v w : TangentSpace II x) :
    DifferentialForm.pullback j hj h x ![v, w] =
      h (j x) ![mfderiv II II j x v, mfderiv II II j x w] := by
  simp only [DifferentialForm.pullback_apply,
    ContinuousAlternatingMap.compContinuousLinearMap_apply]
  congr 1
  funext i
  fin_cases i <;> rfl

omit [FiniteDimensional ℂ E] in
private lemma support_pull_pos (hj : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ j)
    {x : U} (hi : Function.Injective (mfderiv II II j x))
    {h : DifferentialForm II M 2} (hp : PosAt h (j x)) :
    PosAt (DifferentialForm.pullback j (contMDiff_real_of_complex hj) h) x := by
  intro v hv
  rw [support_pull_eval, canonicalRealTangentJ_mfderiv (hj.mdifferentiable (by simp) x)]
  exact hp _ (fun he => hv (hi (he.trans (map_zero _).symm)))

private lemma support_pull_ratio (hj : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ j)
    (x : U) (hi : Function.Injective (mfderiv II II j x))
    (a h : DifferentialForm II M 2) :
    let P := fun b : DifferentialForm II M 2 =>
      DifferentialForm.pullback j (contMDiff_real_of_complex hj) b
    volumeRatio (P a) (P h) x = volumeRatio a h (j x) := by
  intro P
  let D : E →ₗ[ℝ] E := (mfderiv II II j x).toLinearMap
  let e : E ≃ₗ[ℝ] E :=
    LinearEquiv.ofBijective D ⟨hi, (LinearMap.injective_iff_surjective (f := D)).mp hi⟩
  let b : Module.Basis (Fin (Module.finrank ℝ E)) ℝ (TangentSpace II (j x)) :=
    (Module.finBasis ℝ E).map e
  have hG (ω₁ : DifferentialForm II M 2) : twistedGram (P ω₁) x =
      Matrix.of fun i k => ω₁ (j x) ![b i, JJ (j x) (b k)] := by
    ext i k
    dsimp only [twistedGram, Matrix.of_apply, P]
    refine (support_pull_eval (contMDiff_real_of_complex hj) ω₁ x
      (Module.finBasis ℝ E i) (JU x (Module.finBasis ℝ E k))).trans ?_
    exact congrArg (fun w : TangentSpace II (j x) => ω₁ (j x) ![b i, w])
      (canonicalRealTangentJ_mfderiv (hj.mdifferentiable (by simp) x) (Module.finBasis ℝ E k))
  rw [volume_ratio_basis E M a h (j x) b, volumeRatio, hG, hG]

private lemma support_pull_ddc (hj : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ j)
    (c : ℝ) (φ Y : C^∞⟮II, U; ℝ⟯) (v : Sc)
    (he : ∀ y, Y y = c + φ y - v (j y)) :
    manifoldDdc JU Y Y.contMDiff + DifferentialForm.pullback j (contMDiff_real_of_complex hj)
      (manifoldDdc JJ v v.contMDiff) = manifoldDdc JU φ φ.contMDiff := by
  have hr := contMDiff_real_of_complex hj
  have hv := v.contMDiff.comp hr
  have hY : (Y : U → ℝ) + v ∘ j = (fun _ : U => c) + (φ : U → ℝ) := by
    funext y
    simp only [Pi.add_apply, Function.comp_apply, he, sub_add_cancel]
  rw [pullback_manifoldDdc JU JJ hr
    (fun x => canonicalRealTangentJ_mfderiv (hj.mdifferentiable (by simp) x)) v.contMDiff,
    ← manifoldDdc_add JU Y.contMDiff hv (Y.contMDiff.add hv)]
  have hf : ContMDiff II 𝓘(ℝ, ℝ) ∞ ((fun _ : U => c) + (φ : U → ℝ)) :=
    contMDiff_const.add φ.contMDiff
  exact (congrArg (fun f : C^∞⟮II, U; ℝ⟯ => manifoldDdc JU f f.contMDiff)
    (show (⟨_, Y.contMDiff.add hv⟩ : C^∞⟮II, U; ℝ⟯) = ⟨_, hf⟩ from
      ContMDiffMap.ext (congrFun hY))).trans (by
        change manifoldDdc JU _ hf = _
        rw [manifoldDdc_add JU contMDiff_const φ.contMDiff hf, manifoldDdc_const, zero_add])

/-- The same differential carries both determinants. The constant in Y
drops out before comparing the two positive forms. -/
theorem native_support_pullback (θ h : DifferentialForm II M 2)
    (g : SmoothRiemannianMetric II U) (j : U → M) :
    nativeSupportPullbackContract θ h g j := by
  intro hj hi hh hp J J' α P η
  refine ⟨?_, fun x => support_pull_pos hj (hi x) (hp _), ?_⟩
  · intro x v w
    dsimp only [η, P]
    rw [support_pull_eval, support_pull_eval,
      canonicalRealTangentJ_mfderiv (hj.mdifferentiable (by simp) x),
      canonicalRealTangentJ_mfderiv (hj.mdifferentiable (by simp) x), hh]
  intro φ hα ε c v Y hY Ω β
  have heq : β = P Ω := by
    dsimp only [β, η, Ω]
    rw [hα]
    dsimp only [P]
    rw [DifferentialForm.pullback_add, DifferentialForm.pullback_add,
      DifferentialForm.pullback_smul, ← support_pull_ddc hj c φ Y v hY]
    abel
  refine ⟨heq, ?_⟩
  intro x hx
  rw [heq]
  exact ⟨support_pull_pos hj (hi x) hx, support_pull_ratio hj x (hi x) Ω h⟩

end DifferentialGeometry.PDE.RicciFlow
end
