/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Codex-assisted transport of closedness and the affine time coefficient.
-/
import ResolutionPositive
import AffineKahler


noncomputable section

open Bundle Manifold ComplexManifold ComplexManifold.PotentialCurrent Set MeasureTheory
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.DifferentialForm DifferentialGeometry.PDE.RicciFlow
open scoped Manifold ContDiff Topology

namespace MMPCheck

attribute [local instance] ComplexManifold.realIsManifold

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    {S V : Type} [TopologicalSpace S] [TopologicalSpace V]
    [ChartedSpace E S] [ChartedSpace E V]
    [IsManifold 𝓘(ℂ, E) ∞ S] [IsManifold 𝓘(ℂ, E) ∞ V]

local notation "II" => 𝓘(ℝ, E)
local notation "IC" => 𝓘(ℂ, E)

open DifferentialGeometry.Integral.Measure
variable [T2Space V] [SigmaCompactSpace V]

private local instance : MeasurableSpace S := borel S
private local instance : BorelSpace S := ⟨rfl⟩
private local instance : MeasurableSpace V := borel V
private local instance : BorelSpace V := ⟨rfl⟩

omit [FiniteDimensional ℂ E] in
/-- With real Ricci flow time the slope of the affine form is minus
twice the Ricci form of the prescribed measure. -/
theorem slope_factor (χ : Form E S 2) (t : ℝ) :
    t • χ = -((2 * t) • ((-(1 / 2 : ℝ)) • χ)) := by
  rw [smul_smul, ← neg_smul, show -(2 * t * -(1 / 2 : ℝ)) = t by ring]

set_option maxHeartbeats 750000 in
-- The tensor pullback is compared with the exterior derivative in real charts.
/-- A solution on a regular model and its metric transport give the
closed form and the precise time coefficient on the resolution open. -/
theorem resolution_kahler (k : S → V) (hk : ContMDiff IC IC ∞ k)
    {L : ℝ} {A χ : Form E V 2} {μ : Measure V}
    {φ : ℝ → C^∞⟮II, V; ℝ⟯} {h : ℝ → SmoothRiemannianMetric II V}
    {g : ℝ → SmoothRiemannianMetric II S} (sol : PositiveSolution L A χ μ φ h)
    (hK : ∀ t ∈ Ioo 0 L, CanonicalKahlerPotential.IsKahler (h t))
    (hm : nativeDiscPointTransport k h g) :
    let ck := SchwarzPotential.contMDiff_real_of_complex hk
    let ρ := (-(1 / 2 : ℝ)) • pullback k ck χ
    let F : ℝ → C^∞⟮II, S; ℝ⟯ := fun t => (⟨φ t ∘ k, (φ t).contMDiff.comp ck⟩ : C^∞⟮II, S; ℝ⟯)
    ∀ t ∈ Ioo 0 L, CanonicalKahlerPotential.IsKahler (g t) ∧
      canonicalFundamentalForm (g t) = pullback k ck A - (2 * t) • ρ +
        manifoldDdc J (F t) (F t).contMDiff := by
  intro ck ρ F t ht
  obtain ⟨herm, eq⟩ := sol.2.2.1 t ht
  obtain ⟨herm', eq'⟩ := open_affine k hk (hm t) herm eq
  have hp : canonicalFundamentalForm (g t) = pullback k ck (canonicalFundamentalForm (h t)) := by
    rw [eq, pullback_add, pullback_add, pullback_smul,
      pullback_manifoldDdc J J _ (fun x w =>
        canonicalRealTangentJ_mfderiv (hk.mdifferentiable (by simp) x) w)]
    exact eq'
  refine ⟨⟨herm', ?_⟩, ?_⟩
  · rw [hp, ← exteriorDerivative_pullback, (hK t ht).2]
    ext x v
    simp [pullback_apply]
  rw [eq', slope_factor, sub_eq_add_neg]

end MMPCheck
end
