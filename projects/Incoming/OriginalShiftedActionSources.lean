/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeShiftedAction
import OriginalActionLimitSources

/-! # The Hermitian action on all strict interior intervals -/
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

/-- The approximating trials and jet limits needed on the open interval. -/
def nativeHeatExhaustion (g : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (f : ℝ → C^∞⟮𝓘(ℝ, E), M; ℝ⟯) (s c K V B : ℝ) : Prop :=
  ∃ (ρ : ℕ → C^∞⟮𝓘(ℝ, E), M; ℝ⟯) (l : ℕ → ℝ)
    (u : ℕ → ℕ → ℝ → M → ℝ) (v : ℕ → ℝ → M → ℝ),
    let ν := volume.restrict (Ioo s c)
    let m := fun t => riemannianVolumeMeasure 𝓘(ℝ, E) M (g t)
    let Ω := fun j => domain (ρ j) (l j)
    (∀ j n, nativeKilledTrial g (ρ j) (l j) (u j n) s c K V B) ∧
    (∀ j, ∀ᵐ t ∂ν, ∀ᵐ x ∂(m t).restrict (Ω j), ∀ P Q : TangentSpace 𝓘(ℝ, E) x,
      Tendsto (fun n => hessFun (g t) (u j n t) x P Q) atTop
        (𝓝 (hessFun (g t) (v j t) x P Q))) ∧
    (∀ᵐ t ∂ν, ∀ᵐ x ∂m t, (∀ᶠ j in atTop, x ∈ Ω j) ∧ ∀ P Q : TangentSpace 𝓘(ℝ, E) x,
      Tendsto (fun j => hessFun (g t) (v j t) x P Q) atTop (𝓝 (hessFun (g t) (f t) x P Q)))

/-- Quantitative version of the Hermitian action required by the scalar gradient estimate.
The existence of the trials and joint continuity are separate geometric steps. -/
def nativeHermitianSlabsContract {D : RealTimeInterval}
    (S : SolutionOn (I := 𝓘(ℝ, E)) (M := M) D) : Prop :=
  IsSolutionOn S →
  ∀ (f : ℝ → C^∞⟮𝓘(ℝ, E), M; ℝ⟯) (s c K V B : ℝ), s < c → 0 ≤ K → 0 ≤ V →
    Ioo s c ⊆ D.regular →
    let g := S.family.metric
    let m := fun t => riemannianVolumeMeasure 𝓘(ℝ, E) M (g t)
    let C := fun t x => metricScalarAt (g t) x ^ 2 / 2 + tensorSq (g t) (ricciBilinear (g t)) x
    let F := fun t => ∫ x, C t x ∂m t
    let J := fun x : M => (ComplexManifold.canonicalRealTangentJ x).toLinearMap
    let H := fun t x => rowHermitianSquare (g t) (f t) x (J x)
    nativeHeatExhaustion g f s c K V B →
    ContinuousOn (fun p : ℝ × M => H p.1 p.2) (Ioo s c ×ˢ (univ : Set M)) →
    let A := (1 + K * (c - s)) * (V * B ^ 2) / 2
    let W := A + (c - s) * B ^ 2 * ∫ t in Ioo s c, F t
    ∀ b ∈ Ioo s c, ∀ a ∈ Ioo s b, slabAction S a (b - a) H ∧
      (∫ r, ∫ x, H (a + r) x ∂m (a + r) ∂timeMeasure (b - a)) ≤ W / (2 * (a - s))

/-- Quantitative Hermitian action with exactly the clocks used in the heat gradient proof. -/
theorem native_hermitian_slabs {D : RealTimeInterval}
    (S : SolutionOn (I := 𝓘(ℝ, E)) (M := M) D) : nativeHermitianSlabsContract S := by
  intro hS f s c K V B hsc hk hv hr g m C F J H he hh A W b hb a ha
  obtain ⟨ρ, l, u, v, hu, hdata, hdom⟩ := he
  have hs : Icc a b ⊆ Ioo s c := fun _ h => ⟨ha.1.trans_le h.1, h.2.trans_lt hb.2⟩
  have h := native_exhausted_hermitian g ρ l u v f s c K V B hsc hk hv hu hdata hdom
    a b ha.1 ha.2 hb.2
  exact native_shifted_action S hS a b (W / (2 * (a - s))) H (hs.trans hr)
    (hh.mono (prod_mono hs Subset.rfl)) h

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_hermitian_slabs))

end DifferentialGeometry.PDE.RicciFlow
end
