/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeCutScalarLimit
import RicciFlow.Geometry.Flow.RicciFlow.NativeProjectedSmooth
import RicciFlow.Geometry.Flow.RicciFlow.NativeShiftedAction
import RicciFlow.Geometry.Flow.RicciFlow.NativeDirichletAction

/-! # Physical Hermitian action from heat on an exhaustion -/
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
universe uE
variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
variable [T2Space M] [SigmaCompactSpace M]
private local instance : IsManifold 𝓘(ℝ, E) ∞ M := ComplexManifold.realIsManifold
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

attribute [local instance] normedAddCommGroupTangentSpace normedSpaceTangentSpace

private local instance (U : TopologicalSpace.Opens M) : MeasurableSpace U := borel U
private local instance (U : TopologicalSpace.Opens M) : BorelSpace U := ⟨rfl⟩

/-- The remaining exhaustion data are geometric and independent of
the heat datum. The extra logarithm is required only on the open union. -/
def nativeSublevelGeometry {D : RealTimeInterval}
    (S : SolutionOn (I := 𝓘(ℝ, E)) (M := M) D) (s c : ℝ) : Prop :=
  let g := S.family.metric
  let m := fun t => riemannianVolumeMeasure 𝓘(ℝ, E) M (g t)
  let C := fun t x => metricScalarAt (g t) x ^ 2 / 2 +
    tensorSq (g t) (ricciBilinear (g t)) x
  let ν := volume.restrict (Ioo 0 (c - s))
  (∀ t ∈ Ioo s c, IsKahler (g t)) ∧
    Integrable (fun r => ∫ x, C (s + r) x ∂m (s + r)) ν ∧
    ∃ (ρ : ℕ → C^∞⟮𝓘(ℝ, E), M; ℝ⟯) (l : ℕ → ℝ) (W : TopologicalSpace.Opens M),
      let O := fun j => (nativeStrictSublevel (ρ j) (l j) : Set M)
      let Ω := fun j => domain (ρ j) (l j)
      (⋃ j, O j) = (W : Set M) ∧ nativeOpenLogSlab S W c (c - s) ∧
      (∀ j, IsCompact (Ω j) ∧ RegularLevel (E := E) (ρ j) (l j) ∧ Ω j ⊆ O (j + 1)) ∧
      (∀ᵐ r ∂ν, Integrable (C (s + r)) (m (s + r)) ∧
        (∀ j, LeviNonnegative (g (s + r)) (ρ j) (l j)) ∧
        (∀ᵐ x ∂m (s + r), x ∈ (W : Set M)))

/-- Convert the elapsed-time estimate to the physical slab and the
canonical projection of the actual covariant derivative. -/
def nativePhysicalHermitianContract {D : RealTimeInterval}
    (S : SolutionOn (I := 𝓘(ℝ, E)) (M := M) D) : Prop :=
  IsSolutionOn S → ∀ (s c : ℝ) (u : ℝ → C^∞⟮𝓘(ℝ, E), M; ℝ⟯),
    let g := S.family.metric
    let m := fun t => riemannianVolumeMeasure 𝓘(ℝ, E) M (g t)
    let H := fun t x => rowHermitianSquare (g t) (u t) x
      (ComplexManifold.canonicalRealTangentJ x).toLinearMap
    Ioo s c ⊆ D.regular → (∀ t ∈ Ioo s c, IsKahler (g t)) →
    ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ) ∞
      (fun p : ℝ × M => u p.1 p.2) (Ioo s c ×ˢ (univ : Set M)) →
    ∀ b ∈ Ioo s c, ∀ a ∈ Ioo s b, ∀ A : ℝ,
      nativeActionBound (volume.restrict (Icc (a - s) (b - s))) (fun r => m (s + r))
        (fun r => tensorSq (g (s + r)) (hermitianHessian (g (s + r)) (u (s + r)))) A →
      slabAction S a (b - a) H ∧
        (∫ r, ∫ x, H (a + r) x ∂m (a + r) ∂timeMeasure (b - a)) ≤ A

/-- Quantitative action for the given ambient heat with continuous
initial value. No convergence or action of the solution is assumed. -/
def nativeAmbientHeatAction {D : RealTimeInterval}
    (S : SolutionOn (I := 𝓘(ℝ, E)) (M := M) D) (s c K V B : ℝ)
    (u : ℝ → C^∞⟮𝓘(ℝ, E), M; ℝ⟯) : Prop :=
  let g := S.family.metric
  let m := fun t => riemannianVolumeMeasure 𝓘(ℝ, E) M (g t)
  let C := fun t x => metricScalarAt (g t) x ^ 2 / 2 +
    tensorSq (g t) (ricciBilinear (g t)) x
  let L := ∫ r in Ioo 0 (c - s), ∫ x, C (s + r) x ∂m (s + r)
  let H := fun t x => rowHermitianSquare (g t) (u t) x
    (ComplexManifold.canonicalRealTangentJ x).toLinearMap
  ∀ b ∈ Ioo s c, ∀ a ∈ Ioo s b, slabAction S a (b - a) H ∧
    (∫ r, ∫ x, H (a + r) x ∂m (a + r) ∂timeMeasure (b - a)) ≤
      ((1 + K * (c - s)) * (V * B ^ 2) / 2 / (a - s) + B ^ 2 * L) / 2

private lemma action_clock (s a b : ℝ) :
    MeasurePreserving (fun t => t - s) (volume.restrict (Icc a b))
      (volume.restrict (Icc (a - s) (b - s))) := by
  have h := (measurePreserving_add_right (volume : Measure ℝ) (-s)).restrict_preimage
    (measurableSet_Icc (a := a - s) (b := b - s))
  have he : (fun t => t + -s) ⁻¹' Icc (a - s) (b - s) = Icc a b := by
    ext t
    simp only [mem_preimage, mem_Icc, ← sub_eq_add_neg, sub_le_sub_iff_right]
  rw [he] at h
  exact h

/-- Translate Lebesgue time on the actual subinterval, then identify
the physical projection pointwise before using the continuous action. -/
theorem native_physical_hermitian {D : RealTimeInterval}
    (S : SolutionOn (I := 𝓘(ℝ, E)) (M := M) D) : nativePhysicalHermitianContract S := by
  intro hS s c u g m H hr hk hsm b hb a ha A hA
  have hi : Icc a b ⊆ Ioo s c :=
    fun _ ht => ⟨ha.1.trans_le ht.1, ht.2.trans_lt hb.2⟩
  have hc := native_projected_smooth S hS u (Ioo s c) isOpen_Ioo hr hk hsm
  apply native_shifted_action S hS a b A H (hi.trans hr)
    (hc.continuousOn.mono (prod_mono hi Subset.rfl))
  obtain ⟨w, hw, hwA, hm⟩ := hA
  have he := action_clock s a b
  refine ⟨fun t => w (t - s), he.integrable_comp_of_integrable hw, ?_, ?_⟩
  · exact (he.integral_comp (MeasurableEquiv.addRight (-s)).measurableEmbedding w).le.trans hwA
  filter_upwards [he.quasiMeasurePreserving.ae hm,
    ae_restrict_mem (μ := volume) (measurableSet_Icc (a := a) (b := b))] with t ht ht'
  have eq : H t = tensorSq (g t) (hermitianHessian (g t) (u t)) :=
    funext fun x => (native_dirichlet_action (g t) (hk t (hi ht')) (u t) x).1
  rw [eq]
  simpa only [add_sub_cancel] using ht

end DifferentialGeometry.PDE.RicciFlow
end
