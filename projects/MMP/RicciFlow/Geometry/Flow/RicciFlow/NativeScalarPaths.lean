/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeRegularHeatLimit

/-! # From individual scalar solutions to a common operator -/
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
variable [T2Space M] [SigmaCompactSpace M]
private local instance : IsManifold 𝓘(ℝ, E) ∞ M := ComplexManifold.realIsManifold
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Individual proper heat solutions. The physical L¹ estimate is needed
only on nonnegative data. No linearity, restart or terminal solution is assumed. -/
def nativeScalarSmoothing {D : RealTimeInterval}
    (S : SolutionOn (I := 𝓘(ℝ, E)) (M := M) D) (a T : ℝ)
    (A : ℝ → ℝ → ℝ) (K : ℝ → ℝ) : Prop :=
  ∀ s ∈ Ico a T, let μ := riemannianVolumeMeasure 𝓘(ℝ, E) M (S.family.metric s)
    Tendsto (A s) (𝓝[<] T) (𝓝 (K s)) ∧ (∀ r ∈ Ioo s T, 0 ≤ A s r) ∧
    ∀ f : M →ᵇ ℝ, ∃ U, nativeContinuousHeat S s T U ∧ U s = f ∧
      ((∀ x, 0 ≤ f x) → ∀ t ∈ Ioo s T, ∀ x, U t x ≤ A s t * ∫ y, f y ∂μ)

/-- A single proper operator and an interior smooth representative.
At a smooth source the latter can be chosen through the initial clock. -/
def nativeScalarPathsContract {D : RealTimeInterval}
    (S : SolutionOn (I := 𝓘(ℝ, E)) (M := M) D) : Prop :=
  IsSolutionOn S → ∀ (a T : ℝ) (A : ℝ → ℝ → ℝ) (K : ℝ → ℝ),
    (∀ s ∈ Ico a T, ∀ b ∈ Ioo s T, nativeForcingSlab S s b T) →
    nativeScalarSmoothing S a T A K →
    ∃ P : ℝ → ℝ → (M →ᵇ ℝ) → M →ᵇ ℝ, ∀ s ∈ Ico a T, ∀ f : M →ᵇ ℝ,
      let μ := riemannianVolumeMeasure 𝓘(ℝ, E) M (S.family.metric s)
      (nativeContinuousHeat S s T (fun t x => P s t f x) ∧ P s s f = f) ∧
      ((∀ x, 0 ≤ f x) → ∀ t ∈ Ioo s T, ∀ x, P s t f x ≤ A s t * ∫ y, f y ∂μ) ∧
      ∃ u, nativeInteriorHeat S s T u ∧
        (∀ t ∈ Ioo s T, ∀ x, u t x = P s t f x) ∧
        (ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ f →
          (∀ x, u s x = f x) ∧ ContinuousOn (fun p : ℝ × M => u p.1 p.2)
            (Ico s T ×ˢ (univ : Set M)))

omit [T2Space M] [SigmaCompactSpace M] in
private theorem boundedSlices {D : RealTimeInterval}
    (S : SolutionOn (I := 𝓘(ℝ, E)) (M := M) D) {s T : ℝ} (hs : s < T)
    (f : M →ᵇ ℝ) {U : ℝ → M → ℝ} (h : nativeContinuousHeat S s T U) (h0 : U s = f) :
    ∃ Q : ℝ → M →ᵇ ℝ, nativeContinuousHeat S s T (fun t x => Q t x) ∧ Q s = f ∧
      ∀ t ∈ Ioo s T, ∀ x, Q t x = U t x := by
  obtain ⟨u, hu, he⟩ := h.2.1
  have slices : ∀ t ∈ Ico s T, ∃ q : M →ᵇ ℝ, ∀ x, q x = U t x := by
    intro t ht
    rcases ht.1.eq_or_lt with rfl | hst
    · exact ⟨f, fun x => congrFun h0.symm x⟩
    have hi : t ∈ Ioo s T := ⟨hst, ht.2⟩
    obtain ⟨C, hC⟩ := h.2.2 t hi
    have hc : Continuous (U t) := by
      rw [funext (he t hi)]
      exact (u t).2.continuous
    exact ⟨BoundedContinuousFunction.ofNormedAddCommGroup (U t) hc C
      (fun x => by rw [Real.norm_eq_abs]; exact hC t ⟨hst, le_rfl⟩ x), fun _ => rfl⟩
  choose! Q hQ using slices
  have hi : ∀ t ∈ Ioo s T, ∀ x, Q t x = U t x :=
    fun t ht => hQ t ⟨ht.1.le, ht.2⟩
  refine ⟨Q, ⟨h.1.congr (fun p hp => hQ p.1 hp.1 p.2), ⟨u, hu, ?_⟩, ?_⟩, ?_, hi⟩
  · exact fun t ht x => (hi t ht x).trans (he t ht x)
  · intro b hb
    obtain ⟨C, hC⟩ := h.2.2 b hb
    refine ⟨C, fun t ht x => ?_⟩
    change |Q t x| ≤ C
    rw [hi t ⟨ht.1, ht.2.trans_lt hb.2⟩]
    exact hC t ht x
  · exact BoundedContinuousFunction.ext fun x =>
      (hQ s ⟨le_rfl, hs⟩ x).trans (congrFun h0 x)

/-- Bundle each solution slice and keep the original upper bound.
The compatible initial slice is used only for smooth data. -/
theorem native_scalar_paths {D : RealTimeInterval}
    (S : SolutionOn (I := 𝓘(ℝ, E)) (M := M) D) : nativeScalarPathsContract S := by
  classical
  intro hS a T A K hg hsm
  have paths : ∀ s ∈ Ico a T, ∀ f : M →ᵇ ℝ, ∃ Q : ℝ → M →ᵇ ℝ,
      let μ := riemannianVolumeMeasure 𝓘(ℝ, E) M (S.family.metric s)
      (nativeContinuousHeat S s T (fun t x => Q t x) ∧ Q s = f) ∧
      ((∀ x, 0 ≤ f x) → ∀ t ∈ Ioo s T, ∀ x, Q t x ≤ A s t * ∫ y, f y ∂μ) ∧
      ∃ u, nativeInteriorHeat S s T u ∧
        (∀ t ∈ Ioo s T, ∀ x, u t x = Q t x) ∧
        (ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ f →
          (∀ x, u s x = f x) ∧ ContinuousOn (fun p : ℝ × M => u p.1 p.2)
            (Ico s T ×ˢ (univ : Set M))) := by
    intro s hs f
    obtain ⟨U, hU, h0, hb⟩ := (hsm s hs).2.2 f
    obtain ⟨Q, hQ, hq, he⟩ := boundedSlices S hs.2 f hU h0
    refine ⟨Q, ⟨hQ, hq⟩, ?_, ?_⟩
    · intro hf t ht x
      rw [he t ht]
      exact hb hf t ht x
    by_cases hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ f
    · obtain ⟨u, hu, huQ⟩ :=
        ((native_continuous_heat_trace S hS s T (hg s hs)).2 _ hQ).2.1 ⟨f, hf⟩
          (fun x => by change Q s x = f x; rw [hq])
      refine ⟨u, hu, fun t ht => huQ t ⟨ht.1.le, ht.2⟩, fun _ => ⟨?_, ?_⟩⟩
      · intro x
        exact (huQ s ⟨le_rfl, hs.2⟩ x).trans (by rw [hq])
      · exact hQ.1.congr (fun p hp => huQ p.1 hp.1 p.2)
    · obtain ⟨u, hu, huQ⟩ := hQ.2.1
      exact ⟨u, hu, fun t ht x => (huQ t ht x).symm, fun h => (hf h).elim⟩
  choose! Q hQ using paths
  exact ⟨fun s t f => Q s f t, hQ⟩

end DifferentialGeometry.PDE.RicciFlow
end
