import Continuation.SignatureSmoothGluing.All

/-! Gluing local data on a two-open cover does not require a global representative as an input. -/
noncomputable section
open Bundle Set MeasureTheory TopologicalSpace DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.TensorMetric
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff RealInnerProductSpace
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [T2Space M]

example (g : SmoothRiemannianMetric I M) {k : ℕ} (u : TensorL2 0 k g)
    (O : Fin 2 → Opens M) (hc : ∀ x, ∃ i, x ∈ O i)
    (A : Fin 2 → Tensor0SField ∞ k (I := I) (M := M))
    (h : ∀ i (B : Tensor0SField ∞ k (I := I) (M := M)) (ψ : C^∞⟮I, M; 𝓘(ℝ), ℝ⟯),
      tsupport (ψ : M → ℝ) ⊆ O i →
        inner ℝ u (smoothCovariantFieldToL2 g k (tensor0SFieldSmulByFun ∞ ψ ψ.contMDiff B)) =
          inner ℝ (smoothCovariantFieldToL2 g k (A i))
            (smoothCovariantFieldToL2 g k (tensor0SFieldSmulByFun ∞ ψ ψ.contMDiff B))) :
    ∃ L : Tensor0SField ∞ k (I := I) (M := M), smoothCovariantFieldToL2 g k L = u := by
  apply exists_smoothTensor_of_local_pairing
  intro x
  obtain ⟨i, hi⟩ := hc x
  exact ⟨O i, hi, A i, h i⟩
