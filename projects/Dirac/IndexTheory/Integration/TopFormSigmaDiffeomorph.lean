import IndexTheory.Integration.TopFormSigma

/-! # Integration through a finite disjoint-union parametrization -/
noncomputable section
open Manifold DifferentialGeometry
open scoped Manifold ContDiff Topology BigOperators
namespace IndexTheory
variable {ι E H : Type*} [Fintype ι]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E]
  [TopologicalSpace H] [Nonempty H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {X : ι → Type*} [∀ i, TopologicalSpace (X i)] [∀ i, ChartedSpace H (X i)]
  [∀ i, IsManifold I ∞ (X i)] [∀ i, T2Space (X i)] [∀ i, CompactSpace (X i)]
  {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] [Nontrivial F]
  [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N] [IsManifold J ∞ N]
  [T2Space N] {n : ℕ}

/-- An oriented parametrization by a finite disjoint union expresses the whole
top-form integral as the sum of the actual component pullbacks. Compactness of
the target follows from the parametrization, and the empty union is included. -/
theorem integralTopForm_eq_sum_pullback_of_sigma_diffeomorph
    (q : ∀ i, SmoothRiemannianMetric I (X i))
    (g : SmoothRiemannianMetric J N) (hdim : Module.finrank ℝ E = n)
    (o : ∀ i, ManifoldOrientation I (X i) n) (oN : ManifoldOrientation J N n)
    (Φ : (Σ i, X i) ≃ₘ⟮I, J⟯ N)
    (hΦ : Φ.preservesOrientation (Topology.manifoldOrientationUnion hdim o) oN)
    (α : DifferentialForm J N n) :
    let _ : CompactSpace N := Φ.toHomeomorph.compactSpace
    integralTopForm g oN α = ∑ i, integralTopForm (q i) (o i)
      (DifferentialForm.pullback (Φ ∘ Sigma.mk i)
        (Φ.contMDiff.comp (Topology.isLocalDiffeomorph_sigmaMk (I := I) (n := ∞) i).contMDiff) α) := by
  let _ : CompactSpace N := Φ.toHomeomorph.compactSpace
  dsimp only
  let qS := Diffeomorph.pullbackMetricCross g Φ
  rw [← integralTopForm_pullback qS g Φ
    (Topology.manifoldOrientationUnion hdim o) oN hΦ]
  rw [integralTopForm_sigma qS q hdim o]
  apply Finset.sum_congr rfl
  intro i _
  rw [← DifferentialForm.pullback_comp (Sigma.mk i)
    (Topology.isLocalDiffeomorph_sigmaMk (I := I) (n := ∞) i).contMDiff
    Φ Φ.contMDiff α]

end IndexTheory
