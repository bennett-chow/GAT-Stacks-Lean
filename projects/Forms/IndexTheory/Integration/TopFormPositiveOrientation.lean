import IndexTheory.Integration.TopFormDensity
import IndexTheory.Tensor.TopFormOrientation

/-! # Positive density of a form in its own orientation -/

noncomputable section
open Bundle Module
open scoped Manifold ContDiff
open DifferentialGeometry

namespace IndexTheory
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {n : ℕ}

/-- A nowhere-zero top form has strictly positive scalar density in the
orientation it defines, for every auxiliary smooth Riemannian metric. -/
theorem topFormDensity_orientation_pos (g : SmoothRiemannianMetric I M)
    (α : DifferentialForm I M n) (hdim : finrank ℝ E = n)
    (hα : ∀ x, α x ≠ 0) (x : M) :
    0 < topFormDensity g (α.orientation hdim hα) α x := by
  have hn : 0 < n := hdim ▸ Module.finrank_pos (R := ℝ) (M := E)
  obtain ⟨b,hb,hbo⟩ := exists_pos_metricOrthonormalBasis g (α.orientation hdim hα) x hn
  have hpos : 0 < α x b := (α.basis_orientation_eq_iff hdim hα x b).mp hbo
  have he := congrArg (fun L : TangentSpace I x [⋀^Fin n]→L[ℝ] ℝ => L b)
    (eq_topFormDensity_smul g (α.orientation hdim hα) α x)
  change α x b = topFormDensity g (α.orientation hdim hα) α x *
    metricVolumeFormAt g (α.orientation hdim hα) x b at he
  rw [metricVolumeFormAt_apply_basis g (α.orientation hdim hα) x b hb hbo, mul_one] at he
  rwa [← he]

end IndexTheory
