import SpinCIndex.evidence.ProBundleSupportConsumer
import IndexTheory.Connection.ConnectionLaplacianScalarProduct

/-! The ACTUAL cutoff commutator vanishes wherever the original scalar
cutoff gradient and Laplacian vanish. Outside the chart this follows from
zero-germ locality, not from unjustified regularity of an uncut extension. -/

noncomputable section
open Bundle Manifold Filter DifferentialGeometry Set
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator
open scoped Manifold ContDiff Topology
namespace IndexTheory.SpinCIndex.ProCutoffCommutatorConsumer

variable {E H M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, NormedSpace ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]

/-- The SAME raw Laplacian cutoff commutator can be nonzero only where an
original scalar cutoff derivative is nonzero. The uncut section is assumed
smooth only on the chart that contains the cutoff's topological support. -/
theorem cutoff_commutator_nonzero_imp_derivative
    (g : SmoothRiemannianMetric I M) (cov : CovariantDerivative I F V)
    [hc : CovariantDerivative.ContMDiffCovariantDerivative cov ∞]
    {D : Set M} (hD : IsOpen D) {χ : M → ℝ} {σ : ∀ y, V y}
    (hχ : ContMDiff I 𝓘(ℝ, ℝ) 2 χ)
    (hσ : ContMDiffOn I (I.prod 𝓘(ℝ, F)) 2 (T% σ) D)
    (hsupport : tsupport χ ⊆ D) (y : M)
    (hcomm : rawBundleConnLap g cov (fun x => χ x • σ x) y -
      χ y • rawBundleConnLap g cov σ y ≠ 0) :
    laplacian (LeviCivita g) g χ y ≠ 0 ∨ gradientFun g χ y ≠ 0 := by
  by_cases hy : y ∈ D
  · by_contra h
    obtain ⟨hlap, hgrad⟩ := not_or.mp h
    have hlap0 : laplacian (LeviCivita g) g χ y = 0 := not_ne_iff.mp hlap
    have hgrad0 : gradientFun g χ y = 0 := not_ne_iff.mp hgrad
    have he := rawBundleConnLap_smul g cov (hχ y) (hσ.contMDiffAt (hD.mem_nhds hy))
    rw [hgrad0, hlap0, map_zero, smul_zero, zero_smul, add_zero, add_zero] at he
    exact hcomm (by rw [he, sub_self])
  · have hout : y ∉ tsupport χ := fun h => hy (hsupport h)
    have he : ∀ᶠ x in 𝓝 y, χ x • σ x = 0 :=
      (notMem_tsupport_iff_eventuallyEq.mp hout).mono (fun x hx => by
        change χ x = 0 at hx
        rw [hx, zero_smul])
    exact False.elim (hcomm (by
      rw [rawBundleConnLap_eq_zero_of_eventuallyEq_zero g cov he,
        image_eq_zero_of_notMem_tsupport hout, zero_smul, sub_self]))

omit [I.Boundaryless] [T2Space M] [FiniteDimensional ℝ F]
  [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I] in
/-- A pointwise linear potential cancels from the cutoff commutator exactly.
This is the SAME original operator, with no smoothness premise on K. -/
theorem bundleOperator_cutoff_commutator_eq
    (g : SmoothRiemannianMetric I M) (cov : CovariantDerivative I F V)
    (K : ∀ y, V y →L[ℝ] V y) (χ : M → ℝ) (σ : ∀ y, V y) (y : M) :
    let L := fun s x => rawBundleConnLap g cov s x - K x (s x)
    L (fun x => χ x • σ x) y - χ y • L σ y =
      rawBundleConnLap g cov (fun x => χ x • σ x) y - χ y • rawBundleConnLap g cov σ y := by
  dsimp only
  rw [map_smul, smul_sub]
  abel

#check @cutoff_commutator_nonzero_imp_derivative
#print axioms cutoff_commutator_nonzero_imp_derivative
#check @bundleOperator_cutoff_commutator_eq
#print axioms bundleOperator_cutoff_commutator_eq

end IndexTheory.SpinCIndex.ProCutoffCommutatorConsumer
