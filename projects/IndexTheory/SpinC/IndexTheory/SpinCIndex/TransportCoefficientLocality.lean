import IndexTheory.Analysis.BundleHeatCoefficientCoordinates
import IndexTheory.Connection.ConnectionLaplacianLocality

/-!
# Locality of the original supplied-frame transport coefficients

The generic recursion takes total coordinate, density and frame functions.
Agreement on the genuine local domains suffices to identify every finite
coefficient. Thus arbitrary extensions do not assert a global smooth frame.
The required local C² regularity is explicit; geometric smoothness producers
can supply it from the existing parameterized coefficient theorem.
-/

noncomputable section
open Bundle Manifold Set Filter DifferentialGeometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Integral
open DifferentialGeometry.Analysis.HeatEquation
open scoped Manifold ContDiff Topology

namespace IndexTheory.SpinCIndex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, NormedSpace ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]

/-- Every finite coefficient of the same original connection and potential is
independent of how the supplied chart, inverse, density and frame are extended
outside their genuine local domains. Only the first family's local C²
regularity is required; locality transports it to the second family. -/
theorem transportCoefficient_congrOn
    (g : SmoothRiemannianMetric I M) (cov : CovariantDerivative I F V)
    (hcov : CovariantDerivative.ContMDiffCovariantDerivative cov ∞)
    (K : ∀ q, V q →L[ℝ] V q)
    (Φ Φ' : E → M) (Ψ Ψ' : M → E) (J J' : E → ℝ)
    (T T' : ∀ q, F ≃L[ℝ] V q) (v : F)
    {U : Set E} {D : Set M} (hD : IsOpen D) (hstar : StarConvex ℝ 0 U)
    (hΦD : MapsTo Φ U D) (hΨU : MapsTo Ψ D U)
    (hΦeq : EqOn Φ Φ' U) (hΨeq : EqOn Ψ Ψ' D) (hJeq : EqOn J J' U)
    (hTeq : ∀ q ∈ D, T q = T' q) (k : ℕ)
    (hσ : ∀ m < k, ContMDiffOn I (I.prod 𝓘(ℝ, F)) 2
      (fun q => (⟨q, bundleHeatCoefficientInCoordinates g cov K Φ Ψ J T v m q⟩ :
        TotalSpace F V)) D) :
    ∀ q ∈ D, bundleHeatCoefficientInCoordinates g cov K Φ Ψ J T v k q =
      bundleHeatCoefficientInCoordinates g cov K Φ' Ψ' J' T' v k q := by
  induction k with
  | zero =>
    intro q hq
    simp only [bundleHeatCoefficientInCoordinates]
    rw [← hΨeq hq, ← hJeq (hΨU hq), ← hTeq q hq]
  | succ k ih =>
    have ih' := ih (fun m hm => hσ m (Nat.lt_trans hm (Nat.lt_succ_self k)))
    intro q hq
    simp only [bundleHeatCoefficientInCoordinates]
    rw [← hΨeq hq, ← hJeq (hΨU hq), ← hTeq q hq]
    congr 2
    unfold radialIntegral
    apply intervalIntegral.integral_congr
    intro t ht
    have ht' : t ∈ Icc (0 : ℝ) 1 := by
      simpa only [uIcc_of_le zero_le_one] using ht
    have hz : t • Ψ q ∈ U := hstar.smul_mem (hΨU hq) ht'.1 ht'.2
    have hp : Φ (t • Ψ q) ∈ D := hΦD hz
    have hlocal : ∀ᶠ y in 𝓝 (Φ (t • Ψ q)),
        bundleHeatCoefficientInCoordinates g cov K Φ Ψ J T v k y =
          bundleHeatCoefficientInCoordinates g cov K Φ' Ψ' J' T' v k y := by
      filter_upwards [hD.mem_nhds hp] with y hy
      exact ih' y hy
    have hLap := rawBundleConnLap_congr_of_eventuallyEq g cov hcov
      ((hσ k (Nat.lt_succ_self k)).contMDiffAt (hD.mem_nhds hp)) hlocal
    dsimp only
    rw [← hΦeq hz, ← hJeq hz, ← hTeq _ hp, ← hLap, ← ih' _ hp]

end IndexTheory.SpinCIndex
