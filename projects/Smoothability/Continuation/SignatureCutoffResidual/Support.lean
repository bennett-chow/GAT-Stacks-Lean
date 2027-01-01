import Continuation.SignatureResidualIteration.Locality

/-! Support locality for the original connection heat residual and all finite powers. -/
noncomputable section
open Bundle Set Filter DifferentialGeometry
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.Geometry.Connection
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, NormedSpace ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]

private local instance : IsManifold I 1 M := IsManifold.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ ∞)

private local instance (x : M) : NormedAddCommGroup (TangentSpace I x) :=
  DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedAddCommGroup x
private local instance (x : M) : NormedSpace ℝ (TangentSpace I x) :=
  DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedSpace x


variable (g : SmoothRiemannianMetric I M) (cov : CovariantDerivative I F V)
  [hc : CovariantDerivative.ContMDiffCovariantDerivative cov ∞]
  (K : ∀ x, V x →L[ℝ] V x)
  (hK : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] F)) ∞
    (fun x => (⟨x, K x⟩ : TotalSpace (F →L[ℝ] F) (fun y => V y →L[ℝ] V y))))
include hK

/-- Every finite original heat-operator power vanishes where the supplied section
vanishes on an open neighborhood. No regularity away from that neighborhood is required. -/
theorem bundleLaplacian_sub_potential_iterate_eq_zero_of_eqOn_zero
    {U : Set M} (hU : IsOpen U) {ψ : ∀ x, V x}
    (hψ : ∀ x ∈ U, ψ x = 0) (j : ℕ) {q : M} (hq : q ∈ U) :
    let L := fun σ x => rawBundleConnLap g cov σ x -
      K x (σ x)
    ((L^[j]) ψ) q = 0 := by
  have hzero : ContMDiffOn I (I.prod 𝓘(ℝ, F)) ∞
      (fun x => TotalSpace.mk' F x (0 : V x)) U :=
    (contMDiff_zeroSection ℝ V).contMDiffOn
  have hlocal := bundleLaplacian_sub_potential_iterate_congr_of_eqOn g cov K hK hU hzero
    (fun x hx => (hψ x hx).symm) j hq
  have hscale := bundleLaplacian_sub_potential_iterate_const_smul g cov K hK hU hzero 0 j hq
  have hz := hscale
  simp only [zero_smul] at hz
  exact hlocal.symm.trans hz

/-- The literal residual of a spatially cut-off family, and all its finite original
heat-operator powers, vanish outside the closed support of the cutoff. -/
theorem iterate_bundleHeatResidual_eq_zero_of_notMem_tsupport
    (η : M → ℝ) (Q : ℝ → ∀ x, V x) (t : ℝ) (j : ℕ)
    {q : M} (hq : q ∉ tsupport η) :
    let L := fun σ x => rawBundleConnLap g cov σ x -
      K x (σ x)
    let R := fun x => deriv (fun u => η x • Q u x) t - L (fun y => η y • Q t y) x
    ((L^[j]) R) q = 0 := by
  let L := fun σ x => rawBundleConnLap g cov σ x -
    K x (σ x)
  let U := (tsupport η)ᶜ
  have hU : IsOpen U := (isClosed_tsupport η).isOpen_compl
  have hzero (x : M) (hx : x ∈ U) : η x = 0 := image_eq_zero_of_notMem_tsupport hx
  have hQ : ∀ x ∈ U, η x • Q t x = 0 := by
    intro x hx
    rw [hzero x hx, zero_smul]
  have hL : ∀ x ∈ U, L (fun y => η y • Q t y) x = 0 := by
    intro x hx
    simpa only [Function.iterate_one] using!
      bundleLaplacian_sub_potential_iterate_eq_zero_of_eqOn_zero g cov K hK hU hQ 1 hx
  apply bundleLaplacian_sub_potential_iterate_eq_zero_of_eqOn_zero g cov K hK hU
    (j := j) (q := q) ?_ hq
  intro x hx
  change deriv (fun u => η x • Q u x) t - L (fun y => η y • Q t y) x = 0
  simp only [hzero x hx, zero_smul, deriv_const, hL x hx, sub_self]


end DifferentialGeometry.Geometry.Connection
