import IndexTheory.SpinCIndex.HeatCoefficientTransport
import IndexTheory.SpinCIndex.ExponentialCovariantDerivative
import IndexTheory.SpinCIndex.ExponentialDensity
import IndexTheory.Analysis.BundleGaussianResidual
import IndexTheory.SpinCIndex.ChartDensity



/-! # Actual local gradient transport and Gaussian residual

Use the SAME prescribed exponential branch/frame and a native open chart
restriction with star-convex source. Its actual normalized metric density,
branch energy, original connection and radial coframe determine the unchanged
coefficient recursion. Prove every gradient transport identity and the exact
finite Gaussian residual from that data. No phase equation, density ODE,
coefficient smoothness or coefficient transport conclusion is assumed.

The arbitrary branch need not itself have star-convex source; only the actual
restricted source is used. The coframe is smooth on its restricted target.
The original connection/potential regularity and radial gauge/center identities
remain explicit inputs. Moving-center smoothness, cutoffs, uniform remainder
bounds, the Dirac-square identification and the index theorem remain separate.
-/

noncomputable section
open Bundle Manifold DifferentialGeometry Filter Set
open DifferentialGeometry.Analysis.HeatEquation
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Exponential
open DifferentialGeometry.Geometry.Operator
open scoped Manifold ContDiff Topology

namespace IndexTheory.SpinCIndex

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]

section IntrinsicMetricNorm

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

variable [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]

private theorem cancel_density_zero {W : Type*} [AddCommGroup W] [Module ℝ W]
    (jv j' l d : ℝ) (D D' U : W) (hjv : jv ≠ 0) (hj : j' = (l - d) * jv)
    (hD : D = D') (h : jv • D + (j' / 2) • U = 0) :
    D' + (0 + (l - d) / 2) • U = 0 := by
  subst hD hj
  apply smul_right_injective W hjv
  change jv • (D + (0 + (l - d) / 2) • U) = jv • (0 : W)
  rw [smul_zero, ← h]
  module

private theorem cancel_density_succ {W : Type*} [AddCommGroup W] [Module ℝ W]
    (jv j' l d n : ℝ) (D D' U S : W) (hjv : jv ≠ 0) (hj : j' = (l - d) * jv)
    (hD : D = D')
    (h : jv • ((1:ℝ) • D + (n + 1) • U) + ((1:ℝ) * j' / 2) • U = jv • S) :
    D' + (n + 1 + (l - d) / 2) • U = S := by
  subst hD hj
  apply smul_right_injective W hjv
  change jv • (D + (n + 1 + (l - d) / 2) • U) = jv • S
  rw [← h]
  module

/-- Every coefficient of the actual restricted-chart recursion satisfies its
covariant gradient transport identity for the SAME phase and normalized density. -/
theorem exponentialHeatCoefficient_gradient_transport
    {g : SmoothRiemannianMetric I M} {hEnorm : IsMetricNorm g}
    {p : M} (B : ExponentialInverseBranch g hEnorm p)
    (f : E ≃L[ℝ] TangentSpace I p) (U : Set E) (hU : IsOpen U)
    (h₀ : (0 : E) ∈ (restrictChart (exponentialChartInFrame B f) U hU).source)
    (hstar : StarConvex ℝ 0 (restrictChart (exponentialChartInFrame B f) U hU).source)
    (cov : CovariantDerivative I F V)
    (hcov : CovariantDerivative.ContMDiffCovariantDerivative cov ∞)
    {K : ∀ y, V y →L[ℝ] V y}
    (hK : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] F)) ∞
      (fun y => (⟨y, K y⟩ : TotalSpace (F →L[ℝ] F) (fun y => V y →L[ℝ] V y))))
    (q : ∀ y, V y ≃ₗᵢ[ℝ] F)
    (hq : ContMDiffOn (I.prod 𝓘(ℝ, F)) (I.prod 𝓘(ℝ, F)) ∞
      (fun z : TotalSpace F V => (z.proj, q z.proj z.snd))
        (TotalSpace.proj ⁻¹' (restrictChart (exponentialChartInFrame B f) U hU).target))
    (hqi : ContMDiffOn (I.prod 𝓘(ℝ, F)) (I.prod 𝓘(ℝ, F)) ∞
      (fun z : M × F => (⟨z.1, (q z.1).symm z.2⟩ : TotalSpace F V))
        ((restrictChart (exponentialChartInFrame B f) U hU).target ×ˢ univ))
    (hrad : ∀ z ∈ (restrictChart (exponentialChartInFrame B f) U hU).source,
      pulledColumnConnectionForm cov q (restrictChart (exponentialChartInFrame B f) U hU) z z = 0)
    (hcenter : columnConnectionForm cov q (restrictChart (exponentialChartInFrame B f) U hU 0) = 0)
    (a : F) {v : E} (hv : v ∈ (restrictChart (exponentialChartInFrame B f) U hU).source) (n : ℕ) :
    let Φ := restrictChart (exponentialChartInFrame B f) U hU
    let J := fun z => paramDensity g Φ z / paramDensity g Φ 0
    let C := bundleHeatCoefficientInCoordinates g cov K Φ Φ.symm J
      (fun y => (q y).symm.toContinuousLinearEquiv) a
    cov (C n) (Φ v) (gradientFun g (branchEnergy g B) (Φ v)) +
      ((n : ℝ) + (laplacian (LeviCivita g) g (branchEnergy g B) (Φ v) -
        Module.finrank ℝ E) / 2) • C n (Φ v) =
      match n with
      | 0 => 0
      | j + 1 => rawBundleConnLap g cov (C j) (Φ v) - K (Φ v) (C j (Φ v)) := by
  let Φ := restrictChart (exponentialChartInFrame B f) U hU
  let J := fun z => paramDensity g Φ z / paramDensity g Φ 0
  let C := bundleHeatCoefficientInCoordinates g cov K Φ Φ.symm J
    (fun y => (q y).symm.toContinuousLinearEquiv) a
  have hzero : (0 : E) ∈ Φ.source := h₀
  have hbranchzero : (0 : E) ∈ B.hom.source := by
    have h : (0 : E) ∈ (exponentialChartInFrame B f).source := h₀.1
    simpa only [exponentialChartInFrame_source, mem_preimage, map_zero] using h
  have hvbranch : v ∈ (exponentialChartInFrame B f).source := hv.1
  obtain ⟨_, hJpos, hJdiff, _, _⟩ := normalizedChartDensity_regular g Φ hzero
  have hJ : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ J Φ.source := hJdiff.contMDiffOn
  have hcoef (k : ℕ) := contMDiffOn_bundleHeatCoefficientInChart g cov hcov hK Φ hstar hJ hJpos
    (fun y => (q y).toContinuousLinearEquiv) hq hqi a k
  have hσ (k : ℕ) : MDifferentiableAt I (I.prod 𝓘(ℝ, F)) (T% (C k)) (Φ v) :=
    ((hcoef k).contMDiffAt (Φ.open_target.mem_nhds (Φ.map_source hv))).mdifferentiableAt (by simp)
  have ht : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hu := uniqueDiffOn_Icc zero_lt_one (1 : ℝ) ht
  have hjac : derivWithin (fun t : ℝ => J (t • v)) (Icc (0 : ℝ) 1) 1 =
      (laplacian (LeviCivita g) g (branchEnergy g B) (Φ ((1 : ℝ) • v)) -
        Module.finrank ℝ E) * J ((1 : ℝ) • v) := by
    have hd := (exponentialChartInFrame_density_radial_derivative B f hbranchzero hvbranch).hasDerivWithinAt.derivWithin hu
    change derivWithin (fun t : ℝ => J (t • v)) (Icc (0 : ℝ) 1) 1 =
      (laplacian (LeviCivita g) g (branchEnergy g B) (Φ v) - Module.finrank ℝ E) * J v at hd
    simpa only [one_smul] using hd
  have hgeo (k : ℕ) : cov.derivAlongWithin (fun t : ℝ => Φ (t • v))
      (fun t => C k (Φ (t • v))) (Icc (0 : ℝ) 1) 1 =
      cov (C k) (Φ ((1 : ℝ) • v)) (gradientFun g (branchEnergy g B) (Φ ((1 : ℝ) • v))) := by
    exact derivAlongWithin_exponentialChartInFrame_section B f hvbranch cov (hσ k) hu
  have hjv : J ((1 : ℝ) • v) ≠ 0 := by
    rw [one_smul]
    exact (hJpos v hv).ne'
  let transportAt (k : ℕ) (w : E) : Prop :=
    cov (C k) (Φ w) (gradientFun g (branchEnergy g B) (Φ w)) +
      ((k : ℝ) + (laplacian (LeviCivita g) g (branchEnergy g B) (Φ w) -
        Module.finrank ℝ E) / 2) • C k (Φ w) =
      match k with
      | 0 => 0
      | j + 1 => rawBundleConnLap g cov (C j) (Φ w) - K (Φ w) (C j (Φ w))
  change transportAt n v
  cases n with
  | zero =>
    have h0 := bundleHeatCoefficientInChart_zero_transport g cov K Φ hstar hJ hJpos q hqi
      hrad hcenter a hv ht
    have key := cancel_density_zero (W := V (Φ ((1 : ℝ) • v))) _ _ _
      (Module.finrank ℝ E) _ _ _ hjv hjac (hgeo 0) h0
    have hkey : transportAt 0 ((1 : ℝ) • v) := by
      simpa only [transportAt, Nat.cast_zero] using key
    exact (congrArg (transportAt 0) (one_smul ℝ v)).mp hkey
  | succ j =>
    have hs := bundleHeatCoefficientInChart_successor_transport g cov hcov hK Φ hstar hJ hJpos
      q hq hqi hrad hcenter a j hv ht
    have key := cancel_density_succ (W := V (Φ ((1 : ℝ) • v))) _ _ _
      (Module.finrank ℝ E) (j : ℝ) _ _ _ _ hjv hjac (hgeo (j+1)) hs
    have hkey : transportAt (j+1) ((1 : ℝ) • v) := by
      simpa only [transportAt, Nat.cast_succ] using key
    exact (congrArg (transportAt (j+1)) (one_smul ℝ v)).mp hkey

/-- The finite Gaussian polynomial of the SAME actual coefficients has the
exact last-coefficient residual, at every source point and positive time. -/
theorem exponentialHeatCoefficient_gaussian_residual
    {g : SmoothRiemannianMetric I M} {hEnorm : IsMetricNorm g}
    {p : M} (B : ExponentialInverseBranch g hEnorm p)
    (f : E ≃L[ℝ] TangentSpace I p) (U : Set E) (hU : IsOpen U)
    (h₀ : (0 : E) ∈ (restrictChart (exponentialChartInFrame B f) U hU).source)
    (hstar : StarConvex ℝ 0 (restrictChart (exponentialChartInFrame B f) U hU).source)
    (cov : CovariantDerivative I F V)
    (hcov : CovariantDerivative.ContMDiffCovariantDerivative cov ∞)
    {K : ∀ y, V y →L[ℝ] V y}
    (hK : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] F)) ∞
      (fun y => (⟨y, K y⟩ : TotalSpace (F →L[ℝ] F) (fun y => V y →L[ℝ] V y))))
    (q : ∀ y, V y ≃ₗᵢ[ℝ] F)
    (hq : ContMDiffOn (I.prod 𝓘(ℝ, F)) (I.prod 𝓘(ℝ, F)) ∞
      (fun z : TotalSpace F V => (z.proj, q z.proj z.snd))
        (TotalSpace.proj ⁻¹' (restrictChart (exponentialChartInFrame B f) U hU).target))
    (hqi : ContMDiffOn (I.prod 𝓘(ℝ, F)) (I.prod 𝓘(ℝ, F)) ∞
      (fun z : M × F => (⟨z.1, (q z.1).symm z.2⟩ : TotalSpace F V))
        ((restrictChart (exponentialChartInFrame B f) U hU).target ×ˢ univ))
    (hrad : ∀ z ∈ (restrictChart (exponentialChartInFrame B f) U hU).source,
      pulledColumnConnectionForm cov q (restrictChart (exponentialChartInFrame B f) U hU) z z = 0)
    (hcenter : columnConnectionForm cov q (restrictChart (exponentialChartInFrame B f) U hU 0) = 0)
    (a : F) {v : E} (hv : v ∈ (restrictChart (exponentialChartInFrame B f) U hU).source) (N : ℕ) {t : ℝ} (ht : 0 < t) :
    let Φ := restrictChart (exponentialChartInFrame B f) U hU
    let J := fun z => paramDensity g Φ z / paramDensity g Φ 0
    let C := bundleHeatCoefficientInCoordinates g cov K Φ Φ.symm J
      (fun y => (q y).symm.toContinuousLinearEquiv) a
    let d := (Module.finrank ℝ E : ℝ)
    let e := branchEnergy g B
    deriv (fun s => bundleGaussianPolynomial d e C N s (Φ v)) t -
      (rawBundleConnLap g cov (bundleGaussianPolynomial d e C N t) (Φ v) -
        K (Φ v) (bundleGaussianPolynomial d e C N t (Φ v))) =
      (-((4 * Real.pi * t) ^ (-d / 2) * Real.exp (-e (Φ v) / (2 * t))) * t ^ N) •
        (rawBundleConnLap g cov (C N) (Φ v) - K (Φ v) (C N (Φ v))) := by
  let Φ := restrictChart (exponentialChartInFrame B f) U hU
  let J := fun z => paramDensity g Φ z / paramDensity g Φ 0
  let C := bundleHeatCoefficientInCoordinates g cov K Φ Φ.symm J
    (fun y => (q y).symm.toContinuousLinearEquiv) a
  obtain ⟨_, hJpos, hJdiff, _, _⟩ := normalizedChartDensity_regular g Φ h₀
  have hJ : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ J Φ.source := hJdiff.contMDiffOn
  have hcoef (k : ℕ) : ContMDiffAt I (I.prod 𝓘(ℝ, F)) 2 (T% (C k)) (Φ v) :=
    ((contMDiffOn_bundleHeatCoefficientInChart g cov hcov hK Φ hstar hJ hJpos
      (fun y => (q y).toContinuousLinearEquiv) hq hqi a k).contMDiffAt
        (Φ.open_target.mem_nhds (Φ.map_source hv))).of_le (by simp)
  have he : ContMDiffAt I 𝓘(ℝ, ℝ) 2 (branchEnergy g B) (Φ v) := by
    exact ((contMDiffOn_branchEnergy_exponentialChartInFrame B f).contMDiffAt
      ((exponentialChartInFrame B f).open_target.mem_nhds
        ((exponentialChartInFrame B f).map_source hv.1))).of_le (by simp)
  have heik : g.inner (Φ v) (gradientFun g (branchEnergy g B) (Φ v))
      (gradientFun g (branchEnergy g B) (Φ v)) = 2 * branchEnergy g B (Φ v) :=
    exponentialChartInFrame_eikonal B f ((exponentialChartInFrame B f).map_source hv.1)
  exact bundleGaussianPolynomial_residual_of_transport (hc := hcov) g cov K
    (Module.finrank ℝ E) (branchEnergy g B) C N he (fun k _ => hcoef k) heik
    (fun k _ => exponentialHeatCoefficient_gradient_transport B f U hU h₀ hstar cov hcov hK
      q hq hqi hrad hcenter a hv k) ht

end IntrinsicMetricNorm
end IndexTheory.SpinCIndex
