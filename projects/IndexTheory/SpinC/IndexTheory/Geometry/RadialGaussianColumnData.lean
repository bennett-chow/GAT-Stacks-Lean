import IndexTheory.Geometry.RadialHeatFiniteParametrix
import IndexTheory.Analysis.BundleGaussianCutoff
import IndexTheory.Connection.ConnectionLaplacianLocality
import DifferentialGeometry.Analysis.Calculus.Cutoff.Compact
import DifferentialGeometry.Geometry.Comparison.Volume.RadialTransport
import DifferentialGeometry.Geometry.Exponential.NormalChartCompatibility
import DifferentialGeometry.Geometry.Exponential.NormalCoordinates.Framed
import DifferentialGeometry.Tensor.Exterior.Defs

/-! # Global geometric data for the cut-off radial Gaussian column at a fixed centre

For a fixed centre `p` of a compact Riemannian manifold this module constructs
the global data consumed by the analytic column engine
(`exists_radialGaussianColumnData`):

* a smooth cutoff `χ` with `χ p = 1`, supported in a prescribed open set, in the
  framed exponential chart and in a domain where the radial heat coefficients
  `U_j a`, `j ≤ N`, are smooth, so that `χ² U_j a` are global smooth two-forms;
* a global smooth energy `e ≥ 0` with `e p = 0` which equals the squared framed
  normal-coordinate radius divided by two on the support of `χ`;
* an open set `W ∋ p` on which `χ = 1` and on which the cut-off Gaussian
  polynomial with the global energy has exactly its last coefficient source as
  heat residual;
* closed sets `K₁ ⊆ W` (containing `p`) and `K₂` covering the manifold, with a
  positive lower bound of `e` on the off-diagonal region `K₂`.

The residual on `W` is transferred from the uncut branch-energy polynomial by
locality of the connection Laplacian
(`bundleGaussianPolynomial_residual_of_eventuallyEq`). No estimate that is
uniform in the centre is asserted here.
-/
noncomputable section
open Bundle Manifold Set Filter DifferentialGeometry
open DifferentialGeometry.Analysis.HeatEquation
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Exponential
open DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
open DifferentialGeometry.Geometry.Riemannian.Variation
open DifferentialGeometry.Geometry.Riemannian.VolumeComparison
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Analysis.HeatEquation

section EventuallyEq
variable {M : Type*} [TopologicalSpace M] {V : M → Type*}
  [∀ x, NormedAddCommGroup (V x)] [∀ x, NormedSpace ℝ (V x)]

/-- Two finite bundle Gaussian polynomials whose energies and coefficients
agree near a point agree near that point, at every time. -/
theorem bundleGaussianPolynomial_eventuallyEq (d : ℝ) {e e' : M → ℝ}
    {a a' : ℕ → ∀ y, V y} (N : ℕ) (t : ℝ) {q : M}
    (he : ∀ᶠ y in 𝓝 q, e y = e' y)
    (ha : ∀ k ≤ N, ∀ᶠ y in 𝓝 q, a k y = a' k y) :
    ∀ᶠ y in 𝓝 q, bundleGaussianPolynomial d e a N t y =
      bundleGaussianPolynomial d e' a' N t y := by
  have hall : ∀ᶠ y in 𝓝 q, ∀ k ∈ Finset.range (N + 1), a k y = a' k y :=
    (Filter.eventually_all_finset _).mpr fun k hk =>
      ha k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
  filter_upwards [he, hall] with y hy hk
  have hsum : ∑ k ∈ Finset.range (N + 1), t ^ k • a k y =
      ∑ k ∈ Finset.range (N + 1), t ^ k • a' k y :=
    Finset.sum_congr rfl fun k hk' => by rw [hk k hk']
  unfold bundleGaussianPolynomial
  rw [hy, hsum]

end EventuallyEq

section Transfer
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, NormedSpace ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]

/-- Residual transfer: the heat residual of a finite bundle Gaussian polynomial
at a point only depends on the germs of its energy and of its coefficients at
that point. In particular a cut-off polynomial with a globally extended energy
has the same exact residual as the uncut one wherever the cutoff is locally one
and the energies locally agree. -/
theorem bundleGaussianPolynomial_residual_of_eventuallyEq
    (g : SmoothRiemannianMetric I M) (cov : CovariantDerivative I F V)
    [hc : CovariantDerivative.ContMDiffCovariantDerivative cov ∞]
    (K : ∀ y, V y →L[ℝ] V y) (d : ℝ) {e e' : M → ℝ}
    {a a' : ℕ → ∀ y, V y} (N : ℕ) {q : M}
    (he : ∀ᶠ y in 𝓝 q, e y = e' y)
    (ha : ∀ k ≤ N, ∀ᶠ y in 𝓝 q, a k y = a' k y)
    (he' : ContMDiffAt I 𝓘(ℝ, ℝ) 2 e' q)
    (ha' : ∀ k ≤ N, ContMDiffAt I (I.prod 𝓘(ℝ, F)) 2 (T% (a' k)) q)
    {t : ℝ}
    (hres : deriv (fun s => bundleGaussianPolynomial d e' a' N s q) t -
        (rawBundleConnLap g cov (bundleGaussianPolynomial d e' a' N t) q -
          K q (bundleGaussianPolynomial d e' a' N t q)) =
      (-((4 * Real.pi * t) ^ (-d / 2) * Real.exp (-e' q / (2 * t))) * t ^ N) •
        (rawBundleConnLap g cov (a' N) q - K q (a' N q))) :
    deriv (fun s => bundleGaussianPolynomial d e a N s q) t -
        (rawBundleConnLap g cov (bundleGaussianPolynomial d e a N t) q -
          K q (bundleGaussianPolynomial d e a N t q)) =
      (-((4 * Real.pi * t) ^ (-d / 2) * Real.exp (-e q / (2 * t))) * t ^ N) •
        (rawBundleConnLap g cov (a N) q - K q (a N q)) := by
  have hP (s : ℝ) := bundleGaussianPolynomial_eventuallyEq d N s he ha
  have htime : (fun s => bundleGaussianPolynomial d e a N s q) =
      fun s => bundleGaussianPolynomial d e' a' N s q :=
    funext fun s => (hP s).self_of_nhds
  have hlapP : rawBundleConnLap g cov (bundleGaussianPolynomial d e a N t) q =
      rawBundleConnLap g cov (bundleGaussianPolynomial d e' a' N t) q :=
    (rawBundleConnLap_congr_of_eventuallyEq g cov hc
      (contMDiffAt_bundleGaussianPolynomial d e' a' N t he' ha')
      ((hP t).mono fun _ h => h.symm)).symm
  have hlapA : rawBundleConnLap g cov (a N) q = rawBundleConnLap g cov (a' N) q :=
    (rawBundleConnLap_congr_of_eventuallyEq g cov hc (ha' N le_rfl)
      ((ha N le_rfl).mono fun _ h => h.symm)).symm
  have hPq : bundleGaussianPolynomial d e a N t q = bundleGaussianPolynomial d e' a' N t q :=
    (hP t).self_of_nhds
  have hAq : a N q = a' N q := (ha N le_rfl).self_of_nhds
  have heq : e q = e' q := he.self_of_nhds
  rw [htime, hlapP, hlapA, hPq, hAq, heq]
  exact hres

end Transfer

end DifferentialGeometry.Analysis.HeatEquation

namespace IndexTheory

section Interpolation
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

private theorem contMDiff_cutoff_interpolation {ψ f : M → ℝ} {G : Set M} (hG : IsOpen G)
    (hψ : ContMDiff I 𝓘(ℝ, ℝ) ∞ ψ) (hs : tsupport ψ ⊆ G)
    (hf : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ f G) :
    ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun q => ψ q * f q + (1 - ψ q)) := by
  have h1 : ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun q => ψ q * f q) := by
    apply contMDiff_of_tsupport
    intro q hq
    have hqψ : q ∈ tsupport ψ := tsupport_mul_subset_left hq
    exact hψ.contMDiffAt.mul (hf.contMDiffAt (hG.mem_nhds (hs hqψ)))
  exact h1.add (contMDiff_const.sub hψ)

private theorem interpolation_nonneg {ψ f : ℝ} (h0 : 0 ≤ ψ) (h1 : ψ ≤ 1) (hf : 0 ≤ f) :
    0 ≤ ψ * f + (1 - ψ) := by
  have hm := mul_nonneg h0 hf
  linarith

private theorem interpolation_eq_zero {ψ f : ℝ} (h0 : 0 ≤ ψ) (h1 : ψ ≤ 1) (hf : 0 ≤ f)
    (h : ψ * f + (1 - ψ) = 0) : f = 0 := by
  have hm := mul_nonneg h0 hf
  have hψ : ψ = 1 := by linarith
  rw [hψ] at h
  linarith

end Interpolation

section Coefficients
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [I.Boundaryless]

private theorem finite_radial_smooth_domain (g : SmoothRiemannianMetric I M)
    (p : M) (N : ℕ) :
    ∃ U : Set M, IsOpen U ∧ p ∈ U ∧ ∀ j ≤ N,
      ∀ a : TangentSpace I p [⋀^Fin 2]→L[ℝ] ℝ,
      ContMDiffOn I (I.prod 𝓘(ℝ, E [⋀^Fin 2]→L[ℝ] ℝ)) ∞
        (fun y => (⟨y, radialHeatCoefficientSection g p j a y⟩ :
          TotalSpace (E [⋀^Fin 2]→L[ℝ] ℝ)
            (fun y => TangentSpace I y [⋀^Fin 2]→L[ℝ] ℝ))) U := by
  induction N with
  | zero =>
    obtain ⟨U, hU, hpU, _, hs⟩ := radialHeatCoefficientSection_contMDiffOn g p 0
    exact ⟨U, hU, hpU, fun j hj a => by simpa only [Nat.le_zero.mp hj] using hs a⟩
  | succ N ih =>
    obtain ⟨U, hU, hpU, hs⟩ := ih
    obtain ⟨V, hV, hpV, _, ht⟩ := radialHeatCoefficientSection_contMDiffOn g p (N + 1)
    refine ⟨U ∩ V, hU.inter hV, ⟨hpU, hpV⟩, fun j hj a => ?_⟩
    rcases Nat.eq_or_lt_of_le hj with rfl | hj
    · exact (ht a).mono inter_subset_right
    · exact (hs j (Nat.le_of_lt_succ hj) a).mono inter_subset_left

private theorem smooth_radial_cutoff (g : SmoothRiemannianMetric I M)
    (p : M) {U : Set M} (hU : IsOpen U) (j : ℕ)
    (a : TangentSpace I p [⋀^Fin 2]→L[ℝ] ℝ)
    (hS : ContMDiffOn I (I.prod 𝓘(ℝ, E [⋀^Fin 2]→L[ℝ] ℝ)) ∞
      (fun y => (⟨y, radialHeatCoefficientSection g p j a y⟩ :
        TotalSpace (E [⋀^Fin 2]→L[ℝ] ℝ)
          (fun y => TangentSpace I y [⋀^Fin 2]→L[ℝ] ℝ))) U)
    (χ : M → ℝ) (hχ : ContMDiff I 𝓘(ℝ, ℝ) ∞ χ)
    (hs : tsupport χ ⊆ U) :
    ContMDiff I (I.prod 𝓘(ℝ, E [⋀^Fin 2]→L[ℝ] ℝ)) ∞
      (fun y => (⟨y, χ y • radialHeatCoefficientSection g p j a y⟩ :
        TotalSpace (E [⋀^Fin 2]→L[ℝ] ℝ)
          (fun y => TangentSpace I y [⋀^Fin 2]→L[ℝ] ℝ))) := by
  intro y
  by_cases hy : y ∈ tsupport χ
  · exact hχ.contMDiffAt.smul_section (hS.contMDiffAt (hU.mem_nhds (hs hy)))
  · have hzero := notMem_tsupport_iff_eventuallyEq.mp hy
    have h0 : ContMDiffAt I (I.prod 𝓘(ℝ, E [⋀^Fin 2]→L[ℝ] ℝ)) ∞
        (fun z => (⟨z, 0⟩ : TotalSpace (E [⋀^Fin 2]→L[ℝ] ℝ)
          (fun z : M => TangentSpace I z [⋀^Fin 2]→L[ℝ] ℝ))) y :=
      (contMDiff_zeroSection ℝ
        (fun z : M => TangentSpace I z [⋀^Fin 2]→L[ℝ] ℝ)).contMDiffAt
    apply h0.congr_of_eventuallyEq
    filter_upwards [hzero] with z hz
    change χ z = 0 at hz
    simp only [hz, zero_smul]

private theorem exists_radial_cutoff_sq_forms (g : SmoothRiemannianMetric I M)
    (p : M) (N : ℕ) {U : Set M} (hU : IsOpen U)
    (hS : ∀ j ≤ N, ∀ a : TangentSpace I p [⋀^Fin 2]→L[ℝ] ℝ,
      ContMDiffOn I (I.prod 𝓘(ℝ, E [⋀^Fin 2]→L[ℝ] ℝ)) ∞
        (fun y => (⟨y, radialHeatCoefficientSection g p j a y⟩ :
          TotalSpace (E [⋀^Fin 2]→L[ℝ] ℝ)
            (fun y => TangentSpace I y [⋀^Fin 2]→L[ℝ] ℝ))) U)
    (χ : M → ℝ) (hχ : ContMDiff I 𝓘(ℝ, ℝ) ∞ χ) (hs : tsupport χ ⊆ U)
    (a : TangentSpace I p [⋀^Fin 2]→L[ℝ] ℝ) :
    ∃ β : ℕ → DifferentialForm I M 2, ∀ j ≤ N, ∀ y : M,
      β j y = χ y ^ 2 • radialHeatCoefficientSection g p j a y := by
  have hsq : tsupport (fun y => χ y ^ 2) ⊆ tsupport χ := by
    apply closure_mono
    intro y hy h0
    apply hy
    change χ y ^ 2 = 0
    rw [h0, zero_pow two_ne_zero]
  let β : ℕ → DifferentialForm I M 2 := fun j => if hj : j ≤ N then
    ⟨fun y => χ y ^ 2 • radialHeatCoefficientSection g p j a y,
      smooth_radial_cutoff g p hU j a (hS j hj a) (fun y => χ y ^ 2) (hχ.pow 2)
        (hsq.trans hs)⟩ else 0
  refine ⟨β, fun j hj y => ?_⟩
  simp only [β, dite_eq_left hj]
  rfl

end Coefficients

section Geometry
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [T2Space (TangentBundle I M)]
private instance tangentFiberBundle : FiberBundle E (TangentSpace I : M → Type _) :=
  TangentSpace.fiberBundle (I := I) (M := M)
private instance tangentVectorBundle : VectorBundle ℝ E (TangentSpace I : M → Type _) :=
  TangentSpace.vectorBundle (I := I) (M := M)
private instance tangentSmoothVectorBundle :
    ContMDiffVectorBundle ∞ E (TangentSpace I : M → Type _) I := by
  have h : IsManifold I ∞ M := inferInstance
  have : IsManifold I (∞ + 1) M := h
  exact TangentBundle.contMDiffVectorBundle (I := I) (M := M)
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable [RiemannianBundle (fun x : M => TangentSpace I x)]
  [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
private abbrev metricTangentContinuity :=
  IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)
variable [metricTangentContinuity (I := I) (M := M)]

private theorem branch_inv_eq_normalChart_of_norm_lt
    {g : SmoothRiemannianMetric I M} {hEnorm : IsMetricNorm g} {p : M}
    (B : ExponentialInverseBranch g hEnorm p) {q : M} (hq : q ∈ B.dom)
    (hsmall : ‖B.inv q‖ < expMapC2Radius g p) :
    B.inv q = normalChartAt g p q := by
  have hs := mem_expMapDiffeo_source_of_norm_lt_radius g p hsmall
  have hexp : expMapDiffeo g p (B.inv q) = q :=
    (expMapDiffeo_apply_eq g p hs).trans
      ((congrFun (expMap_eq_expMapIntrinsic g hEnorm p) _).trans (B.right_inv hq))
  have hinv : normalChartAt g p (expMapDiffeo g p (B.inv q)) = B.inv q :=
    (expMapDiffeo g p).left_inv hs
  rw [hexp] at hinv
  exact hinv.symm

private theorem branchEnergy_eq_framed_norm_sq
    {g : SmoothRiemannianMetric I M} {hEnorm : IsMetricNorm g} {p : M}
    (B : ExponentialInverseBranch g hEnorm p) {q : M} (hq : q ∈ B.dom)
    (hsmall : ‖B.inv q‖ < expMapC2Radius g p) :
    branchEnergy g B q = ‖(framedExpDiffeo g p).symm q‖ ^ 2 / 2 := by
  rw [branchEnergy, branch_inv_eq_normalChart_of_norm_lt B hq hsmall]
  change (1 / 2 : ℝ) * g.inner p
      ((tangentSpaceModelContinuousLinearEquiv (I := I) p).symm (normalChartAt g p q))
      ((tangentSpaceModelContinuousLinearEquiv (I := I) p).symm (normalChartAt g p q)) = _
  have hf := normalFrame_normSq g p ((framedExpDiffeo g p).symm q)
  change g.inner p
      ((normalFrame g p) ((normalFrame g p).symm
        ((tangentSpaceModelContinuousLinearEquiv (I := I) p).symm (normalChartAt g p q))))
      ((normalFrame g p) ((normalFrame g p).symm
        ((tangentSpaceModelContinuousLinearEquiv (I := I) p).symm (normalChartAt g p q)))) = _ at hf
  rw [ContinuousLinearEquiv.apply_symm_apply] at hf
  rw [hf]
  ring

omit [T2Space (TangentBundle I M)] in
private theorem branch_center
    {g : SmoothRiemannianMetric I M} {hEnorm : IsMetricNorm g} {p : M}
    (B : ExponentialInverseBranch g hEnorm p) (hB : (0 : E) ∈ B.hom.source) :
    p ∈ B.dom ∧ B.inv p = 0 := by
  have hz : B.hom 0 = p := by
    rw [← B.hom_eq hB]
    simp only [map_zero, expMapIntrinsic_zero]
  have h1 := B.hom.map_source hB
  have h2 := B.hom.left_inv hB
  rw [hz] at h1 h2
  exact ⟨h1, h2⟩

attribute [local instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
private local instance : IsManifold I 1 M := IsManifold.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ ∞)
private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E
private local instance : FiniteDimensional ℝ (E [⋀^Fin 2]→L[ℝ] ℝ) :=
  (ContinuousAlternatingMap.elementaryCovectorBasis (k := 2)
    (Module.finBasis ℝ E)).finiteDimensional_of_finite

omit [T2Space (TangentBundle I M)] in
/-- The exact finite parametrix residual of the uncut radial Gaussian
polynomial, stated at points of the branch domain instead of at exponential
images. -/
theorem radialHeatCoefficientSection_finite_parametrix_residual_on_branch
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm g) (p : M)
    (B : ExponentialInverseBranch g hEnorm p) (N : ℕ) :
    ∃ r > 0, ∀ (a : TangentSpace I p [⋀^Fin 2]→L[ℝ] ℝ) (q : M),
      q ∈ B.dom → ‖B.inv q‖ < r → ∀ t > 0,
      deriv (fun s => bundleGaussianPolynomial (Module.finrank ℝ E) (branchEnergy g B)
          (fun j => radialHeatCoefficientSection g p j a) N s q) t -
        (rawBundleConnLap g ((LeviCivita g).alternating 2)
            (bundleGaussianPolynomial (Module.finrank ℝ E) (branchEnergy g B)
              (fun j => radialHeatCoefficientSection g p j a) N t) q -
          metricTwoFormCurvaturePotential g q
            (bundleGaussianPolynomial (Module.finrank ℝ E) (branchEnergy g B)
              (fun j => radialHeatCoefficientSection g p j a) N t q)) =
        (-((4 * Real.pi * t) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
          Real.exp (-branchEnergy g B q / (2 * t))) * t ^ N) •
          (rawBundleConnLap g ((LeviCivita g).alternating 2)
              (radialHeatCoefficientSection g p N a) q -
            metricTwoFormCurvaturePotential g q (radialHeatCoefficientSection g p N a q)) := by
  obtain ⟨r, hr, h⟩ := radialHeatCoefficientSection_finite_parametrix_residual g hEnorm p B N
  refine ⟨r, hr, fun a q hq hlt t ht => ?_⟩
  have hexp : expMap g p (B.inv q) = q :=
    (congrFun (expMap_eq_expMapIntrinsic g hEnorm p) _).trans (B.right_inv hq)
  have h' := h a (B.inv q) hlt (B.hom.map_target hq) t ht
  dsimp only at h'
  rw [hexp] at h'
  exact h'

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [T2Space (TangentBundle I M)]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
  [metricTangentContinuity (I := I) (M := M)] in
private theorem cutoff_residual_of_eventuallyEq
    (g : SmoothRiemannianMetric I M) (p : M) (N : ℕ)
    (a : TangentSpace I p [⋀^Fin 2]→L[ℝ] ℝ) {χ e e' : M → ℝ} {q : M}
    (hχ : ∀ᶠ y in 𝓝 q, χ y = 1) (he : ∀ᶠ y in 𝓝 q, e y = e' y)
    (he' : ContMDiffAt I 𝓘(ℝ, ℝ) 2 e' q)
    (ha' : ∀ k ≤ N, ContMDiffAt I (I.prod 𝓘(ℝ, E [⋀^Fin 2]→L[ℝ] ℝ)) 2
      (fun y => (⟨y, radialHeatCoefficientSection g p k a y⟩ :
        TotalSpace (E [⋀^Fin 2]→L[ℝ] ℝ)
          (fun y : M => TangentSpace I y [⋀^Fin 2]→L[ℝ] ℝ))) q)
    {t : ℝ}
    (hres : deriv (fun s => bundleGaussianPolynomial (Module.finrank ℝ E) e'
          (fun j => radialHeatCoefficientSection g p j a) N s q) t -
        (rawBundleConnLap g ((LeviCivita g).alternating 2)
            (bundleGaussianPolynomial (Module.finrank ℝ E) e'
              (fun j => radialHeatCoefficientSection g p j a) N t) q -
          metricTwoFormCurvaturePotential g q
            (bundleGaussianPolynomial (Module.finrank ℝ E) e'
              (fun j => radialHeatCoefficientSection g p j a) N t q)) =
        (-((4 * Real.pi * t) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
          Real.exp (-e' q / (2 * t))) * t ^ N) •
          (rawBundleConnLap g ((LeviCivita g).alternating 2)
              (radialHeatCoefficientSection g p N a) q -
            metricTwoFormCurvaturePotential g q (radialHeatCoefficientSection g p N a q))) :
    deriv (fun s => bundleGaussianPolynomial (Module.finrank ℝ E) e
          (fun j y => χ y ^ 2 • radialHeatCoefficientSection g p j a y) N s q) t -
        (rawBundleConnLap g ((LeviCivita g).alternating 2)
            (bundleGaussianPolynomial (Module.finrank ℝ E) e
              (fun j y => χ y ^ 2 • radialHeatCoefficientSection g p j a y) N t) q -
          metricTwoFormCurvaturePotential g q
            (bundleGaussianPolynomial (Module.finrank ℝ E) e
              (fun j y => χ y ^ 2 • radialHeatCoefficientSection g p j a y) N t q)) =
        (-((4 * Real.pi * t) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
          Real.exp (-e q / (2 * t))) * t ^ N) •
          (rawBundleConnLap g ((LeviCivita g).alternating 2)
              (fun y => χ y ^ 2 • radialHeatCoefficientSection g p N a y) q -
            metricTwoFormCurvaturePotential g q
              (χ q ^ 2 • radialHeatCoefficientSection g p N a q)) := by
  have hA : ∀ k ≤ N, ∀ᶠ y in 𝓝 q, χ y ^ 2 • radialHeatCoefficientSection g p k a y =
      radialHeatCoefficientSection g p k a y := fun k _ => hχ.mono fun y hy => by
    rw [hy, one_pow, one_smul]
  exact bundleGaussianPolynomial_residual_of_eventuallyEq g ((LeviCivita g).alternating 2)
    (fun y => metricTwoFormCurvaturePotential g y) (Module.finrank ℝ E)
    (a := fun j y => χ y ^ 2 • radialHeatCoefficientSection g p j a y)
    (a' := fun j => radialHeatCoefficientSection g p j a) N he hA he' ha' hres

/-- Global geometric data for the cut-off radial Gaussian column at a fixed
centre: a cutoff `χ`, a global energy `e`, global coefficient forms, an open
set `W` with the exact last-source residual of the cut-off global-energy
polynomial, and a closed off-diagonal region on which `e` is bounded below. -/
theorem exists_radialGaussianColumnData
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm g) (p : M)
    (B : ExponentialInverseBranch g hEnorm p) (hB : (0 : E) ∈ B.hom.source) (N : ℕ)
    {U₀ : Set M} (hU₀ : IsOpen U₀) (hpU₀ : p ∈ U₀) :
    ∃ (χ e : M → ℝ) (W K₁ K₂ : Set M) (c : ℝ),
      ContMDiff I 𝓘(ℝ, ℝ) ∞ χ ∧ χ p = 1 ∧
      tsupport χ ⊆ U₀ ∩ (framedExpDiffeo g p).target ∧
      (∃ V : Set M, IsOpen V ∧ tsupport χ ⊆ V ∧ ∀ j ≤ N,
        ∀ a : TangentSpace I p [⋀^Fin 2]→L[ℝ] ℝ,
        ContMDiffOn I (I.prod 𝓘(ℝ, E [⋀^Fin 2]→L[ℝ] ℝ)) ∞
          (fun y => (⟨y, radialHeatCoefficientSection g p j a y⟩ :
            TotalSpace (E [⋀^Fin 2]→L[ℝ] ℝ)
              (fun y => TangentSpace I y [⋀^Fin 2]→L[ℝ] ℝ))) V) ∧
      (∀ a : TangentSpace I p [⋀^Fin 2]→L[ℝ] ℝ,
        ∃ β : ℕ → DifferentialForm I M 2, ∀ j ≤ N, ∀ y : M,
          β j y = χ y ^ 2 • radialHeatCoefficientSection g p j a y) ∧
      ContMDiff I 𝓘(ℝ, ℝ) ∞ e ∧ (∀ q, 0 ≤ e q) ∧ e p = 0 ∧
      (∀ y ∈ tsupport χ, e y = ‖(framedExpDiffeo g p).symm y‖ ^ 2 / 2) ∧
      IsOpen W ∧ IsClosed K₁ ∧ p ∈ K₁ ∧ K₁ ⊆ W ∧ IsClosed K₂ ∧ K₁ ∪ K₂ = Set.univ ∧
      0 < c ∧ (∀ q ∈ K₂, c ≤ e q) ∧ (∀ q ∈ W, χ q = 1) ∧
      ∀ (a : TangentSpace I p [⋀^Fin 2]→L[ℝ] ℝ), ∀ q ∈ W, ∀ s : ℝ, 0 < s →
        deriv (fun r => bundleGaussianPolynomial (Module.finrank ℝ E) e
            (fun j y => χ y ^ 2 • radialHeatCoefficientSection g p j a y) N r q) s -
          (rawBundleConnLap g ((LeviCivita g).alternating 2)
              (bundleGaussianPolynomial (Module.finrank ℝ E) e
                (fun j y => χ y ^ 2 • radialHeatCoefficientSection g p j a y) N s) q -
            metricTwoFormCurvaturePotential g q
              (bundleGaussianPolynomial (Module.finrank ℝ E) e
                (fun j y => χ y ^ 2 • radialHeatCoefficientSection g p j a y) N s q)) =
          (-((4 * Real.pi * s) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
            Real.exp (-e q / (2 * s))) * s ^ N) •
            (rawBundleConnLap g ((LeviCivita g).alternating 2)
                (fun y => χ y ^ 2 • radialHeatCoefficientSection g p N a y) q -
              metricTwoFormCurvaturePotential g q
                (χ q ^ 2 • radialHeatCoefficientSection g p N a q)) := by
  obtain ⟨r, hr, hres⟩ :=
    radialHeatCoefficientSection_finite_parametrix_residual_on_branch g hEnorm p B N
  obtain ⟨V, hV, hpV, hVcoef⟩ := finite_radial_smooth_domain g p N
  obtain ⟨hpdom, hinvp⟩ := branch_center B hB
  have hρ : 0 < expMapC2Radius g p := expMapC2Radius_pos g p
  have hopen (δ : ℝ) : IsOpen (B.dom ∩ B.inv ⁻¹' Metric.ball (0 : E) δ) :=
    B.inv_contMDiffOn.continuousOn.isOpen_inter_preimage B.hom.open_target Metric.isOpen_ball
  have hpball {δ : ℝ} (hδ : 0 < δ) : p ∈ B.dom ∩ B.inv ⁻¹' Metric.ball (0 : E) δ :=
    ⟨hpdom, by rw [mem_preimage, hinvp]; exact Metric.mem_ball_self hδ⟩
  have hpT : p ∈ (framedExpDiffeo g p).target := by
    simpa only [framedExp_zero] using
      (framedExpDiffeo g p).map_source (zero_mem_framedExp_source g p)
  let G₁ : Set M := (B.dom ∩ B.inv ⁻¹' Metric.ball (0 : E) (expMapC2Radius g p)) ∩
    (framedExpDiffeo g p).target
  have hG₁ : IsOpen G₁ := (hopen _).inter (framedExpDiffeo g p).open_target
  let G₀ : Set M := ((U₀ ∩ V) ∩ (B.dom ∩ B.inv ⁻¹' Metric.ball (0 : E) r)) ∩ G₁
  have hG₀ : IsOpen G₀ := ((hU₀.inter hV).inter (hopen r)).inter hG₁
  have hpG₀ : p ∈ G₀ := ⟨⟨⟨hpU₀, hpV⟩, hpball hr⟩, hpball hρ, hpT⟩
  obtain ⟨χ, hχ, hχc, hχ1, hχs, -⟩ := DifferentialGeometry.Analysis.exists_mfd_bump
    (I := I) isCompact_singleton hG₀ (singleton_subset_iff.mpr hpG₀)
  obtain ⟨ψ, hψ, -, hψ1, hψs, hψr⟩ := DifferentialGeometry.Analysis.exists_mfd_bump
    (I := I) hχc.isCompact hG₁ (hχs.trans inter_subset_right)
  have hχnhds : ∀ᶠ y in 𝓝 p, χ y = 1 := by
    have h : χ =ᶠ[𝓝 p] 1 := by simpa only [nhdsSet_singleton] using hχ1
    filter_upwards [h] with y hy
    simpa only [Pi.one_apply] using hy
  have hχp : χ p = 1 := hχnhds.self_of_nhds
  have hpW : p ∈ interior {y | χ y = 1} := mem_interior_iff_mem_nhds.mpr hχnhds
  have hWsub : interior {y | χ y = 1} ⊆ {y | χ y = 1} := interior_subset
  have hW1 : ∀ q ∈ interior {y | χ y = 1}, χ q = 1 := fun q hq => hWsub hq
  have hWts : interior {y | χ y = 1} ⊆ tsupport χ := fun q hq =>
    subset_tsupport χ (by rw [Function.mem_support, hW1 q hq]; exact one_ne_zero)
  have hψts : ∀ y ∈ tsupport χ, ψ y = 1 := fun y hy => by
    have h := hψ1.self_of_nhdsSet hy
    simpa only [Pi.one_apply] using h
  have hbe : ∀ q ∈ G₁, branchEnergy g B q = ‖(framedExpDiffeo g p).symm q‖ ^ 2 / 2 :=
    fun q hq => branchEnergy_eq_framed_norm_sq B hq.1.1 (mem_ball_zero_iff.mp hq.1.2)
  have hbe0 : ∀ q ∈ G₁, 0 ≤ branchEnergy g B q := fun q hq => by
    rw [hbe q hq]
    positivity
  have he : ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun q => ψ q * branchEnergy g B q + (1 - ψ q)) :=
    contMDiff_cutoff_interpolation hG₁ hψ hψs
      ((contMDiffOn_branchEnergy B).mono fun q hq => hq.1.1)
  have hets : ∀ y ∈ tsupport χ,
      ψ y * branchEnergy g B y + (1 - ψ y) = branchEnergy g B y := fun y hy => by
    rw [hψts y hy]
    ring
  have hψ01 : ∀ q, 0 ≤ ψ q ∧ ψ q ≤ 1 := fun q => hψr (mem_range_self q)
  have he_out : ∀ q, q ∉ tsupport ψ → ψ q * branchEnergy g B q + (1 - ψ q) = 1 :=
    fun q hq => by
      rw [image_eq_zero_of_notMem_tsupport hq]
      ring
  have he0 : ∀ q, 0 ≤ ψ q * branchEnergy g B q + (1 - ψ q) := fun q => by
    by_cases hq : q ∈ tsupport ψ
    · exact interpolation_nonneg (hψ01 q).1 (hψ01 q).2 (hbe0 q (hψs hq))
    · rw [he_out q hq]
      exact zero_le_one
  have hep : ψ p * branchEnergy g B p + (1 - ψ p) = 0 := by
    rw [hets p (hWts hpW)]
    exact branchEnergy_center B hB
  have hezero : ∀ q, ψ q * branchEnergy g B q + (1 - ψ q) = 0 → q = p := fun q hq0 => by
    by_cases hq : q ∈ tsupport ψ
    · have hG := hψs hq
      have h3 : branchEnergy g B q = 0 :=
        interpolation_eq_zero (hψ01 q).1 (hψ01 q).2 (hbe0 q hG) hq0
      rw [hbe q hG] at h3
      have h4 : (framedExpDiffeo g p).symm q = 0 := by
        have h : ‖(framedExpDiffeo g p).symm q‖ ^ 2 = 0 := by linarith
        exact norm_eq_zero.mp ((pow_eq_zero_iff two_ne_zero).mp h)
      have h5 : framedExpDiffeo g p ((framedExpDiffeo g p).symm q) = q :=
        (framedExpDiffeo g p).right_inv hG.2
      rw [h4, framedExp_zero] at h5
      exact h5.symm
    · rw [he_out q hq] at hq0
      exact absurd hq0 one_ne_zero
  have : LocallyCompactSpace H := I.locallyCompactSpace
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace H M
  obtain ⟨L, hL, hpL, hLW⟩ := exists_compact_between isCompact_singleton
    (isOpen_interior : IsOpen (interior {y | χ y = 1})) (singleton_subset_iff.mpr hpW)
  have hpLi : p ∈ interior L := hpL (mem_singleton p)
  have hK₂ : IsClosed (interior L)ᶜ := isOpen_interior.isClosed_compl
  have hcover : L ∪ (interior L)ᶜ = univ := eq_univ_of_forall fun q => by
    by_cases h : q ∈ interior L
    · exact Or.inl (interior_subset h)
    · exact Or.inr h
  have hc : ∃ c : ℝ, 0 < c ∧
      ∀ q ∈ (interior L)ᶜ, c ≤ ψ q * branchEnergy g B q + (1 - ψ q) := by
    rcases (interior L)ᶜ.eq_empty_or_nonempty with hempty | hne
    · exact ⟨1, one_pos, fun q hq => by
        rw [hempty] at hq
        exact absurd hq (notMem_empty q)⟩
    · obtain ⟨q₀, hq₀, hmin⟩ := hK₂.isCompact.exists_isMinOn hne he.continuous.continuousOn
      refine ⟨_, lt_of_le_of_ne (he0 q₀) fun h => hq₀ ?_, fun q hq => isMinOn_iff.mp hmin q hq⟩
      rw [hezero q₀ h.symm]
      exact hpLi
  obtain ⟨c, hc0, hcK⟩ := hc
  refine ⟨χ, fun q => ψ q * branchEnergy g B q + (1 - ψ q), interior {y | χ y = 1}, L,
    (interior L)ᶜ, c, hχ, hχp, ?_, ⟨V, hV, ?_, hVcoef⟩, ?_, he, he0, hep, ?_,
    isOpen_interior, hL.isClosed, interior_subset hpLi, hLW, hK₂, hcover, hc0, hcK, hW1, ?_⟩
  · exact fun y hy => ⟨(hχs hy).1.1.1, (hχs hy).2.2⟩
  · exact fun y hy => (hχs hy).1.1.2
  · exact fun a => exists_radial_cutoff_sq_forms g p N hV hVcoef χ hχ
      (fun y hy => (hχs hy).1.1.2) a
  · exact fun y hy => (hets y hy).trans (hbe y (hχs hy).2)
  · intro a q hq s hs
    have hq0 := hχs (hWts hq)
    have hqdom : q ∈ B.dom := hq0.1.2.1
    have hχq : ∀ᶠ y in 𝓝 q, χ y = 1 :=
      Filter.eventually_of_mem (isOpen_interior.mem_nhds hq) fun y hy => hW1 y hy
    have heq : ∀ᶠ y in 𝓝 q,
        ψ y * branchEnergy g B y + (1 - ψ y) = branchEnergy g B y :=
      Filter.eventually_of_mem (isOpen_interior.mem_nhds hq) fun y hy => hets y (hWts hy)
    have he' : ContMDiffAt I 𝓘(ℝ, ℝ) 2 (branchEnergy g B) q :=
      ((contMDiffOn_branchEnergy B q hqdom).contMDiffAt
        (B.hom.open_target.mem_nhds hqdom)).of_le (by simp)
    have ha' : ∀ k ≤ N, ContMDiffAt I (I.prod 𝓘(ℝ, E [⋀^Fin 2]→L[ℝ] ℝ)) 2
        (fun y => (⟨y, radialHeatCoefficientSection g p k a y⟩ :
          TotalSpace (E [⋀^Fin 2]→L[ℝ] ℝ)
            (fun y : M => TangentSpace I y [⋀^Fin 2]→L[ℝ] ℝ))) q := fun k hk =>
      ((hVcoef k hk a).contMDiffAt (hV.mem_nhds hq0.1.1.2)).of_le (by simp)
    exact cutoff_residual_of_eventuallyEq g p N a hχq heq he' ha'
      (hres a q hqdom (mem_ball_zero_iff.mp hq0.1.2.2) s hs)

end Geometry

end IndexTheory
