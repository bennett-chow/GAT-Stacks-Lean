import IndexTheory.Analysis.JointCoefficientCentreAgreement
import IndexTheory.Analysis.JointRadialHeatCoefficientResidual
import IndexTheory.Analysis.JointRadialColumnExpansion
import IndexTheory.Analysis.TwoFormHeatSignatureOfColumnExpansion

/-! # The centre-uniform column expansion and the de Rham signature formula

* `exists_uniform_twoFormHeatKernel_radial_column_expansion`: on a compact oriented
  Riemannian four-manifold, near every centre the diagonal columns of the two-form heat
  kernel agree with the Gaussian-normalized radial parametrix column of order six up to
  `A * t`, uniformly on a neighbourhood, with the radial coefficients bounded by `A`.
* `deRham_signature_eq_integral_metricSignatureDensity4`: the signature of the de Rham
  wedge pairing on a closed oriented Riemannian four-manifold is the integral of the
  signature curvature density.

Glue between the joint coefficient package (supplied-coordinate coefficients on a common
diagonal inverse branch, with their exact uncut Gaussian residual), the centre agreement
of those coefficients with the actual radial coefficients, and the abstract centre-uniform
column expansion.

Implementation note. The joint package is elaborated with the norm of the Riemannian
bundle structure on the tangent fibres, the abstract column expansion with the model norm.
The only norm-dependent constant crossing between the two is `bundleGaussianPolynomial`;
its residual identity is therefore passed through the `Prop`-valued wrapper `ResidualE`,
declared while the model norm is an instance, and converted in one small lemma.
-/
noncomputable section
open Bundle Manifold Set Filter DifferentialGeometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Exponential
open DifferentialGeometry.Geometry.Riemannian.Variation
open DifferentialGeometry.Analysis.HeatEquation
open scoped Manifold ContDiff Topology

namespace IndexTheory.Analysis

section JointPackage
variable {E : Type*} [normE : NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [T2Space (TangentBundle I M)]

private instance columnTangentFiberBundle : FiberBundle E (TangentSpace I : M → Type _) :=
  TangentSpace.fiberBundle (I := I) (M := M)

private instance columnTangentVectorBundle : VectorBundle ℝ E (TangentSpace I : M → Type _) :=
  TangentSpace.vectorBundle (I := I) (M := M)

private instance columnTangentSmoothVectorBundle :
    ContMDiffVectorBundle ∞ E (TangentSpace I : M → Type _) I := by
  have h : IsManifold I ∞ M := inferInstance
  have : IsManifold I (∞ + 1) M := h
  exact TangentBundle.contMDiffVectorBundle (I := I) (M := M)

private local instance columnModelFormFinite (k : ℕ) :
    FiniteDimensional ℝ (E [⋀^Fin k]→L[ℝ] ℝ) :=
  (ContinuousAlternatingMap.elementaryCovectorBasis (k := k)
    (Module.finBasis ℝ E)).finiteDimensional_of_finite

private local instance columnModelFormTotalSpace (k : ℕ) :
    TopologicalSpace (TotalSpace (E [⋀^Fin k]→L[ℝ] ℝ)
      (Trivial M (E [⋀^Fin k]→L[ℝ] ℝ))) :=
  Trivial.topologicalSpace M (E [⋀^Fin k]→L[ℝ] ℝ)

private local instance columnModelFormFiberBundle (k : ℕ) :
    FiberBundle (E [⋀^Fin k]→L[ℝ] ℝ) (Trivial M (E [⋀^Fin k]→L[ℝ] ℝ)) :=
  Trivial.fiberBundle M (E [⋀^Fin k]→L[ℝ] ℝ)

private local instance columnModelFormVectorBundle (k : ℕ) :
    VectorBundle ℝ (E [⋀^Fin k]→L[ℝ] ℝ) (Trivial M (E [⋀^Fin k]→L[ℝ] ℝ)) :=
  Trivial.vectorBundle ℝ M (E [⋀^Fin k]→L[ℝ] ℝ)

private local instance columnCompleteModel : CompleteSpace E := FiniteDimensional.complete ℝ E

private abbrev actualCov (g : SmoothRiemannianMetric I M) := (LeviCivita g).alternating 2
private abbrev actualPotential (g : SmoothRiemannianMetric I M) :=
  metricTwoFormCurvaturePotential g

/-- The finite Gaussian polynomial of two-form sections, with the model norm on the fibres. -/
private abbrev gaussPolyE (d : ℝ) (en : M → ℝ)
    (A : ℕ → ∀ q : M, TangentSpace I q [⋀^Fin 2]→L[ℝ] ℝ) (N : ℕ) (s : ℝ) :
    ∀ q : M, TangentSpace I q [⋀^Fin 2]→L[ℝ] ℝ :=
  bundleGaussianPolynomial d en A N s

/-- The exact last-source residual identity of a finite two-form Gaussian polynomial at a
point and a time, with the model norm on the fibres. -/
private def ResidualE (g : SmoothRiemannianMetric I M) (d : ℝ) (en : M → ℝ)
    (A : ℕ → ∀ q : M, TangentSpace I q [⋀^Fin 2]→L[ℝ] ℝ) (N : ℕ) (s : ℝ) (q : M) : Prop :=
  deriv (fun r => bundleGaussianPolynomial d en A N r q) s -
      (rawBundleConnLap g ((LeviCivita g).alternating 2) (bundleGaussianPolynomial d en A N s) q -
        metricTwoFormCurvaturePotential g q (bundleGaussianPolynomial d en A N s q)) =
    (-((4 * Real.pi * s) ^ (-d / 2) * Real.exp (-en q / (2 * s))) * s ^ N) •
      (rawBundleConnLap g ((LeviCivita g).alternating 2) (A N) q -
        metricTwoFormCurvaturePotential g q (A N q))

attribute [-instance] DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedSpace
variable [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

/-- The joint coefficients of the common branch, as a family in the centre. -/
private abbrev jointC (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm g) {c : M}
    (B : DiagonalInverseBranch g hEnorm c)
    (e : Bundle.Trivialization E (π E (TangentSpace I : M → Type _))) [MemTrivializationAtlas e]
    (T : M → ∀ q : M, (E [⋀^Fin 2]→L[ℝ] ℝ) ≃L[ℝ] (TangentSpace I q [⋀^Fin 2]→L[ℝ] ℝ))
    (p : M) (a : E [⋀^Fin 2]→L[ℝ] ℝ) (n : ℕ) : ∀ q : M, TangentSpace I q [⋀^Fin 2]→L[ℝ] ℝ :=
  bundleHeatCoefficientInCoordinates (F := E [⋀^Fin 2]→L[ℝ] ℝ)
    (V := fun q : M => TangentSpace I q [⋀^Fin 2]→L[ℝ] ℝ)
    g (actualCov g) (actualPotential g)
    (fun v => expMapIntrinsic g hEnorm p (e.symmL ℝ p v))
    (fun q => (e (B.inv (p, q))).2)
    (fun v => paramDensity g (fun v => expMapIntrinsic g hEnorm p (e.symmL ℝ p v)) v /
      paramDensity g (fun v => expMapIntrinsic g hEnorm p (e.symmL ℝ p v)) 0)
    (T p) a n

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [I.Boundaryless]
  [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M] [T2Space (TangentBundle I M)] [PseudoEMetricSpace M]
  [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] in
private theorem gaussPoly_eq_gaussPolyE (d : ℝ) (en : M → ℝ)
    (A : ℕ → ∀ q : M, TangentSpace I q [⋀^Fin 2]→L[ℝ] ℝ) (N : ℕ) :
    bundleGaussianPolynomial (V := fun q : M => TangentSpace I q [⋀^Fin 2]→L[ℝ] ℝ)
      d en A N = gaussPolyE d en A N := rfl

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [SigmaCompactSpace M]
  [T2Space (TangentBundle I M)]
  [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] in
private theorem residualE_of_raw (g : SmoothRiemannianMetric I M) (d : ℝ) (en : M → ℝ)
    (A : ℕ → ∀ q : M, TangentSpace I q [⋀^Fin 2]→L[ℝ] ℝ) (N : ℕ) (s : ℝ) (q : M)
    (h : deriv (fun r => bundleGaussianPolynomial
          (V := fun q : M => TangentSpace I q [⋀^Fin 2]→L[ℝ] ℝ) d en A N r q) s -
        (rawBundleConnLap g (actualCov g) (bundleGaussianPolynomial
            (V := fun q : M => TangentSpace I q [⋀^Fin 2]→L[ℝ] ℝ) d en A N s) q -
          actualPotential g q (bundleGaussianPolynomial
            (V := fun q : M => TangentSpace I q [⋀^Fin 2]→L[ℝ] ℝ) d en A N s q)) =
      (-((4 * Real.pi * s) ^ (-d / 2) * Real.exp (-en q / (2 * s))) * s ^ N) •
        (rawBundleConnLap g (actualCov g) (A N) q - actualPotential g q (A N q))) :
    ResidualE g d en A N s q := by
  rw [gaussPoly_eq_gaussPolyE] at h
  exact h

/-- From the clauses of the joint residual package: on a smaller open neighbourhood of
`(c, c)` the joint coefficients form an abstract jointly smooth family with the exact uncut
residual and with the actual radial coefficients as centre values. -/
private theorem exists_abstract_joint_coefficients
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm g) {c : M}
    (B : DiagonalInverseBranch g hEnorm c)
    (e : Bundle.Trivialization E (π E (TangentSpace I : M → Type _)))
    [MemTrivializationAtlas e] (hce : c ∈ e.baseSet)
    (f : Bundle.Trivialization (E [⋀^Fin 2]→L[ℝ] ℝ)
      (π (E [⋀^Fin 2]→L[ℝ] ℝ) (fun p : M => TangentSpace I p [⋀^Fin 2]→L[ℝ] ℝ)))
    [MemTrivializationAtlas f]
    {D : Set (M × M)} (hD : IsOpen D) (hcD : (c, c) ∈ D) (hDB : D ⊆ B.dom)
    (hDf : ∀ z ∈ D, z.1 ∈ f.baseSet)
    (T : M → ∀ q : M, (E [⋀^Fin 2]→L[ℝ] ℝ) ≃L[ℝ] (TangentSpace I q [⋀^Fin 2]→L[ℝ] ℝ))
    (hgerm : ∀ p : M, (p, p) ∈ D → ∀ᶠ q in 𝓝 p, ∀ a : E [⋀^Fin 2]→L[ℝ] ℝ,
      T p q a = radialTransportAlternatingSection g p (f.symmL ℝ p a) q)
    (hsm : ∀ j : ℕ, ContMDiffOn ((I.prod 𝓘(ℝ, E [⋀^Fin 2]→L[ℝ] ℝ)).prod I)
      (I.prod 𝓘(ℝ, E [⋀^Fin 2]→L[ℝ] ℝ)) ∞
      (fun z : (M × (E [⋀^Fin 2]→L[ℝ] ℝ)) × M =>
        (⟨z.2, jointC g hEnorm B e T z.1.1 z.1.2 j z.2⟩ :
          TotalSpace (E [⋀^Fin 2]→L[ℝ] ℝ) (fun q => TangentSpace I q [⋀^Fin 2]→L[ℝ] ℝ)))
      {z | (z.1.1, z.2) ∈ D})
    (hres : ∀ z ∈ D, ∀ (a : E [⋀^Fin 2]→L[ℝ] ℝ) (N : ℕ) (s : ℝ), 0 < s →
      deriv (fun r => bundleGaussianPolynomial
          (V := fun q : M => TangentSpace I q [⋀^Fin 2]→L[ℝ] ℝ) (Module.finrank ℝ E)
          (branchEnergy g (B.fixed z.1)) (jointC g hEnorm B e T z.1 a) N r z.2) s -
        (rawBundleConnLap g (actualCov g) (bundleGaussianPolynomial
            (V := fun q : M => TangentSpace I q [⋀^Fin 2]→L[ℝ] ℝ) (Module.finrank ℝ E)
            (branchEnergy g (B.fixed z.1)) (jointC g hEnorm B e T z.1 a) N s) z.2 -
          actualPotential g z.2 (bundleGaussianPolynomial
            (V := fun q : M => TangentSpace I q [⋀^Fin 2]→L[ℝ] ℝ) (Module.finrank ℝ E)
            (branchEnergy g (B.fixed z.1)) (jointC g hEnorm B e T z.1 a) N s z.2)) =
      (-((4 * Real.pi * s) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
        Real.exp (-branchEnergy g (B.fixed z.1) z.2 / (2 * s))) * s ^ N) •
        (rawBundleConnLap g (actualCov g) (jointC g hEnorm B e T z.1 a N) z.2 -
          actualPotential g z.2 (jointC g hEnorm B e T z.1 a N z.2))) :
    ∃ D' : Set (M × M), IsOpen D' ∧ (c, c) ∈ D' ∧ D' ⊆ B.dom ∧
      (∀ z ∈ D', z.1 ∈ f.baseSet) ∧
      ∃ C : M → (E [⋀^Fin 2]→L[ℝ] ℝ) → ℕ → ∀ q : M, TangentSpace I q [⋀^Fin 2]→L[ℝ] ℝ,
        (∀ j : ℕ, ContMDiffOn ((I.prod 𝓘(ℝ, E [⋀^Fin 2]→L[ℝ] ℝ)).prod I)
          (I.prod 𝓘(ℝ, E [⋀^Fin 2]→L[ℝ] ℝ)) ∞
          (fun z : (M × (E [⋀^Fin 2]→L[ℝ] ℝ)) × M =>
            (⟨z.2, C z.1.1 z.1.2 j z.2⟩ :
              TotalSpace (E [⋀^Fin 2]→L[ℝ] ℝ) (fun q => TangentSpace I q [⋀^Fin 2]→L[ℝ] ℝ)))
          {z | (z.1.1, z.2) ∈ D'}) ∧
        (∀ z ∈ D', ∀ (a : E [⋀^Fin 2]→L[ℝ] ℝ) (N : ℕ) (s : ℝ), 0 < s →
          ResidualE g (Module.finrank ℝ E) (branchEnergy g (B.fixed z.1)) (C z.1 a) N s z.2) ∧
        (∀ p : M, (p, p) ∈ D' → ∀ (a : E [⋀^Fin 2]→L[ℝ] ℝ) (j : ℕ),
          C p a j p = radialHeatCoefficientSection g p j (f.symmL ℝ p a) p) := by
  let Z : Set M := (zeroSection E (TangentSpace I)) ⁻¹' B.hom.source
  have hZ : IsOpen Z := B.hom.open_source.preimage
    (Bundle.contMDiff_zeroSection (IB := I) (F := E) (n := ∞) ℝ (TangentSpace I)).continuous
  have hcZ : c ∈ Z := B.zero_mem
  let D' : Set (M × M) := D ∩ ((Z ∩ e.baseSet) ×ˢ univ)
  have hD' : IsOpen D' := hD.inter ((hZ.inter e.open_baseSet).prod isOpen_univ)
  refine ⟨D', hD', ⟨hcD, ⟨hcZ, hce⟩, mem_univ _⟩, fun z hz => hDB hz.1,
    fun z hz => hDf z hz.1, jointC g hEnorm B e T, fun j => (hsm j).mono fun z hz => hz.1,
    ?_, ?_⟩
  · intro z hz a N s hs
    exact residualE_of_raw g _ _ _ N s z.2 (hres z hz.1 a N s hs)
  · intro p hp a j
    have hp0 : (0 : E) ∈ (B.fixed p).hom.source := hp.2.1.1
    exact (IndexTheory.bundleHeatCoefficientInCoordinates_diagonalBranch_eventuallyEq (p := p) g
      hEnorm B e f hp.2.1.2 (hDf (p, p) hp.1) hp0 (T p) (hgerm p hp.1) a j).self_of_nhds

/-- The abstract family for the actual joint coefficients of the standard diagonal branch,
the tangent trivialization and the two-form trivialization at the base point. -/
private theorem exists_abstract_actual_joint_coefficients
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm g) (c : M) :
    ∃ D' : Set (M × M), IsOpen D' ∧ (c, c) ∈ D' ∧
      D' ⊆ (standardDiagonalInverseBranch g hEnorm c).dom ∧
      (∀ z ∈ D', z.1 ∈ (trivializationAt (E [⋀^Fin 2]→L[ℝ] ℝ)
        (fun p : M => TangentSpace I p [⋀^Fin 2]→L[ℝ] ℝ) c).baseSet) ∧
      ∃ C : M → (E [⋀^Fin 2]→L[ℝ] ℝ) → ℕ → ∀ q : M, TangentSpace I q [⋀^Fin 2]→L[ℝ] ℝ,
        (∀ j : ℕ, ContMDiffOn ((I.prod 𝓘(ℝ, E [⋀^Fin 2]→L[ℝ] ℝ)).prod I)
          (I.prod 𝓘(ℝ, E [⋀^Fin 2]→L[ℝ] ℝ)) ∞
          (fun z : (M × (E [⋀^Fin 2]→L[ℝ] ℝ)) × M =>
            (⟨z.2, C z.1.1 z.1.2 j z.2⟩ :
              TotalSpace (E [⋀^Fin 2]→L[ℝ] ℝ) (fun q => TangentSpace I q [⋀^Fin 2]→L[ℝ] ℝ)))
          {z | (z.1.1, z.2) ∈ D'}) ∧
        (∀ z ∈ D', ∀ (a : E [⋀^Fin 2]→L[ℝ] ℝ) (N : ℕ) (s : ℝ), 0 < s →
          ResidualE g (Module.finrank ℝ E)
            (branchEnergy g ((standardDiagonalInverseBranch g hEnorm c).fixed z.1))
            (C z.1 a) N s z.2) ∧
        (∀ p : M, (p, p) ∈ D' → ∀ (a : E [⋀^Fin 2]→L[ℝ] ℝ) (j : ℕ),
          C p a j p = radialHeatCoefficientSection g p j
            ((trivializationAt (E [⋀^Fin 2]→L[ℝ] ℝ)
              (fun p : M => TangentSpace I p [⋀^Fin 2]→L[ℝ] ℝ) c).symmL ℝ p a) p) := by
  obtain ⟨D, hD, hcD, hDB, hDf, T, -, -, hgerm, -, -, hsm, -, -, -, -, hR⟩ :=
    exists_radial_alternating_heat_coefficients_joint_residual g hEnorm c
      (standardDiagonalInverseBranch g hEnorm c) (trivializationAt E (TangentSpace I) c)
      (mem_baseSet_trivializationAt E (TangentSpace I) c) 2
      (trivializationAt (E [⋀^Fin 2]→L[ℝ] ℝ) (fun p : M => TangentSpace I p [⋀^Fin 2]→L[ℝ] ℝ) c)
      (mem_baseSet_trivializationAt _ _ c) (actualPotential g) (actualPotential g).contMDiff
  exact exists_abstract_joint_coefficients g hEnorm _ _
    (mem_baseSet_trivializationAt E (TangentSpace I) c) _ hD hcD hDB hDf T hgerm hsm hR

end JointPackage

section Branch
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Geometry.Curvature

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [T2Space (TangentBundle I M)]
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable [RiemannianBundle (fun x : M => TangentSpace I x)]
  [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
private abbrev columnTangentContinuity :=
  IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)
variable [columnTangentContinuity (I := I) (M := M)]
attribute [local instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
private local instance branchCompleteModel : CompleteSpace E := FiniteDimensional.complete ℝ E
private local instance branchTwoFormFinite (x : M) :
    FiniteDimensional ℝ (TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) :=
  (ContinuousAlternatingMap.elementaryCovectorBasis (k := 2)
    (Module.finBasis ℝ (TangentSpace I x))).finiteDimensional_of_finite
private local instance branchMeasurable : MeasurableSpace M := borel M
private local instance branchBorel : BorelSpace M := ⟨rfl⟩

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [CompactSpace M]
  [T2Space (TangentBundle I M)] [RiemannianBundle (fun x : M => TangentSpace I x)]
  [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
  [columnTangentContinuity (I := I) (M := M)] in
private theorem residualE_iff (g : SmoothRiemannianMetric I M) (d : ℝ) (en : M → ℝ)
    (A : ℕ → ∀ q : M, TangentSpace I q [⋀^Fin 2]→L[ℝ] ℝ) (N : ℕ) (s : ℝ) (q : M) :
    ResidualE g d en A N s q ↔
      deriv (fun r => bundleGaussianPolynomial d en A N r q) s -
          (rawBundleConnLap g ((LeviCivita g).alternating 2)
              (bundleGaussianPolynomial d en A N s) q -
            metricTwoFormCurvaturePotential g q (bundleGaussianPolynomial d en A N s q)) =
        (-((4 * Real.pi * s) ^ (-d / 2) * Real.exp (-en q / (2 * s))) * s ^ N) •
          (rawBundleConnLap g ((LeviCivita g).alternating 2) (A N) q -
            metricTwoFormCurvaturePotential g q (A N q)) := Iff.rfl

/-- **Centre-uniform column expansion for the actual coefficients (Riemannian instance
form).** For every centre `c` there are a neighbourhood `U` of `c` and a constant `A` such
that for every `p ∈ U` and every two-covector `b` at `p` of squared tensor norm at most two,
the radial heat coefficients `U_j b (p)`, `j ≤ 6`, are bounded by `A`, and the diagonal
heat-kernel column `K(t, p, p) b` differs from `(4πt)^(-2) Σ_{j ≤ 6} t^j U_j b (p)` by at
most `A * t` in the fibre metric, for `0 < t ≤ 1`. -/
theorem exists_uniform_twoFormHeatKernel_radial_column_expansion_of_isMetricNorm
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4) (hEnorm : IsMetricNorm g)
    (c : M) :
    ∃ U : Set M, IsOpen U ∧ c ∈ U ∧ ∃ A : ℝ, 0 ≤ A ∧
      ∀ p ∈ U, ∀ b : TangentSpace I p [⋀^Fin 2]→L[ℝ] ℝ,
        (twoFormMetricData g p).inner b b ≤ 2 →
        (∀ j ≤ 6, (twoFormMetricData g p).inner (radialHeatCoefficientSection g p j b p)
            (radialHeatCoefficientSection g p j b p) ≤ A ^ 2) ∧
        ∀ (t : ℝ) (ht : 0 < t), t ≤ 1 →
          (twoFormMetricData g p).inner
            (twoFormHeatKernel g o t ht p p b -
              ((4 * Real.pi * t) ^ (-(4 : ℝ) / 2)) •
                ∑ j ∈ Finset.range (6 + 1), t ^ j • radialHeatCoefficientSection g p j b p)
            (twoFormHeatKernel g o t ht p p b -
              ((4 * Real.pi * t) ^ (-(4 : ℝ) / 2)) •
                ∑ j ∈ Finset.range (6 + 1), t ^ j • radialHeatCoefficientSection g p j b p)
            ≤ (A * t) ^ 2 := by
  obtain ⟨D, hD, hcD, hDB, hDf, C, hC, hR, hagree⟩ :=
    exists_abstract_actual_joint_coefficients g hEnorm c
  exact exists_uniform_twoFormHeatKernel_diagonal_radial_column_expansion g o hEnorm
    (standardDiagonalInverseBranch g hEnorm c) hD hcD hDB C hC
    (fun z hz a N s hs => (residualE_iff g _ _ _ N s z.2).mp (hR z hz a N s hs)) _ hDf hagree
    6 le_rfl

end Branch

section Adapter
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

omit [FiniteDimensional ℝ E] [I.Boundaryless] in
/-- Instance adapter (as in `IndexTheory.Analysis.RadialHeatColumnExpansion`, where it is
private): a statement about a smooth Riemannian metric on a compact manifold may be proved
with the Riemannian bundle structure, the Riemannian distance and its completeness available
as instances. -/
private theorem columnExpansion_of_riemannianBundle_instances
    (g : SmoothRiemannianMetric I M) {motive : Prop}
    (h : ∀ [RiemannianBundle (fun x : M => TangentSpace I x)] [PseudoEMetricSpace M]
      [IsRiemannianManifold I M] [CompleteSpace M]
      [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)],
      IsMetricNorm g → motive) : motive := by
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle E (TangentSpace I : M → Type _) :=
    ⟨⟨g.inner, g.contMDiff.continuous, by intro x v w; rfl⟩⟩
  let : PseudoEMetricSpace M := PseudoEMetricSpace.ofRiemannianMetric I M
  let : CompleteSpace M := inferInstance
  have hEnorm : IsMetricNorm g := isMetricNorm_of_riemannianBundle g
  exact h hEnorm

end Adapter

section Plain
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Geometry.Curvature

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]

/-- **Centre-uniform column expansion of the two-form heat kernel.** On a compact oriented
Riemannian four-manifold, every centre `c` has a neighbourhood `U` and a constant `A` such
that for every `p ∈ U` and every two-covector `b` at `p` of squared tensor norm at most two,
the radial heat coefficients `U_j b (p)`, `j ≤ 6`, are bounded by `A`, and the diagonal
heat-kernel column `K(t, p, p) b` differs from `(4πt)^(-2) Σ_{j ≤ 6} t^j U_j b (p)` by at
most `A * t` in the fibre metric, for `0 < t ≤ 1`. -/
theorem exists_uniform_twoFormHeatKernel_radial_column_expansion
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4) (c : M) :
    ∃ U : Set M, IsOpen U ∧ c ∈ U ∧ ∃ A : ℝ, 0 ≤ A ∧
      ∀ p ∈ U, ∀ b : TangentSpace I p [⋀^Fin 2]→L[ℝ] ℝ,
        (twoFormMetricData g p).inner b b ≤ 2 →
        (∀ j ≤ 6, (twoFormMetricData g p).inner (radialHeatCoefficientSection g p j b p)
            (radialHeatCoefficientSection g p j b p) ≤ A ^ 2) ∧
        ∀ (t : ℝ) (ht : 0 < t), t ≤ 1 →
          (twoFormMetricData g p).inner
            (twoFormHeatKernel g o t ht p p b -
              ((4 * Real.pi * t) ^ (-(4 : ℝ) / 2)) •
                ∑ j ∈ Finset.range (6 + 1), t ^ j • radialHeatCoefficientSection g p j b p)
            (twoFormHeatKernel g o t ht p p b -
              ((4 * Real.pi * t) ^ (-(4 : ℝ) / 2)) •
                ∑ j ∈ Finset.range (6 + 1), t ^ j • radialHeatCoefficientSection g p j b p)
            ≤ (A * t) ^ 2 := by
  have : NeZero (Module.finrank ℝ E) := ⟨by rw [o.dimension_eq]; decide⟩
  exact columnExpansion_of_riemannianBundle_instances g fun hEnorm =>
    exists_uniform_twoFormHeatKernel_radial_column_expansion_of_isMetricNorm g o hEnorm c

end Plain

section Signature
open MeasureTheory DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Geometry.Curvature

variable {M : Type} [TopologicalSpace M] [ChartedSpace Euclidean4 M]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ M] [CompactSpace M] [T2Space M]

private local instance signatureMeasurable : MeasurableSpace M := borel M
private local instance signatureBorel : BorelSpace M := ⟨rfl⟩

/-- **The Hirzebruch signature formula in de Rham form.** On a closed oriented Riemannian
four-manifold, the signature of the wedge pairing on de Rham two-forms equals the integral
of the signature curvature density. -/
theorem deRham_signature_eq_integral_metricSignatureDensity4
    (g : SmoothRiemannianMetric 𝓘(ℝ, Euclidean4) M)
    (o : ManifoldOrientation 𝓘(ℝ, Euclidean4) M 4) :
    (sigPos (LinearMap.BilinMap.toQuadraticMap (deRhamTwoFormPairing g o)) : ℝ) -
        (sigNeg (LinearMap.BilinMap.toQuadraticMap (deRhamTwoFormPairing g o)) : ℝ) =
      ∫ x, metricSignatureDensity4 g o x
        ∂riemannianVolumeMeasure (I := 𝓘(ℝ, Euclidean4)) (M := M) g :=
  deRham_signature_eq_integral_metricSignatureDensity4_of_uniform_column_expansion g o 6
    (by norm_num) fun c => exists_uniform_twoFormHeatKernel_radial_column_expansion g o c

end Signature

end IndexTheory.Analysis
