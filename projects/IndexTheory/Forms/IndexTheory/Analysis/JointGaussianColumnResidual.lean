import IndexTheory.Geometry.RadialGaussianColumnData
import IndexTheory.Geometry.JointGaussianColumnData

/-! # The exact residual of the cut-off joint Gaussian column near the diagonal

This is the centre-uniform version of the residual clause of
`exists_radialGaussianColumnData`. The raw heat residual of a Gaussian column
with energy `e` and two-form coefficients `β k` is

`P' s q - (rawBundleConnLap (P s) q - K q (P s q))`,

where `P s = bundleGaussianPolynomial d e β N s`, `K` is the two-form curvature
potential and `P' s q` is the explicit fibrewise time derivative of `P`.

* `gaussianColumn_cutoff_rawResidual_of_eventuallyEq`: at a point where the
  cutoff `χ` is locally one and the energy `e` locally agrees with a `C²`
  energy `e₀`, the raw residual of the cut-off column with coefficients
  `χ² • b k` and energy `e` is its last source term as soon as the uncut
  column with coefficients `b k` and energy `e₀` has that exact residual.
* `jointGaussianColumn_cutoff_rawResidual`: the same statement with the centre
  as a parameter, for the branch energies of a diagonal inverse branch of the
  exponential map and an arbitrary family of coefficients, on a set `W` of
  pairs as produced by `exists_jointGaussianColumnData`.

Both statements only use locality of the connection Laplacian
(`bundleGaussianPolynomial_residual_of_eventuallyEq`) and the pointwise time
derivative of the Gaussian polynomial.
-/
noncomputable section
open Bundle Manifold Set Filter DifferentialGeometry
open DifferentialGeometry.Analysis.HeatEquation
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Exponential
open scoped Manifold ContDiff Topology

namespace IndexTheory

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M]
private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E
private local instance : FiniteDimensional ℝ (E [⋀^Fin 2]→L[ℝ] ℝ) :=
  (ContinuousAlternatingMap.elementaryCovectorBasis (k := 2)
    (Module.finBasis ℝ E)).finiteDimensional_of_finite

/-- **Pointwise residual of a cut-off Gaussian column.** Let `χ` be locally one
at `q` and let the energy `e` agree near `q` with an energy `e₀` which is `C²`
at `q`; let the coefficients `b k`, `k ≤ N`, be `C²` at `q`. If the uncut
Gaussian polynomial with energy `e₀` and coefficients `b k` has exactly its
last source as heat residual at `(s, q)`, then the raw residual (explicit time
derivative minus heat generator) of the cut-off polynomial with energy `e` and
coefficients `χ² • b k` is its last source at `(s, q)`. -/
theorem gaussianColumn_cutoff_rawResidual_of_eventuallyEq
    (g : SmoothRiemannianMetric I M) (d : ℝ) (N : ℕ) {χ e e₀ : M → ℝ}
    {b : ℕ → ∀ x : M, TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ} {q : M}
    (hχ : χ =ᶠ[𝓝 q] 1) (he : ∀ᶠ y in 𝓝 q, e y = e₀ y)
    (he₀ : ContMDiffAt I 𝓘(ℝ, ℝ) 2 e₀ q)
    (hb : ∀ k ≤ N, ContMDiffAt I (I.prod 𝓘(ℝ, E [⋀^Fin 2]→L[ℝ] ℝ)) 2
      (fun y => (⟨y, b k y⟩ : TotalSpace (E [⋀^Fin 2]→L[ℝ] ℝ)
        (fun y : M => TangentSpace I y [⋀^Fin 2]→L[ℝ] ℝ))) q)
    {s : ℝ} (hs : 0 < s)
    (hres : deriv (fun r => bundleGaussianPolynomial d e₀ b N r q) s -
        (rawBundleConnLap g ((LeviCivita g).alternating 2)
            (bundleGaussianPolynomial d e₀ b N s) q -
          metricTwoFormCurvaturePotential g q (bundleGaussianPolynomial d e₀ b N s q)) =
        (-((4 * Real.pi * s) ^ (-d / 2) * Real.exp (-e₀ q / (2 * s))) * s ^ N) •
          (rawBundleConnLap g ((LeviCivita g).alternating 2) (b N) q -
            metricTwoFormCurvaturePotential g q (b N q))) :
    ((4 * Real.pi * s) ^ (-d / 2) * Real.exp (-e q / (2 * s))) •
        ((e q / (2 * s ^ 2) - d / (2 * s)) •
            (∑ k ∈ Finset.range (N + 1), s ^ k • (χ q ^ 2 • b k q)) +
          ∑ k ∈ Finset.range (N + 1), ((k : ℝ) * s ^ (k - 1)) • (χ q ^ 2 • b k q)) -
      (rawBundleConnLap g ((LeviCivita g).alternating 2)
          (bundleGaussianPolynomial d e (fun j y => χ y ^ 2 • b j y) N s) q -
        metricTwoFormCurvaturePotential g q
          (bundleGaussianPolynomial d e (fun j y => χ y ^ 2 • b j y) N s q)) =
      (-((4 * Real.pi * s) ^ (-d / 2) * Real.exp (-e q / (2 * s))) * s ^ N) •
        (rawBundleConnLap g ((LeviCivita g).alternating 2) (fun y => χ y ^ 2 • b N y) q -
          metricTwoFormCurvaturePotential g q (χ q ^ 2 • b N q)) := by
  have hA : ∀ k ≤ N, ∀ᶠ y in 𝓝 q, χ y ^ 2 • b k y = b k y := fun k _ =>
    hχ.mono fun y hy => by
      rw [hy, Pi.one_apply, one_pow, one_smul]
  have h := bundleGaussianPolynomial_residual_of_eventuallyEq g ((LeviCivita g).alternating 2)
    (fun y => metricTwoFormCurvaturePotential g y) d
    (a := fun j y => χ y ^ 2 • b j y) (a' := b) N he hA he₀ hb hres
  have hderiv :=
    (hasDerivAt_bundleGaussianPolynomial d e (fun j y => χ y ^ 2 • b j y) N q hs).deriv
  rw [hderiv] at h
  exact h

section Joint
variable [NeZero (Module.finrank ℝ E)] [CompactSpace M]
attribute [-instance] DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedSpace
variable [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
private abbrev jointResidualTangentContinuity :=
  IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)
variable [jointResidualTangentContinuity (I := I) (M := M)]
attribute [local instance] DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedSpace

/-- **Exact residual of the cut-off joint Gaussian column near the diagonal.**
Let `B` be a diagonal inverse branch of the exponential map, `D ⊆ B.dom` a set
of pairs and `C p a j` an arbitrary family of two-form coefficient sections,
smooth at `q` for `(p, q) ∈ D`, whose uncut Gaussian polynomial with the branch
energy of `B.fixed p` has exactly its last source as heat residual at every
`(p, q) ∈ D`. Let `W` be a set of pairs contained in `D` such that at every
`(p, q) ∈ W` the cutoff `χ` is locally one near `q` and the global energy
`e p` locally agrees with the branch energy of `B.fixed p` near `q`. Then for
every `(p, q) ∈ W`, every input `a` and every `s > 0` the raw residual of the
cut-off column `bundleGaussianPolynomial d (e p) (χ² • C p a ·) N s` at `q` is
its last source. -/
theorem jointGaussianColumn_cutoff_rawResidual
    {g : SmoothRiemannianMetric I M} {hEnorm : IsMetricNorm g} {c : M}
    (B : DiagonalInverseBranch g hEnorm c) {D W : Set (M × M)} (hDB : D ⊆ B.dom)
    (C : M → (E [⋀^Fin 2]→L[ℝ] ℝ) → ℕ → ∀ q : M, TangentSpace I q [⋀^Fin 2]→L[ℝ] ℝ)
    (d : ℝ) (N : ℕ)
    (hC : ∀ z ∈ D, ∀ (a : E [⋀^Fin 2]→L[ℝ] ℝ), ∀ j ≤ N,
      ContMDiffAt I (I.prod 𝓘(ℝ, E [⋀^Fin 2]→L[ℝ] ℝ)) ∞
        (fun q => (⟨q, C z.1 a j q⟩ : TotalSpace (E [⋀^Fin 2]→L[ℝ] ℝ)
          (fun q : M => TangentSpace I q [⋀^Fin 2]→L[ℝ] ℝ))) z.2)
    (hres : ∀ z ∈ D, ∀ (a : E [⋀^Fin 2]→L[ℝ] ℝ) (s : ℝ), 0 < s →
      deriv (fun r => bundleGaussianPolynomial d (branchEnergy g (B.fixed z.1))
          (fun j => C z.1 a j) N r z.2) s -
        (rawBundleConnLap g ((LeviCivita g).alternating 2)
            (bundleGaussianPolynomial d (branchEnergy g (B.fixed z.1))
              (fun j => C z.1 a j) N s) z.2 -
          metricTwoFormCurvaturePotential g z.2
            (bundleGaussianPolynomial d (branchEnergy g (B.fixed z.1))
              (fun j => C z.1 a j) N s z.2)) =
        (-((4 * Real.pi * s) ^ (-d / 2) *
          Real.exp (-branchEnergy g (B.fixed z.1) z.2 / (2 * s))) * s ^ N) •
          (rawBundleConnLap g ((LeviCivita g).alternating 2) (C z.1 a N) z.2 -
            metricTwoFormCurvaturePotential g z.2 (C z.1 a N z.2)))
    {χ : M → ℝ} {e : M → M → ℝ}
    (hW : ∀ z ∈ W, z ∈ D ∧ χ =ᶠ[𝓝 z.2] 1 ∧
      ∀ᶠ y in 𝓝 z.2, e z.1 y = branchEnergy g (B.fixed z.1) y) :
    ∀ z ∈ W, ∀ (a : E [⋀^Fin 2]→L[ℝ] ℝ) (s : ℝ), 0 < s →
      ((4 * Real.pi * s) ^ (-d / 2) * Real.exp (-e z.1 z.2 / (2 * s))) •
          ((e z.1 z.2 / (2 * s ^ 2) - d / (2 * s)) •
              (∑ k ∈ Finset.range (N + 1), s ^ k • (χ z.2 ^ 2 • C z.1 a k z.2)) +
            ∑ k ∈ Finset.range (N + 1),
              ((k : ℝ) * s ^ (k - 1)) • (χ z.2 ^ 2 • C z.1 a k z.2)) -
        (rawBundleConnLap g ((LeviCivita g).alternating 2)
            (bundleGaussianPolynomial d (e z.1) (fun j y => χ y ^ 2 • C z.1 a j y) N s) z.2 -
          metricTwoFormCurvaturePotential g z.2
            (bundleGaussianPolynomial d (e z.1) (fun j y => χ y ^ 2 • C z.1 a j y) N s z.2)) =
        (-((4 * Real.pi * s) ^ (-d / 2) * Real.exp (-e z.1 z.2 / (2 * s))) * s ^ N) •
          (rawBundleConnLap g ((LeviCivita g).alternating 2)
              (fun y => χ y ^ 2 • C z.1 a N y) z.2 -
            metricTwoFormCurvaturePotential g z.2 (χ z.2 ^ 2 • C z.1 a N z.2)) := by
  intro z hz a s hs
  obtain ⟨hzD, hχ, he⟩ := hW z hz
  have hdom : z.2 ∈ (B.fixed z.1).dom := (B.fixed_target z.2).mpr (hDB hzD)
  have he₀ : ContMDiffAt I 𝓘(ℝ, ℝ) 2 (branchEnergy g (B.fixed z.1)) z.2 :=
    ((contMDiffOn_branchEnergy (B.fixed z.1) z.2 hdom).contMDiffAt
      ((B.fixed z.1).hom.open_target.mem_nhds hdom)).of_le (by simp)
  exact gaussianColumn_cutoff_rawResidual_of_eventuallyEq g d N hχ he he₀
    (fun k hk => (hC z hzD a k hk).of_le (by simp)) hs (hres z hzD a s hs)

end Joint

end IndexTheory
