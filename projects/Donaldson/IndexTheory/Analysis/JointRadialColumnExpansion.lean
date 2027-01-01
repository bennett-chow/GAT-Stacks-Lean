import IndexTheory.Analysis.BranchColumnRemainder
import IndexTheory.Geometry.TwoFormStarTraceBound
import IndexTheory.Geometry.RadialHeatCoefficient
import IndexTheory.Analysis.JointFibreNormComparison
import IndexTheory.Analysis.JointColumnDiagonalExpansion

/-! # The centre-uniform radial column expansion of the two-form heat kernel

* `exists_norm_continuousLinearMapAt_le_of_twoFormMetricData_inner_le_two`: over a compact
  subset of the base set of a trivialization of the two-form bundle, the model norm of the
  trivialized covector is bounded on the fibre ball of squared tensor radius two.
* `exists_metricExteriorInnerAt_centre_le_of_contMDiffOn`: a jointly smooth coefficient
  family is bounded at the centre, uniformly over compact sets of centres and model balls.
* `exists_uniform_radial_column_expansion_of_joint_column_expansion`: a centre-uniform
  column expansion of the diagonal heat kernel in terms of an abstract joint coefficient
  family which agrees at the centre with the radial heat coefficients gives the
  centre-uniform expansion in terms of the radial heat coefficients, together with uniform
  bounds of these coefficients at the centre, for all covectors of squared tensor norm at
  most two.
-/
noncomputable section

section FibreInner
open Bundle Manifold DifferentialGeometry ContinuousAlternatingMap
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff BigOperators RealInnerProductSpace

namespace IndexTheory

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E
private local instance (x : M) :
    FiniteDimensional ℝ (TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) :=
  (ContinuousAlternatingMap.elementaryCovectorBasis (k := 2)
    (Module.finBasis ℝ (TangentSpace I x))).finiteDimensional_of_finite

omit [T2Space M] in
/- Pasted: this lemma is private in `IndexTheory.Geometry.TwoFormStarTraceBound`. -/
private theorem jointRadial_fiber_inner_exterior (g : SmoothRiemannianMetric I M) (x : M)
    (v w : TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) :
    (twoFormMetricData g x).inner v w = 2 * metricExteriorInnerAt g x v w := by
  rw [twoFormMetricData_inner]
  obtain ⟨b, hb⟩ := exists_orthonormal_basis g x
  erw [inner0S_identity_eq_sum g x 2 b (metricInverseInBasis_of_orthonormal g b hb)]
  change (∑ j : Fin 2 → Fin (Module.finrank ℝ (TangentSpace I x)),
    v (fun i => b (j i)) * w (fun i => b (j i))) = _
  simpa only [show (Nat.factorial 2 : ℝ) = 2 by norm_num] using
    (factorial_mul_metricExteriorInnerAt g x b hb v w).symm

end IndexTheory

end FibreInner

open Bundle Manifold Set Filter DifferentialGeometry
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.HeatEquation
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Exponential
open scoped Manifold ContDiff Topology BigOperators

namespace IndexTheory.Analysis

section Core
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M]

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E
private local instance : FiniteDimensional ℝ (E [⋀^Fin 2]→L[ℝ] ℝ) :=
  (ContinuousAlternatingMap.elementaryCovectorBasis (k := 2)
    (Module.finBasis ℝ E)).finiteDimensional_of_finite
private local instance (x : M) :
    FiniteDimensional ℝ (TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) :=
  (ContinuousAlternatingMap.elementaryCovectorBasis (k := 2)
    (Module.finBasis ℝ (TangentSpace I x))).finiteDimensional_of_finite

omit [CompactSpace M] [I.Boundaryless] [T2Space M] in
/-- **Uniform fibre-norm comparison.** Over a compact subset of the base set of a
trivialization `f` of the bundle of two-forms, the model norm of the trivialized covector
is bounded on the fibre ball of squared tensor radius two. -/
theorem exists_norm_continuousLinearMapAt_le_of_twoFormMetricData_inner_le_two
    (g : SmoothRiemannianMetric I M)
    (f : Bundle.Trivialization (E [⋀^Fin 2]→L[ℝ] ℝ)
      (π (E [⋀^Fin 2]→L[ℝ] ℝ) (fun p : M => TangentSpace I p [⋀^Fin 2]→L[ℝ] ℝ)))
    [MemTrivializationAtlas f] {K : Set M} (hK : IsCompact K) (hKf : K ⊆ f.baseSet) :
    ∃ r : ℝ, ∀ p ∈ K, ∀ b : TangentSpace I p [⋀^Fin 2]→L[ℝ] ℝ,
      (twoFormMetricData g p).inner b b ≤ 2 → ‖f.continuousLinearMapAt ℝ p b‖ ≤ r := by
  obtain ⟨κ, _, hκ, -, h⟩ := exists_norm_sq_le_metricExteriorInnerAt_symmL g f hK hKf
  refine ⟨κ + 1, fun p hp b hb => ?_⟩
  have h1 := (h p hp (f.continuousLinearMapAt ℝ p b)).1
  rw [f.symmL_continuousLinearMapAt (R := ℝ) (hKf hp) b] at h1
  have h2 : metricExteriorInnerAt g p b b ≤ 1 := by
    have h3 := jointRadial_fiber_inner_exterior g p b b
    linarith
  have h4 : ‖f.continuousLinearMapAt ℝ p b‖ ^ 2 ≤ κ :=
    h1.trans (mul_le_of_le_one_right hκ h2)
  nlinarith [sq_nonneg (‖f.continuousLinearMapAt ℝ p b‖ - 1)]

omit [CompactSpace M] [I.Boundaryless] [T2Space M] in
/-- **Uniform bound of jointly smooth coefficients at the centre.** A coefficient family
`C p a j` which is jointly smooth in the centre, the model covector and the point on
`{((p, a), q) | (p, q) ∈ D}` has bounded exterior norm at the centre `q = p`, uniformly
for `p` in a compact set of centres with `(p, p) ∈ D` and `a` in a closed ball. -/
theorem exists_metricExteriorInnerAt_centre_le_of_contMDiffOn
    (g : SmoothRiemannianMetric I M) {D : Set (M × M)}
    (C : M → (E [⋀^Fin 2]→L[ℝ] ℝ) → ℕ → ∀ q : M, TangentSpace I q [⋀^Fin 2]→L[ℝ] ℝ)
    (j : ℕ)
    (hC : ContMDiffOn ((I.prod 𝓘(ℝ, E [⋀^Fin 2]→L[ℝ] ℝ)).prod I)
      (I.prod 𝓘(ℝ, E [⋀^Fin 2]→L[ℝ] ℝ)) ∞
      (fun z : (M × (E [⋀^Fin 2]→L[ℝ] ℝ)) × M =>
        (⟨z.2, C z.1.1 z.1.2 j z.2⟩ : TotalSpace (E [⋀^Fin 2]→L[ℝ] ℝ)
          (fun q : M => TangentSpace I q [⋀^Fin 2]→L[ℝ] ℝ)))
      {z | (z.1.1, z.2) ∈ D})
    {K : Set M} (hK : IsCompact K) (hKD : ∀ p ∈ K, (p, p) ∈ D) (r : ℝ) :
    ∃ Bd : ℝ, ∀ p ∈ K, ∀ a : E [⋀^Fin 2]→L[ℝ] ℝ, ‖a‖ ≤ r →
      metricExteriorInnerAt g p (C p a j p) (C p a j p) ≤ Bd := by
  have hG := (contMDiffOn_metricExteriorInnerAt_partial
    (IP := I.prod 𝓘(ℝ, E [⋀^Fin 2]→L[ℝ] ℝ)) g
    (α := fun (ζ : M × (E [⋀^Fin 2]→L[ℝ] ℝ)) x => C ζ.1 ζ.2 j x)
    (β := fun (ζ : M × (E [⋀^Fin 2]→L[ℝ] ℝ)) x => C ζ.1 ζ.2 j x) hC hC).continuousOn
  have hmap : ContinuousOn (fun ζ : M × (E [⋀^Fin 2]→L[ℝ] ℝ) => (ζ, ζ.1))
      (K ×ˢ Metric.closedBall (0 : E [⋀^Fin 2]→L[ℝ] ℝ) r) :=
    (continuous_id.prodMk continuous_fst).continuousOn
  have hcomp := hG.comp hmap (fun ζ hζ => hKD ζ.1 hζ.1)
  obtain ⟨Bd, hBd⟩ := (hK.prod (isCompact_closedBall (0 : E [⋀^Fin 2]→L[ℝ] ℝ) r))
    |>.exists_bound_of_continuousOn hcomp
  exact ⟨Bd, fun p hp a ha => (Real.le_norm_self _).trans
    (hBd (p, a) ⟨hp, mem_closedBall_zero_iff.mpr ha⟩)⟩

/-- **Centre-uniform radial column expansion from a centre-uniform joint column
expansion.** Let `C p a j` be a coefficient family, jointly smooth near the diagonal, which
at the centre agrees with the radial heat coefficients of the two-form
`f.symmL ℝ p a` for a trivialization `f` of the bundle of two-forms. If on a neighbourhood
`U` of `c` with compact closure the diagonal heat kernel column with initial covector
`C p a 0 p` is expanded by the coefficients `C p a j p`, `j ≤ N`, up to `A * t`, with `A`
uniform for `p ∈ U` and `a` in a model ball, then on `U` the diagonal heat kernel column of
every covector `b` of squared tensor norm at most two is expanded by the radial heat
coefficients `U_j b (p)`, `j ≤ N`, up to `A * t`, and these coefficients are bounded by
`A` at the centre, with one constant `A` for all `p ∈ U` and all such `b`. -/
theorem exists_uniform_radial_column_expansion_of_joint_column_expansion
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4) {c : M}
    {D : Set (M × M)}
    (C : M → (E [⋀^Fin 2]→L[ℝ] ℝ) → ℕ → ∀ q : M, TangentSpace I q [⋀^Fin 2]→L[ℝ] ℝ)
    (hC : ∀ j, ContMDiffOn ((I.prod 𝓘(ℝ, E [⋀^Fin 2]→L[ℝ] ℝ)).prod I)
      (I.prod 𝓘(ℝ, E [⋀^Fin 2]→L[ℝ] ℝ)) ∞
      (fun z : (M × (E [⋀^Fin 2]→L[ℝ] ℝ)) × M =>
        (⟨z.2, C z.1.1 z.1.2 j z.2⟩ : TotalSpace (E [⋀^Fin 2]→L[ℝ] ℝ)
          (fun q : M => TangentSpace I q [⋀^Fin 2]→L[ℝ] ℝ)))
      {z | (z.1.1, z.2) ∈ D})
    (f : Bundle.Trivialization (E [⋀^Fin 2]→L[ℝ] ℝ)
      (π (E [⋀^Fin 2]→L[ℝ] ℝ) (fun p : M => TangentSpace I p [⋀^Fin 2]→L[ℝ] ℝ)))
    [MemTrivializationAtlas f] (hfD : ∀ z ∈ D, z.1 ∈ f.baseSet)
    (hagree : ∀ p, (p, p) ∈ D → ∀ (a : E [⋀^Fin 2]→L[ℝ] ℝ) (j : ℕ),
      C p a j p = radialHeatCoefficientSection g p j (f.symmL ℝ p a) p)
    (N : ℕ)
    (hcol : ∃ U : Set M, IsOpen U ∧ c ∈ U ∧ IsCompact (closure U) ∧
      (∀ p ∈ closure U, (p, p) ∈ D) ∧ ∀ r : ℝ, ∃ A : ℝ, 0 ≤ A ∧
      ∀ p ∈ U, ∀ a : E [⋀^Fin 2]→L[ℝ] ℝ, ‖a‖ ≤ r → ∀ (t : ℝ) (ht : 0 < t), t ≤ 1 →
        (twoFormMetricData g p).inner
          (twoFormHeatKernel g o t ht p p (C p a 0 p) -
            ((4 * Real.pi * t) ^ (-(Module.finrank ℝ E : ℝ) / 2)) •
              ∑ j ∈ Finset.range (N + 1), t ^ j • C p a j p)
          (twoFormHeatKernel g o t ht p p (C p a 0 p) -
            ((4 * Real.pi * t) ^ (-(Module.finrank ℝ E : ℝ) / 2)) •
              ∑ j ∈ Finset.range (N + 1), t ^ j • C p a j p)
          ≤ (A * t) ^ 2) :
    ∃ U : Set M, IsOpen U ∧ c ∈ U ∧ ∃ A : ℝ, 0 ≤ A ∧
      ∀ p ∈ U, ∀ b : TangentSpace I p [⋀^Fin 2]→L[ℝ] ℝ,
        (twoFormMetricData g p).inner b b ≤ 2 →
        (∀ j ≤ N, (twoFormMetricData g p).inner (radialHeatCoefficientSection g p j b p)
            (radialHeatCoefficientSection g p j b p) ≤ A ^ 2) ∧
        ∀ (t : ℝ) (ht : 0 < t), t ≤ 1 →
          (twoFormMetricData g p).inner
            (twoFormHeatKernel g o t ht p p b -
              ((4 * Real.pi * t) ^ (-(4 : ℝ) / 2)) •
                ∑ j ∈ Finset.range (N + 1), t ^ j • radialHeatCoefficientSection g p j b p)
            (twoFormHeatKernel g o t ht p p b -
              ((4 * Real.pi * t) ^ (-(4 : ℝ) / 2)) •
                ∑ j ∈ Finset.range (N + 1), t ^ j • radialHeatCoefficientSection g p j b p)
            ≤ (A * t) ^ 2 := by
  obtain ⟨U, hU, hcU, hUc, hUD, hcolr⟩ := hcol
  have hd : (Module.finrank ℝ E : ℝ) = 4 := by
    rw [o.dimension_eq]
    norm_num
  have hUf : closure U ⊆ f.baseSet := fun p hp => hfD (p, p) (hUD p hp)
  obtain ⟨r, hr⟩ :=
    exists_norm_continuousLinearMapAt_le_of_twoFormMetricData_inner_le_two g f hUc hUf
  obtain ⟨A₀, hA₀, hA⟩ := hcolr r
  have hbd : ∀ j, ∃ Bd : ℝ, ∀ p ∈ closure U, ∀ a : E [⋀^Fin 2]→L[ℝ] ℝ, ‖a‖ ≤ r →
      metricExteriorInnerAt g p (C p a j p) (C p a j p) ≤ Bd := fun j =>
    exists_metricExteriorInnerAt_centre_le_of_contMDiffOn g C j (hC j) hUc hUD r
  choose Bd hBd using hbd
  have hS0 : 0 ≤ ∑ j ∈ Finset.range (N + 1), (2 * |Bd j| + 1) :=
    Finset.sum_nonneg fun j _ => by positivity
  refine ⟨U, hU, hcU, A₀ + ∑ j ∈ Finset.range (N + 1), (2 * |Bd j| + 1),
    add_nonneg hA₀ hS0, fun p hp b hb => ?_⟩
  have hpc : p ∈ closure U := subset_closure hp
  have hpD : (p, p) ∈ D := hUD p hpc
  obtain ⟨a, ha⟩ : ∃ a : E [⋀^Fin 2]→L[ℝ] ℝ, a = f.continuousLinearMapAt ℝ p b := ⟨_, rfl⟩
  have har : ‖a‖ ≤ r := by
    rw [ha]
    exact hr p hpc b hb
  have hsymm : f.symmL ℝ p a = b := by
    rw [ha]
    exact f.symmL_continuousLinearMapAt (R := ℝ) (hUf hpc) b
  have hCj : ∀ j, C p a j p = radialHeatCoefficientSection g p j b p := fun j => by
    rw [hagree p hpD a j, hsymm]
  have hC0 : C p a 0 p = b := by
    rw [hCj 0, radialHeatCoefficientSection_zero, radialHeatLeadingSection_center]
  constructor
  · intro j hj
    rw [← hCj j, jointRadial_fiber_inner_exterior]
    have h1 := hBd j p hpc a har
    have h2 : 2 * |Bd j| + 1 ≤ ∑ j ∈ Finset.range (N + 1), (2 * |Bd j| + 1) :=
      Finset.single_le_sum (f := fun j => 2 * |Bd j| + 1) (fun i _ => by positivity)
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))
    nlinarith [le_abs_self (Bd j), abs_nonneg (Bd j)]
  · intro t ht ht1
    have h := hA p hp a har t ht ht1
    have hsum : ∑ j ∈ Finset.range (N + 1), t ^ j • C p a j p =
        ∑ j ∈ Finset.range (N + 1), t ^ j • radialHeatCoefficientSection g p j b p :=
      Finset.sum_congr rfl fun j _ => by rw [hCj j]
    rw [hC0, hd, hsum] at h
    exact h.trans (pow_le_pow_left₀ (mul_nonneg hA₀ ht.le)
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hS0) ht.le) 2)

end Core

end IndexTheory.Analysis

namespace IndexTheory.Analysis

section Branch

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [T2Space (TangentBundle I M)]
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable [RiemannianBundle (fun x : M => TangentSpace I x)]
  [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
private abbrev jointRadialTangentContinuity :=
  IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)
variable [jointRadialTangentContinuity (I := I) (M := M)]
attribute [local instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E
private local instance : FiniteDimensional ℝ (E [⋀^Fin 2]→L[ℝ] ℝ) :=
  (ContinuousAlternatingMap.elementaryCovectorBasis (k := 2)
    (Module.finBasis ℝ E)).finiteDimensional_of_finite

/-- **Centre-uniform radial column expansion of the two-form heat kernel.** Let `B` be a
diagonal inverse branch of the exponential map near `(c, c)`, `D ∋ (c, c)` an open set of
pairs inside the domain of `B`, and `C p a j` a family of two-form coefficient sections,
jointly smooth in `((p, a), q)` over `D`, whose uncut Gaussian polynomial with the branch
energy of `B.fixed p` has exactly its last source as heat residual on `D`, and which at
the centre agrees with the radial heat coefficients of `f.symmL ℝ p a` for a
trivialization `f` of the bundle of two-forms over the first factor of `D`. Then for every
order `N ≥ 6` there are a neighbourhood `U` of `c` and a constant `A` such that for every
`p ∈ U` and every two-covector `b` at `p` of squared tensor norm at most two the radial
coefficients `U_j b (p)`, `j ≤ N`, are bounded by `A`, and the diagonal heat kernel column
`K(t, p, p) b` differs from `(4πt)^(-2) Σ_{j ≤ N} t^j U_j b (p)` by at most `A * t` in the
fibre metric, for all `0 < t ≤ 1`. -/
theorem exists_uniform_twoFormHeatKernel_diagonal_radial_column_expansion
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4) (hEnorm : IsMetricNorm g)
    {c : M} (B : DiagonalInverseBranch g hEnorm c)
    {D : Set (M × M)} (hD : IsOpen D) (hcD : (c, c) ∈ D) (hDB : D ⊆ B.dom)
    (C : M → (E [⋀^Fin 2]→L[ℝ] ℝ) → ℕ → ∀ q : M, TangentSpace I q [⋀^Fin 2]→L[ℝ] ℝ)
    (hC : ∀ j : ℕ, ContMDiffOn ((I.prod 𝓘(ℝ, E [⋀^Fin 2]→L[ℝ] ℝ)).prod I)
      (I.prod 𝓘(ℝ, E [⋀^Fin 2]→L[ℝ] ℝ)) ∞
      (fun z : (M × (E [⋀^Fin 2]→L[ℝ] ℝ)) × M => (⟨z.2, C z.1.1 z.1.2 j z.2⟩ :
        TotalSpace (E [⋀^Fin 2]→L[ℝ] ℝ) (fun q : M => TangentSpace I q [⋀^Fin 2]→L[ℝ] ℝ)))
      {z | (z.1.1, z.2) ∈ D})
    (hR : ∀ z ∈ D, ∀ (a : E [⋀^Fin 2]→L[ℝ] ℝ) (N : ℕ) (s : ℝ), 0 < s →
      deriv (fun r => bundleGaussianPolynomial (Module.finrank ℝ E : ℝ)
          (branchEnergy g (B.fixed z.1)) (fun j => C z.1 a j) N r z.2) s -
        (rawBundleConnLap g ((LeviCivita g).alternating 2)
            (bundleGaussianPolynomial (Module.finrank ℝ E : ℝ) (branchEnergy g (B.fixed z.1))
              (fun j => C z.1 a j) N s) z.2 -
          metricTwoFormCurvaturePotential g z.2
            (bundleGaussianPolynomial (Module.finrank ℝ E : ℝ) (branchEnergy g (B.fixed z.1))
              (fun j => C z.1 a j) N s z.2)) =
        (-((4 * Real.pi * s) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
          Real.exp (-branchEnergy g (B.fixed z.1) z.2 / (2 * s))) * s ^ N) •
          (rawBundleConnLap g ((LeviCivita g).alternating 2) (C z.1 a N) z.2 -
            metricTwoFormCurvaturePotential g z.2 (C z.1 a N z.2)))
    (f : Bundle.Trivialization (E [⋀^Fin 2]→L[ℝ] ℝ)
      (π (E [⋀^Fin 2]→L[ℝ] ℝ) (fun p : M => TangentSpace I p [⋀^Fin 2]→L[ℝ] ℝ)))
    [MemTrivializationAtlas f] (hfD : ∀ z ∈ D, z.1 ∈ f.baseSet)
    (hagree : ∀ p, (p, p) ∈ D → ∀ (a : E [⋀^Fin 2]→L[ℝ] ℝ) (j : ℕ),
      C p a j p = radialHeatCoefficientSection g p j (f.symmL ℝ p a) p)
    (N : ℕ) (hN : 6 ≤ N) :
    ∃ U : Set M, IsOpen U ∧ c ∈ U ∧ ∃ A : ℝ, 0 ≤ A ∧
      ∀ p ∈ U, ∀ b : TangentSpace I p [⋀^Fin 2]→L[ℝ] ℝ,
        (twoFormMetricData g p).inner b b ≤ 2 →
        (∀ j ≤ N, (twoFormMetricData g p).inner (radialHeatCoefficientSection g p j b p)
            (radialHeatCoefficientSection g p j b p) ≤ A ^ 2) ∧
        ∀ (t : ℝ) (ht : 0 < t), t ≤ 1 →
          (twoFormMetricData g p).inner
            (twoFormHeatKernel g o t ht p p b -
              ((4 * Real.pi * t) ^ (-(4 : ℝ) / 2)) •
                ∑ j ∈ Finset.range (N + 1), t ^ j • radialHeatCoefficientSection g p j b p)
            (twoFormHeatKernel g o t ht p p b -
              ((4 * Real.pi * t) ^ (-(4 : ℝ) / 2)) •
                ∑ j ∈ Finset.range (N + 1), t ^ j • radialHeatCoefficientSection g p j b p)
            ≤ (A * t) ^ 2 :=
  exists_uniform_radial_column_expansion_of_joint_column_expansion g o C hC f hfD hagree N
    (exists_uniform_twoFormHeatKernel_diagonal_column_expansion g o hEnorm B hD hcD hDB C hC hR N hN)

end Branch

end IndexTheory.Analysis
