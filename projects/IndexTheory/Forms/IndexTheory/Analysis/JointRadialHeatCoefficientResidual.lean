import IndexTheory.Analysis.JointRadialHeatCoefficientTransport
import IndexTheory.Analysis.BundleGaussianResidual
import IndexTheory.Connection.RadialGradientDerivative
import DifferentialGeometry.Geometry.Comparison.Volume.RadialTransport
import DifferentialGeometry.Geometry.Comparison.Volume.Segment.Polar.Gauss
import DifferentialGeometry.Analysis.Integration.Measure.ParamDensitySmoothness
import DifferentialGeometry.Analysis.Integration.Measure.ParamDensityComposition

/-! # Gradient transport and exact Gaussian residual of the joint alternating heat coefficients

On a common diagonal inverse exponential branch, the radial transport equations of the
joint alternating heat coefficients are converted at unit time into gradient transport
against the gradient of the fixed-centre branch energy, and the supplied-coefficient engine
`bundleGaussianPolynomial_residual_of_transport` then gives the exact residual of the uncut
joint Gaussian polynomial.

Implementation note.  As in `JointRadialHeatCoefficientTransport`, the bundle-dependent
statements of the abstract theorems are stated through `Prop`-valued wrappers, and every
wrapper is converted to or from its explicit alternating form in a separate one-line lemma,
so that each specialization to the alternating bundle is a small elaboration problem. -/
noncomputable section
open Bundle Manifold Set Filter DifferentialGeometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Exponential
open DifferentialGeometry.Analysis.HeatEquation
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Analysis.HeatEquation
section GenericResidualCore

/-- Cancelling the positive density in the leading radial transport identity. -/
private theorem gradient_of_radial_zero {W : Type*} [AddCommGroup W] [Module ℝ W]
    (jv j' l d c : ℝ) (D D' U : W) (hjv : jv ≠ 0) (hj : j' = (l - d) * jv)
    (hD : D = D') (hc : c = 0) (h : jv • D + (j' / 2) • U = 0) :
    D' + (c + (l - d) / 2) • U = 0 := by
  subst hD hc hj
  apply smul_right_injective W hjv
  change jv • (D + (0 + (l - d) / 2) • U) = jv • (0 : W)
  rw [smul_zero, ← h]
  module

/-- Cancelling the positive density in a successor radial transport identity. -/
private theorem gradient_of_radial_succ {W : Type*} [AddCommGroup W] [Module ℝ W]
    (jv j' l d c n : ℝ) (D D' U S : W) (hjv : jv ≠ 0) (hj : j' = (l - d) * jv)
    (hD : D = D') (hc : c = n + 1)
    (h : jv • ((1:ℝ) • D + (n + 1) • U) + ((1:ℝ) * j' / 2) • U = jv • S) :
    D' + (c + (l - d) / 2) • U = S := by
  subst hD hc hj
  apply smul_right_injective W hjv
  change jv • (D + (n + 1 + (l - d) / 2) • U) = jv • S
  rw [← h]
  module

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, NormedSpace ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]
  {EP : Type*} [NormedAddCommGroup EP] [NormedSpace ℝ EP]
  {HP : Type*} [TopologicalSpace HP] {IP : ModelWithCorners ℝ EP HP}
  {P : Type*} [TopologicalSpace P] [ChartedSpace HP P]

private local instance : IsManifold I 1 M := IsManifold.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ ∞)

/-- Joint smoothness of every coefficient of the supplied-coordinate recursion with a fixed
initial vector. -/
private def CoefficientSmooth
    (g : SmoothRiemannianMetric I M) (cov : CovariantDerivative I F V)
    (K : ∀ q, V q →L[ℝ] V q) (Φ : P → E → M) (Ψ : P → M → E) (J : P → E → ℝ)
    (T : P → ∀ q, F ≃L[ℝ] V q) (a : F) (D : Set (P × M)) : Prop :=
  ∀ n : ℕ, ContMDiffOn (IP.prod I) (I.prod 𝓘(ℝ, F)) ∞
    (fun z => (⟨z.2, bundleHeatCoefficientInCoordinates g cov K
      (Φ z.1) (Ψ z.1) (J z.1) (T z.1) a n z.2⟩ : TotalSpace F V)) D

/-- Pointwise differentiability of a radial frame along the radial path of `v`. -/
private def RadialFrameMDiff (Φ : E → M) (T : ∀ q, F ≃L[ℝ] V q) (v : E) : Prop :=
  ∀ b : F, MDifferentiableOn 𝓘(ℝ,ℝ) (I.prod 𝓘(ℝ,F))
    (fun s => (⟨Φ (s • v), T (Φ (s • v)) b⟩ : TotalSpace F V)) (Icc (0:ℝ) 1)

/-- Parallelism of a radial frame along the radial path of `v`. -/
private def RadialFrameParallel (cov : CovariantDerivative I F V) (Φ : E → M)
    (T : ∀ q, F ≃L[ℝ] V q) (v : E) : Prop :=
  ∀ b : F, ∀ s ∈ Icc (0:ℝ) 1,
    cov.derivAlongWithin (fun u => Φ (u • v)) (fun u => T (Φ (u • v)) b) (Icc (0:ℝ) 1) s = 0

/-- All successor radial transport identities of the supplied-coordinate recursion at unit
time along the radial path of `v`. -/
private def SuccessorTransportAtOne
    (g : SmoothRiemannianMetric I M) (cov : CovariantDerivative I F V)
    (K : ∀ q, V q →L[ℝ] V q) (Φ : E → M) (Ψ : M → E) (J : E → ℝ)
    (T : ∀ q, F ≃L[ℝ] V q) (a : F) (v : E) : Prop :=
  ∀ n : ℕ,
    J ((1:ℝ) • v) •
      ((1:ℝ) • cov.derivAlongWithin (fun s => Φ (s • v))
        (fun s => bundleHeatCoefficientInCoordinates g cov K Φ Ψ J T a (n+1) (Φ (s • v)))
        (Icc (0:ℝ) 1) 1 +
        ((n:ℝ)+1) • bundleHeatCoefficientInCoordinates g cov K Φ Ψ J T a (n+1)
          (Φ ((1:ℝ) • v))) +
      ((1:ℝ) * derivWithin (fun s : ℝ => J (s • v)) (Icc (0:ℝ) 1) 1 / 2) •
        bundleHeatCoefficientInCoordinates g cov K Φ Ψ J T a (n+1) (Φ ((1:ℝ) • v)) =
      J ((1:ℝ) • v) •
        (rawBundleConnLap g cov (bundleHeatCoefficientInCoordinates g cov K Φ Ψ J T a n)
          (Φ ((1:ℝ) • v)) -
          K (Φ ((1:ℝ) • v))
            (bundleHeatCoefficientInCoordinates g cov K Φ Ψ J T a n (Φ ((1:ℝ) • v))))

/-- The covariant derivative of any section along the radial path of `v` at unit time is
its covariant derivative in the direction of the vector field `G` at the endpoint. -/
private def RadialGradientDerivative (cov : CovariantDerivative I F V) (Φ : E → M) (v : E)
    (G : ∀ x : M, TangentSpace I x) : Prop :=
  ∀ σ : ∀ y, V y, MDifferentiableAt I (I.prod 𝓘(ℝ, F)) (T% σ) (Φ ((1:ℝ) • v)) →
    cov.derivAlongWithin (fun s => Φ (s • v)) (fun s => σ (Φ (s • v))) (Icc (0:ℝ) 1) 1 =
      cov σ (Φ ((1:ℝ) • v)) (G (Φ ((1:ℝ) • v)))

/-- The covariant gradient transport recurrence of a sequence of sections at `q`. -/
private def GradientTransportIdentity
    (g : SmoothRiemannianMetric I M) (cov : CovariantDerivative I F V)
    (K : ∀ q, V q →L[ℝ] V q) (en : M → ℝ) (d : ℝ) (C : ℕ → ∀ y, V y) (q : M) : Prop :=
  ∀ n : ℕ,
    cov (C n) q (gradientFun g en q) +
      ((n : ℝ) + (laplacian (LeviCivita g) g en q - d) / 2) • C n q =
      match n with
      | 0 => 0
      | j + 1 => rawBundleConnLap g cov (C j) q - K q (C j q)

/-- The exact residual of every finite Gaussian polynomial of a sequence of sections at `q`. -/
private def GaussianResidualIdentity
    (g : SmoothRiemannianMetric I M) (cov : CovariantDerivative I F V)
    (K : ∀ q, V q →L[ℝ] V q) (en : M → ℝ) (d : ℝ) (C : ℕ → ∀ y, V y) (q : M) : Prop :=
  ∀ (N : ℕ) (s : ℝ), 0 < s →
    deriv (fun r => bundleGaussianPolynomial d en C N r q) s -
        (rawBundleConnLap g cov (bundleGaussianPolynomial d en C N s) q -
          K q (bundleGaussianPolynomial d en C N s q)) =
      (-((4 * Real.pi * s) ^ (-d / 2) * Real.exp (-en q / (2 * s))) * s ^ N) •
        (rawBundleConnLap g cov (C N) q - K q (C N q))

/-- The leading coefficient of the supplied-coordinate recursion satisfies the radial
transport equation at unit time when its frame is parallel. -/
private theorem bundleHeatCoefficientInCoordinates_zero_transport_one
    (g : SmoothRiemannianMetric I M) (cov : CovariantDerivative I F V)
    (K : ∀ q, V q →L[ℝ] V q) (Φ : E → M) (Ψ : M → E) (J : E → ℝ)
    (T : ∀ q, F ≃L[ℝ] V q) (a : F)
    {U : Set E} (hU : IsOpen U) (hstar : StarConvex ℝ 0 U)
    (hΨ : ∀ v ∈ U, Ψ (Φ v) = v)
    (hJ : ContDiffOn ℝ 1 J U) (hpos : ∀ v ∈ U, 0 < J v)
    {v : E} (hv : v ∈ U)
    (hT : RadialFrameMDiff (I := I) Φ T v) (hpar : RadialFrameParallel cov Φ T v) :
    J ((1:ℝ) • v) •
        cov.derivAlongWithin (fun s => Φ (s • v))
          (fun s => bundleHeatCoefficientInCoordinates g cov K Φ Ψ J T a 0 (Φ (s • v)))
          (Icc (0:ℝ) 1) 1 +
      (derivWithin (fun s : ℝ => J (s • v)) (Icc (0:ℝ) 1) 1 / 2) •
        bundleHeatCoefficientInCoordinates g cov K Φ Ψ J T a 0 (Φ ((1:ℝ) • v)) = 0 := by
  have ht : (1:ℝ) ∈ Icc (0:ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hmem (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) : s • v ∈ U :=
    hstar.smul_mem hv hs.1 hs.2
  have hp := hpos _ (hmem 1 ht)
  have hJt : DifferentiableAt ℝ (fun s : ℝ => J (s • v)) 1 := by
    exact ((hJ.contDiffAt (hU.mem_nhds (hmem 1 ht))).differentiableAt one_ne_zero).comp 1
      (by fun_prop : DifferentiableAt ℝ (fun s : ℝ => s • v) 1)
  have huniq := uniqueDiffOn_Icc zero_lt_one (1:ℝ) ht
  have hconst : derivWithin (fun _ : ℝ => a) (Icc (0:ℝ) 1) 1 = 0 :=
    (hasDerivWithinAt_const (1:ℝ) (Icc (0:ℝ) 1) a).derivWithin huniq
  have hcoef (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) :
      bundleHeatCoefficientInCoordinates g cov K Φ Ψ J T a 0 (Φ (s • v)) =
        (Real.sqrt (J (s • v)))⁻¹ • T (Φ (s • v)) a := by
    change (Real.sqrt (J (Ψ (Φ (s • v)))))⁻¹ • T (Φ (s • v)) a = _
    rw [hΨ _ (hmem s hs)]
  have hweight := cov.derivAlongWithin_parallel_family_inv_sqrt
    (γ := fun s => Φ (s • v)) (T := fun s => (T (Φ (s • v))).toContinuousLinearMap)
    (a := fun _ : ℝ => a) (J := fun s => J (s • v))
    (fun b => hT b 1 ht) (fun b => hpar b 1 ht) (differentiableWithinAt_const a)
    hJt.differentiableWithinAt hp huniq
  change J ((1:ℝ) • v) •
      cov.derivAlongWithin (fun s => Φ (s • v))
        (fun s => (Real.sqrt (J (s • v)))⁻¹ • T (Φ (s • v)) a) (Icc (0:ℝ) 1) 1 +
      (derivWithin (fun s : ℝ => J (s • v)) (Icc (0:ℝ) 1) 1 / 2) •
        ((Real.sqrt (J ((1:ℝ) • v)))⁻¹ • T (Φ ((1:ℝ) • v)) a) =
      Real.sqrt (J ((1:ℝ) • v)) •
        T (Φ ((1:ℝ) • v)) (derivWithin (fun _ : ℝ => a) (Icc (0:ℝ) 1) 1) at hweight
  rw [← cov.derivAlongWithin_congr hcoef (hcoef 1 ht), ← hcoef 1 ht, hconst,
    ContinuousLinearEquiv.map_zero, smul_zero] at hweight
  exact hweight

omit [FiniteDimensional ℝ F] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I] in
/-- A jointly smooth coefficient is smooth in the output point at every fixed parameter. -/
private theorem contMDiffAt_coefficient_of_joint
    {g : SmoothRiemannianMetric I M} {cov : CovariantDerivative I F V}
    {K : ∀ q, V q →L[ℝ] V q} {Φ : P → E → M} {Ψ : P → M → E} {J : P → E → ℝ}
    {T : P → ∀ q, F ≃L[ℝ] V q} {a : F} {D : Set (P × M)} (hD : IsOpen D)
    (hcoef : CoefficientSmooth (IP := IP) g cov K Φ Ψ J T a D)
    {p : P} {q : M} (hpq : (p, q) ∈ D) (n : ℕ) :
    ContMDiffAt I (I.prod 𝓘(ℝ, F)) ∞
      (T% (bundleHeatCoefficientInCoordinates g cov K (Φ p) (Ψ p) (J p) (T p) a n)) q := by
  have hpair : ContMDiff I (IP.prod I) ∞ (fun y : M => (p, y)) :=
    contMDiff_const.prodMk contMDiff_id
  have hopen : IsOpen ((fun y : M => (p, y)) ⁻¹' D) := hD.preimage hpair.continuous
  have h := (hcoef n).comp hpair.contMDiffOn (s := (fun y : M => (p, y)) ⁻¹' D)
    (fun y hy => hy)
  exact h.contMDiffAt (hopen.mem_nhds hpq)

/-- Gradient transport of the supplied-coordinate recursion from its radial transport at
unit time, given the radial derivative identity and the radial derivative of the density. -/
private theorem gradientTransportIdentity_of_radial
    (g : SmoothRiemannianMetric I M) (cov : CovariantDerivative I F V)
    {K : ∀ q, V q →L[ℝ] V q}
    {Φ : P → E → M} {Ψ : P → M → E} {J : P → E → ℝ} {T : P → ∀ q, F ≃L[ℝ] V q}
    {S : Set P} {U : Set E} {D : Set (P × M)}
    (hU : IsOpen U) (hstar : StarConvex ℝ 0 U) (hD : IsOpen D)
    (hJ : ContMDiffOn (IP.prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞ (Function.uncurry J) (S ×ˢ U))
    (hJpos : ∀ z ∈ S ×ˢ U, 0 < J z.1 z.2)
    (hΨU : MapsTo (fun z : P × M => (z.1, Ψ z.1 z.2)) D (S ×ˢ U))
    (hleft : ∀ z ∈ S ×ˢ U, Ψ z.1 (Φ z.1 z.2) = z.2)
    (hright : ∀ z ∈ D, Φ z.1 (Ψ z.1 z.2) = z.2)
    {a : F} (hcoef : CoefficientSmooth (IP := IP) g cov K Φ Ψ J T a D)
    {p : P} {q : M} (hpq : (p, q) ∈ D)
    (hT : RadialFrameMDiff (I := I) (Φ p) (T p) (Ψ p q))
    (hpar : RadialFrameParallel cov (Φ p) (T p) (Ψ p q))
    (hsucc : SuccessorTransportAtOne g cov K (Φ p) (Ψ p) (J p) (T p) a (Ψ p q))
    {en : M → ℝ} {d : ℝ}
    (hgeo : RadialGradientDerivative cov (Φ p) (Ψ p q) (gradientFun g en))
    (hjac : derivWithin (fun s : ℝ => J p (s • Ψ p q)) (Icc (0:ℝ) 1) 1 =
      (laplacian (LeviCivita g) g en (Φ p ((1:ℝ) • Ψ p q)) - d) * J p ((1:ℝ) • Ψ p q)) :
    GradientTransportIdentity g cov K en d
      (bundleHeatCoefficientInCoordinates g cov K (Φ p) (Ψ p) (J p) (T p) a) q := by
  intro n
  have hv := hΨU hpq
  have h1 : Φ p ((1:ℝ) • Ψ p q) = q := by
    rw [one_smul]
    exact hright (p, q) hpq
  have hjv : J p ((1:ℝ) • Ψ p q) ≠ 0 := by
    rw [one_smul]
    exact (hJpos (p, Ψ p q) hv).ne'
  have hdiff (m : ℕ) : MDifferentiableAt I (I.prod 𝓘(ℝ, F))
      (T% (bundleHeatCoefficientInCoordinates g cov K (Φ p) (Ψ p) (J p) (T p) a m))
      (Φ p ((1:ℝ) • Ψ p q)) := by
    rw [h1]
    exact (contMDiffAt_coefficient_of_joint hD hcoef hpq m).mdifferentiableAt (by simp)
  cases n with
  | zero =>
    have hJp := hJ.comp (contMDiff_const.prodMk contMDiff_id).contMDiffOn
      (fun v hv' => (show (p, v) ∈ S ×ˢ U from ⟨hv.1, hv'⟩))
    have h0 := bundleHeatCoefficientInCoordinates_zero_transport_one g cov K
      (Φ p) (Ψ p) (J p) (T p) a hU hstar (fun v hv' => hleft (p, v) ⟨hv.1, hv'⟩)
      (hJp.contDiffOn.of_le (by simp)) (fun v hv' => hJpos (p, v) ⟨hv.1, hv'⟩) hv.2 hT hpar
    have key := gradient_of_radial_zero (W := V (Φ p ((1:ℝ) • Ψ p q))) _ _ _ d
      ((0:ℕ):ℝ) _ _ _ hjv hjac (hgeo _ (hdiff 0)) Nat.cast_zero h0
    rw [h1] at key
    exact key
  | succ j =>
    have key := gradient_of_radial_succ (W := V (Φ p ((1:ℝ) • Ψ p q))) _ _ _ d
      ((j + 1 : ℕ) : ℝ) (j : ℝ) _ _ _ _ hjv hjac (hgeo _ (hdiff (j + 1)))
      (Nat.cast_succ j) (hsucc j)
    rw [h1] at key
    exact key

variable [T2Space M] [I.Boundaryless]

/-- The exact Gaussian residual from gradient transport, by the supplied-coefficient engine. -/
private theorem gaussianResidualIdentity_of_gradient
    (g : SmoothRiemannianMetric I M) (cov : CovariantDerivative I F V)
    (hcov : CovariantDerivative.ContMDiffCovariantDerivative cov ∞)
    {K : ∀ q, V q →L[ℝ] V q} {en : M → ℝ} {d : ℝ} {C : ℕ → ∀ y, V y} {q : M}
    (he : ContMDiffAt I 𝓘(ℝ, ℝ) 2 en q)
    (ha : ∀ k : ℕ, ContMDiffAt I (I.prod 𝓘(ℝ, F)) 2 (T% (C k)) q)
    (heik : g.inner q (gradientFun g en q) (gradientFun g en q) = 2 * en q)
    (hG : GradientTransportIdentity g cov K en d C q) :
    GaussianResidualIdentity g cov K en d C q := by
  intro N s hs
  exact bundleGaussianPolynomial_residual_of_transport (hc := hcov) g cov K d en C N he
    (fun k _ => ha k) heik (fun k _ => hG k) hs

/-- Gradient transport and exact Gaussian residual of the supplied-coordinate recursion on
a jointly smooth coordinate family. -/
private theorem gradient_and_residual_of_radial
    (g : SmoothRiemannianMetric I M) (cov : CovariantDerivative I F V)
    (hcov : CovariantDerivative.ContMDiffCovariantDerivative cov ∞)
    {K : ∀ q, V q →L[ℝ] V q}
    {Φ : P → E → M} {Ψ : P → M → E} {J : P → E → ℝ} {T : P → ∀ q, F ≃L[ℝ] V q}
    {S : Set P} {U : Set E} {D : Set (P × M)}
    (hU : IsOpen U) (hstar : StarConvex ℝ 0 U) (hD : IsOpen D)
    (hJ : ContMDiffOn (IP.prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞ (Function.uncurry J) (S ×ˢ U))
    (hJpos : ∀ z ∈ S ×ˢ U, 0 < J z.1 z.2)
    (hΨU : MapsTo (fun z : P × M => (z.1, Ψ z.1 z.2)) D (S ×ˢ U))
    (hleft : ∀ z ∈ S ×ˢ U, Ψ z.1 (Φ z.1 z.2) = z.2)
    (hright : ∀ z ∈ D, Φ z.1 (Ψ z.1 z.2) = z.2)
    {a : F} (hcoef : CoefficientSmooth (IP := IP) g cov K Φ Ψ J T a D)
    {p : P} {q : M} (hpq : (p, q) ∈ D)
    (hT : RadialFrameMDiff (I := I) (Φ p) (T p) (Ψ p q))
    (hpar : RadialFrameParallel cov (Φ p) (T p) (Ψ p q))
    (hsucc : SuccessorTransportAtOne g cov K (Φ p) (Ψ p) (J p) (T p) a (Ψ p q))
    {en : M → ℝ} {d : ℝ}
    (hgeo : RadialGradientDerivative cov (Φ p) (Ψ p q) (gradientFun g en))
    (hjac : derivWithin (fun s : ℝ => J p (s • Ψ p q)) (Icc (0:ℝ) 1) 1 =
      (laplacian (LeviCivita g) g en (Φ p ((1:ℝ) • Ψ p q)) - d) * J p ((1:ℝ) • Ψ p q))
    (he : ContMDiffAt I 𝓘(ℝ, ℝ) 2 en q)
    (heik : g.inner q (gradientFun g en q) (gradientFun g en q) = 2 * en q) :
    GradientTransportIdentity g cov K en d
        (bundleHeatCoefficientInCoordinates g cov K (Φ p) (Ψ p) (J p) (T p) a) q ∧
      GaussianResidualIdentity g cov K en d
        (bundleHeatCoefficientInCoordinates g cov K (Φ p) (Ψ p) (J p) (T p) a) q := by
  have hG := gradientTransportIdentity_of_radial g cov hU hstar hD hJ hJpos hΨU hleft hright
    hcoef hpq hT hpar hsucc hgeo hjac
  exact ⟨hG, gaussianResidualIdentity_of_gradient g cov hcov he
    (fun k => (contMDiffAt_coefficient_of_joint hD hcoef hpq k).of_le (by simp)) heik hG⟩

end GenericResidualCore
end DifferentialGeometry.Analysis.HeatEquation

namespace DifferentialGeometry.Geometry.Riemannian.VolumeComparison
section BranchDensity
/-! The four lemmas of this section are those of the pinned library file
`DifferentialGeometry/Geometry/Comparison/Volume/BranchDensityTransport.lean`, which has no
compiled object in this project; they are reproduced here as private lemmas. -/
open scoped Matrix
open NormalCoordinates Exponential Variation
open DifferentialGeometry.Tensor.Coordinates

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

variable [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

private theorem branch_paramDensity_eq_curveDensity_intrinsicJacobi
    {g : SmoothRiemannianMetric I M} {hEnorm : IsMetricNorm g} {p : M}
    (B : ExponentialInverseBranch g hEnorm p) {x : E} (hx : x ∈ B.hom.source) :
    paramDensity g B.hom x =
      curveDensity g (intrinsicGeodesic g hEnorm p (show TangentSpace I p from x))
        (fun i : Fin (Module.finrank ℝ E) =>
          intrinsicJacobi g hEnorm p (show TangentSpace I p from x)
            (show TangentSpace I p from chartModelBasis E i)) 1 := by
  have hgerm : (B.hom : E → M) =ᶠ[𝓝 x]
      fun v : E => expMapIntrinsic g hEnorm p (show TangentSpace I p from v) := by
    filter_upwards [B.hom.open_source.mem_nhds hx] with v hv
    exact (B.hom_eq hv).symm
  have hD := hgerm.mfderiv_eq (I := 𝓘(ℝ, E)) (I' := I)
  have hp : B.hom x = intrinsicGeodesic g hEnorm p
      (show TangentSpace I p from x) 1 :=
    hgerm.eq_of_nhds.trans (expMapIntrinsic_def g hEnorm p _)
  rw [paramDensity, curveDensity]
  apply congrArg (fun A : Matrix (Fin (Module.finrank ℝ E)) (Fin (Module.finrank ℝ E)) ℝ =>
    Real.sqrt A.det)
  ext i j
  rw [paramGramMatrix_apply]
  have hcol (k : Fin (Module.finrank ℝ E)) :
      (mfderiv 𝓘(ℝ, E) I (B.hom : E → M) x (chartModelBasis E k) : E) =
        intrinsicJacobi g hEnorm p (show TangentSpace I p from x)
          (show TangentSpace I p from chartModelBasis E k) 1 := by
    exact (congrArg (fun L => (L (chartModelBasis E k) : E)) hD).trans
      (intrinsic_jacobi_one g hEnorm p x (chartModelBasis E k)).symm
  simp only [curveGram, Matrix.of_apply]
  rw [hcol i, hcol j, hp]

private theorem branch_curveDensity_intrinsicJacobi_eq_paramDensity
    {g : SmoothRiemannianMetric I M} {hEnorm : IsMetricNorm g} {p : M}
    (B : ExponentialInverseBranch g hEnorm p) (x : E) {t : ℝ}
    (htx : t • x ∈ B.hom.source) :
    curveDensity g (intrinsicGeodesic g hEnorm p (show TangentSpace I p from x))
        (fun i : Fin (Module.finrank ℝ E) =>
          intrinsicJacobi g hEnorm p (show TangentSpace I p from x)
            (show TangentSpace I p from chartModelBasis E i)) t =
      |t| ^ Module.finrank ℝ E * paramDensity g B.hom (t • x) := by
  rw [transDens_scale g hEnorm p (show TangentSpace I p from x)
    (fun i => (show TangentSpace I p from chartModelBasis E i)) t]
  rw [branch_paramDensity_eq_curveDensity_intrinsicJacobi B htx]
  rfl

private theorem branch_hasDerivAt_paramDensity_radial_one
    {g : SmoothRiemannianMetric I M} {hEnorm : IsMetricNorm g} {p : M}
    (B : ExponentialInverseBranch g hEnorm p) {x : E} (hx : x ∈ B.hom.source) :
    HasDerivAt (fun t : ℝ => paramDensity g B.hom (t • x))
      ((laplacian (LeviCivita g) g (branchEnergy g B)
          (expMapIntrinsic g hEnorm p (show TangentSpace I p from x)) -
        Module.finrank ℝ E) * paramDensity g B.hom x) 1 := by
  let V := fun i : Fin (Module.finrank ℝ E) =>
    intrinsicJacobi g hEnorm p (show TangentSpace I p from x)
      (show TangentSpace I p from chartModelBasis E i)
  let γ := intrinsicGeodesic g hEnorm p (show TangentSpace I p from x)
  have hc := hasDerivAt_curveDensity_intrinsicJacobi B
    (u := (show TangentSpace I p from x)) hx
    (show Module.Basis (Fin (Module.finrank ℝ E)) ℝ (TangentSpace I p) from chartModelBasis E)
  have hden : (1 : ℝ) ^ Module.finrank ℝ E ≠ 0 := by simp
  have hd := hc.div (hasDerivAt_pow (Module.finrank ℝ E) (1 : ℝ)) hden
  have hval : curveDensity g γ V 1 = paramDensity g B.hom x :=
    (branch_paramDensity_eq_curveDensity_intrinsicJacobi B hx).symm
  have hd' : HasDerivAt (fun t : ℝ => curveDensity g γ V t / t ^ Module.finrank ℝ E)
      ((laplacian (LeviCivita g) g (branchEnergy g B)
          (expMapIntrinsic g hEnorm p (show TangentSpace I p from x)) -
        Module.finrank ℝ E) * paramDensity g B.hom x) 1 := by
    apply hd.congr_deriv
    simp only [one_pow, mul_one, div_one]
    change _ * curveDensity g γ V 1 - curveDensity g γ V 1 * _ = _
    rw [hval]
    ring
  apply hd'.congr_of_eventuallyEq
  have hev : ∀ᶠ t : ℝ in 𝓝 1, t • x ∈ B.hom.source :=
    (B.hom.open_source.preimage (by fun_prop)).mem_nhds (by
      simpa only [mem_preimage, one_smul] using hx)
  filter_upwards [hev, isOpen_Ioi.mem_nhds (zero_lt_one : (0 : ℝ) < 1)] with t ht hpos
  rw [branch_curveDensity_intrinsicJacobi_eq_paramDensity B x ht, abs_of_pos hpos]
  exact (mul_div_cancel_left₀ (paramDensity g B.hom (t • x)) (pow_ne_zero _ hpos.ne')).symm

private theorem branch_hasDerivAt_paramDensity_ratio_radial_one
    {g : SmoothRiemannianMetric I M} {hEnorm : IsMetricNorm g} {p : M}
    (B : ExponentialInverseBranch g hEnorm p) {x : E} (hx : x ∈ B.hom.source) :
    HasDerivAt (fun t : ℝ => paramDensity g B.hom (t • x) / paramDensity g B.hom 0)
      ((laplacian (LeviCivita g) g (branchEnergy g B)
          (expMapIntrinsic g hEnorm p (show TangentSpace I p from x)) -
        Module.finrank ℝ E) * (paramDensity g B.hom x / paramDensity g B.hom 0)) 1 := by
  have hd := (branch_hasDerivAt_paramDensity_radial_one B hx).div_const (paramDensity g B.hom 0)
  exact hd.congr_deriv (by rw [mul_div_assoc])

end BranchDensity
end DifferentialGeometry.Geometry.Riemannian.VolumeComparison

namespace DifferentialGeometry.Geometry.Riemannian.Variation
section JointCoordinates
open DifferentialGeometry.Geometry.Riemannian.VolumeComparison

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

variable [RiemannianBundle (fun x : M => TangentSpace I x)]
  [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, NormedSpace ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]

private local instance : IsManifold I 1 M := IsManifold.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ ∞)

/-- The trivialization coordinates of a common branch at centre `p` are the coordinates of
the fixed branch at `p` after one linear change of the coordinate vector. -/
private theorem joint_coordinates_fixed_branch
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm g) (c : M)
    (B : DiagonalInverseBranch g hEnorm c)
    (e : Bundle.Trivialization E (π E (TangentSpace I : M → Type _)))
    [MemTrivializationAtlas e] {p q : M} (hp : p ∈ e.baseSet) (hpq : (p, q) ∈ B.dom) :
    ∃ L : E ≃L[ℝ] E,
      (fun v : E => expMapIntrinsic g hEnorm p (e.symmL ℝ p v)) =
        ((B.fixed p).hom : E → M) ∘ L ∧
      L (e (B.inv (p, q))).2 = (B.fixed p).inv q := by
  let L : E ≃L[ℝ] E := (e.continuousLinearEquivAt ℝ p hp).symm
  refine ⟨L, ?_, ?_⟩
  · funext v
    exact congrArg (expMapIntrinsic g hEnorm p)
      ((congrFun (e.symm_continuousLinearEquivAt_eq (R := ℝ) hp) v).symm)
  · have htotal : B.inv (p, q) =
        (⟨p, show TangentSpace I p from (B.inv (p, q)).snd⟩ : TangentBundle I M) := by
      apply TotalSpace.ext (B.proj_eq hpq)
      exact heq_of_eq rfl
    have hψ : (e (B.inv (p, q))).2 = L.symm ((B.fixed p).inv q) := by
      rw [htotal, e.apply_eq_prod_continuousLinearEquivAt ℝ p hp]
      rfl
    rw [hψ, L.apply_symm_apply]

/-- Along the radial path of the trivialization coordinates, the covariant derivative of a
section at unit time is its derivative in the gradient of the fixed-branch energy. -/
private theorem radialGradientDerivative_joint
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm g) (c : M)
    (B : DiagonalInverseBranch g hEnorm c)
    (e : Bundle.Trivialization E (π E (TangentSpace I : M → Type _)))
    [MemTrivializationAtlas e] (cov : CovariantDerivative I F V)
    (Φ : M → E → M) (Ψ : M → M → E)
    (hΦe : Φ = fun p v => expMapIntrinsic g hEnorm p (e.symmL ℝ p v))
    (hΨe : Ψ = fun p q => (e (B.inv (p,q))).2)
    {p q : M} (hp : p ∈ e.baseSet) (hpq : (p, q) ∈ B.dom) :
    RadialGradientDerivative cov (Φ p) (Ψ p q)
      (gradientFun g (branchEnergy g (B.fixed p))) := by
  subst hΦe hΨe
  obtain ⟨L, hΦL, hLv⟩ := joint_coordinates_fixed_branch g hEnorm c B e hp hpq
  obtain ⟨u, hu⟩ : ∃ u : TangentSpace I p, u = (B.fixed p).inv q := ⟨_, rfl⟩
  have hx : tangentSpaceModelContinuousLinearEquiv (I := I) p u ∈ (B.fixed p).hom.source := by
    rw [hu]
    exact (B.fixed p).hom.map_target hpq
  have hc : (fun s : ℝ => expMapIntrinsic g hEnorm p
      (e.symmL ℝ p (s • (e (B.inv (p, q))).2))) = intrinsicGeodesic g hEnorm p u := by
    funext s
    have h1 : expMapIntrinsic g hEnorm p (e.symmL ℝ p (s • (e (B.inv (p, q))).2)) =
        (B.fixed p).hom (L (s • (e (B.inv (p, q))).2)) :=
      congrFun hΦL (s • (e (B.inv (p, q))).2)
    rw [h1, L.map_smul, hLv, ← hu]
    exact (expMapIntrinsic_def g hEnorm p _).trans (intrinsicGeodesic_smul g hEnorm p u s)
  intro σ hσ
  have hσ' : MDifferentiableAt I (I.prod 𝓘(ℝ, F)) (T% σ)
      (intrinsicGeodesic g hEnorm p u 1) := by
    have hpt := congrFun hc 1
    rw [← hpt]
    exact hσ
  have h := derivAlongWithin_intrinsicGeodesic_one (B.fixed p) cov hx hσ'
  rw [← hc] at h
  exact h

/-- The radial derivative at unit time of the normalized density of the trivialization
coordinates, in terms of the Laplacian of the fixed-branch energy. -/
private theorem derivWithin_density_ratio_joint
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm g) (c : M)
    (B : DiagonalInverseBranch g hEnorm c)
    (e : Bundle.Trivialization E (π E (TangentSpace I : M → Type _)))
    [MemTrivializationAtlas e]
    (Φ : M → E → M) (Ψ : M → M → E) (J : M → E → ℝ)
    (hΦe : Φ = fun p v => expMapIntrinsic g hEnorm p (e.symmL ℝ p v))
    (hΨe : Ψ = fun p q => (e (B.inv (p,q))).2)
    (hJe : J = fun p v => paramDensity g (Φ p) v / paramDensity g (Φ p) 0)
    {p q : M} (hp : p ∈ e.baseSet) (hpq : (p, q) ∈ B.dom) :
    derivWithin (fun s : ℝ => J p (s • Ψ p q)) (Icc (0:ℝ) 1) 1 =
      (laplacian (LeviCivita g) g (branchEnergy g (B.fixed p)) (Φ p ((1:ℝ) • Ψ p q)) -
        Module.finrank ℝ E) * J p ((1:ℝ) • Ψ p q) := by
  subst hJe hΦe hΨe
  obtain ⟨L, hΦL, hLv⟩ := joint_coordinates_fixed_branch g hEnorm c B e hp hpq
  have hx : (B.fixed p).inv q ∈ (B.fixed p).hom.source := (B.fixed p).hom.map_target hpq
  have hΦ₀diff (w : E) : MDifferentiableAt 𝓘(ℝ, E) I ((B.fixed p).hom : E → M) w :=
    (intrinsicFiber_smooth g hEnorm p).contMDiffAt.mdifferentiableAt (by simp)
  have hratio (w : E) :
      paramDensity g (fun v : E => expMapIntrinsic g hEnorm p (e.symmL ℝ p v)) w /
          paramDensity g (fun v : E => expMapIntrinsic g hEnorm p (e.symmL ℝ p v)) 0 =
        paramDensity g ((B.fixed p).hom : E → M) (L w) /
          paramDensity g ((B.fixed p).hom : E → M) 0 := by
    rw [hΦL]
    exact paramDensity_ratio_comp_continuousLinearEquiv g L (hΦ₀diff _) (hΦ₀diff 0)
  have hpt : expMapIntrinsic g hEnorm p (e.symmL ℝ p (e (B.inv (p, q))).2) =
      expMapIntrinsic g hEnorm p (show TangentSpace I p from (B.fixed p).inv q) :=
    (congrFun hΦL (e (B.inv (p, q))).2).trans (congrArg ((B.fixed p).hom : E → M) hLv)
  have hd := (branch_hasDerivAt_paramDensity_ratio_radial_one (B.fixed p)
    hx).hasDerivWithinAt.derivWithin
      (uniqueDiffOn_Icc zero_lt_one (1:ℝ) ⟨zero_le_one, le_rfl⟩)
  have hfun : (fun s : ℝ =>
      paramDensity g (fun v : E => expMapIntrinsic g hEnorm p (e.symmL ℝ p v))
          (s • (e (B.inv (p, q))).2) /
        paramDensity g (fun v : E => expMapIntrinsic g hEnorm p (e.symmL ℝ p v)) 0) =
      fun t : ℝ => paramDensity g (B.fixed p).hom (t • (B.fixed p).inv q) /
        paramDensity g (B.fixed p).hom 0 := by
    funext s
    rw [hratio, L.map_smul, hLv]
  change derivWithin (fun s : ℝ =>
      paramDensity g (fun v : E => expMapIntrinsic g hEnorm p (e.symmL ℝ p v))
          (s • (e (B.inv (p, q))).2) /
        paramDensity g (fun v : E => expMapIntrinsic g hEnorm p (e.symmL ℝ p v)) 0)
      (Icc (0:ℝ) 1) 1 =
    (laplacian (LeviCivita g) g (branchEnergy g (B.fixed p))
        (expMapIntrinsic g hEnorm p (e.symmL ℝ p ((1:ℝ) • (e (B.inv (p, q))).2))) -
      Module.finrank ℝ E) *
      (paramDensity g (fun v : E => expMapIntrinsic g hEnorm p (e.symmL ℝ p v))
          ((1:ℝ) • (e (B.inv (p, q))).2) /
        paramDensity g (fun v : E => expMapIntrinsic g hEnorm p (e.symmL ℝ p v)) 0)
  rw [one_smul, hfun, hd, hratio, hLv, hpt]

end JointCoordinates
end DifferentialGeometry.Geometry.Riemannian.Variation

namespace DifferentialGeometry.Geometry.Riemannian.Variation
variable {E : Type*} [normE : NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

private instance residualTangentFiberBundle : FiberBundle E (TangentSpace I : M → Type _) :=
  TangentSpace.fiberBundle (I := I) (M := M)

private instance residualTangentVectorBundle : VectorBundle ℝ E (TangentSpace I : M → Type _) :=
  TangentSpace.vectorBundle (I := I) (M := M)

private instance residualTangentSmoothVectorBundle :
    ContMDiffVectorBundle ∞ E (TangentSpace I : M → Type _) I := by
  have h : IsManifold I ∞ M := inferInstance
  have : IsManifold I (∞ + 1) M := h
  exact TangentBundle.contMDiffVectorBundle (I := I) (M := M)

private local instance (k : ℕ) : FiniteDimensional ℝ (E [⋀^Fin k]→L[ℝ] ℝ) :=
  (ContinuousAlternatingMap.elementaryCovectorBasis (k := k)
    (Module.finBasis ℝ E)).finiteDimensional_of_finite

private local instance residualModelFormTotalSpace (k : ℕ) :
    TopologicalSpace (TotalSpace (E [⋀^Fin k]→L[ℝ] ℝ)
      (Trivial M (E [⋀^Fin k]→L[ℝ] ℝ))) :=
  Trivial.topologicalSpace M (E [⋀^Fin k]→L[ℝ] ℝ)

private local instance residualModelFormFiberBundle (k : ℕ) :
    FiberBundle (E [⋀^Fin k]→L[ℝ] ℝ) (Trivial M (E [⋀^Fin k]→L[ℝ] ℝ)) :=
  Trivial.fiberBundle M (E [⋀^Fin k]→L[ℝ] ℝ)

private local instance residualModelFormVectorBundle (k : ℕ) :
    VectorBundle ℝ (E [⋀^Fin k]→L[ℝ] ℝ) (Trivial M (E [⋀^Fin k]→L[ℝ] ℝ)) :=
  Trivial.vectorBundle ℝ M (E [⋀^Fin k]→L[ℝ] ℝ)

private abbrev residualAlternatingConnection (g : SmoothRiemannianMetric I M) (k : ℕ) :=
  (LeviCivita g).alternating k

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
private theorem residualAlternatingConnection_smooth
    (g : SmoothRiemannianMetric I M) (k : ℕ) :
    CovariantDerivative.ContMDiffCovariantDerivative (residualAlternatingConnection g k) ∞ :=
  inferInstance

attribute [-instance] DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedSpace
variable [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

open DifferentialGeometry.Geometry.Riemannian.VolumeComparison

private theorem residual_frame_regular
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm g) (c : M)
    (B : DiagonalInverseBranch g hEnorm c)
    (e : Bundle.Trivialization E (π E (TangentSpace I : M → Type _)))
    [e.IsLinear ℝ]
    (k : ℕ) (D : Set (M × M))
    (f : Bundle.Trivialization (E [⋀^Fin k]→L[ℝ] ℝ)
      (π (E [⋀^Fin k]→L[ℝ] ℝ) (fun p : M => TangentSpace I p [⋀^Fin k]→L[ℝ] ℝ)))
    [f.IsLinear ℝ]
    (Q : ∀ t : ℝ, ∀ z : D, (E [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ]
      (TangentSpace I (expMapIntrinsic g hEnorm z.val.1
        (e.symmL ℝ z.val.1 (t • (e (B.inv z.val)).2))) [⋀^Fin k]→L[ℝ] ℝ))
    (hrad : ∀ z : D, ∀ t ∈ Icc (0:ℝ) 1,
      (z.val.1,expMapIntrinsic g hEnorm z.val.1
        (e.symmL ℝ z.val.1 (t • (e (B.inv z.val)).2))) ∈ D ∧
      (e (B.inv (z.val.1,expMapIntrinsic g hEnorm z.val.1
        (e.symmL ℝ z.val.1 (t • (e (B.inv z.val)).2))))).2 = t • (e (B.inv z.val)).2)
    (h0 : ∀ z : D, ∀ a : E [⋀^Fin k]→L[ℝ] ℝ, Q 0 z a = f.symmL ℝ z.val.1 a)
    (hmd : ∀ z : D, ∀ a : E [⋀^Fin k]→L[ℝ] ℝ,
      MDifferentiableOn 𝓘(ℝ,ℝ) (I.prod 𝓘(ℝ,E [⋀^Fin k]→L[ℝ] ℝ))
        (fun t => (⟨expMapIntrinsic g hEnorm z.val.1
          (e.symmL ℝ z.val.1 (t • (e (B.inv z.val)).2)),Q t z a⟩ :
          TotalSpace (E [⋀^Fin k]→L[ℝ] ℝ)
            (fun p : M => TangentSpace I p [⋀^Fin k]→L[ℝ] ℝ))) (Icc (0:ℝ) 1))
    (hpar : ∀ z : D, ∀ a : E [⋀^Fin k]→L[ℝ] ℝ, ∀ t ∈ Icc (0:ℝ) 1,
      (residualAlternatingConnection g k).derivAlongWithin
        (fun s => expMapIntrinsic g hEnorm z.val.1
          (e.symmL ℝ z.val.1 (s • (e (B.inv z.val)).2)))
        (fun s => Q s z a) (Icc (0:ℝ) 1) t = 0)
    (T : M → ∀ q : M, (E [⋀^Fin k]→L[ℝ] ℝ) ≃L[ℝ]
      (TangentSpace I q [⋀^Fin k]→L[ℝ] ℝ))
    (h1 : ∀ z : D, ∀ a : E [⋀^Fin k]→L[ℝ] ℝ, Q 1 z a = T z.val.1 z.val.2 a)
    (z : D) (a : E [⋀^Fin k]→L[ℝ] ℝ) :
    MDifferentiableOn 𝓘(ℝ,ℝ) (I.prod 𝓘(ℝ,E [⋀^Fin k]→L[ℝ] ℝ))
      (fun t => (⟨expMapIntrinsic g hEnorm z.val.1
        (e.symmL ℝ z.val.1 (t • (e (B.inv z.val)).2)),
        T z.val.1 (expMapIntrinsic g hEnorm z.val.1
          (e.symmL ℝ z.val.1 (t • (e (B.inv z.val)).2))) a⟩ :
          TotalSpace (E [⋀^Fin k]→L[ℝ] ℝ)
            (fun q : M => TangentSpace I q [⋀^Fin k]→L[ℝ] ℝ))) (Icc (0:ℝ) 1) ∧
    ∀ τ ∈ Icc (0:ℝ) 1,
      (residualAlternatingConnection g k).derivAlongWithin
        (fun u => expMapIntrinsic g hEnorm z.val.1
          (e.symmL ℝ z.val.1 (u • (e (B.inv z.val)).2)))
        (fun u => T z.val.1 (expMapIntrinsic g hEnorm z.val.1
          (e.symmL ℝ z.val.1 (u • (e (B.inv z.val)).2))) a) (Icc (0:ℝ) 1) τ = 0 := by
  have h := radial_alternating_frame_parallel g hEnorm c B e k D f Q hrad h0 hmd hpar T h1 z a
  refine ⟨?_,h.2⟩
  apply (hmd z a).congr
  intro t ht
  exact congrArg (fun u : TangentSpace I
      (expMapIntrinsic g hEnorm z.val.1 (e.symmL ℝ z.val.1
        (t • (e (B.inv z.val)).2))) [⋀^Fin k]→L[ℝ] ℝ =>
      (⟨expMapIntrinsic g hEnorm z.val.1 (e.symmL ℝ z.val.1
        (t • (e (B.inv z.val)).2)),u⟩ :
        TotalSpace (E [⋀^Fin k]→L[ℝ] ℝ)
          (fun q : M => TangentSpace I q [⋀^Fin k]→L[ℝ] ℝ))) (h.1 t ht)

/-- The parallel radial frame facts, stated in the coordinate maps `Φ`, `Ψ` of the
common branch. -/
private theorem residual_frame_regular_coordinates
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm g) (c : M)
    (B : DiagonalInverseBranch g hEnorm c)
    (e : Bundle.Trivialization E (π E (TangentSpace I : M → Type _)))
    [e.IsLinear ℝ]
    (k : ℕ) (D : Set (M × M))
    (f : Bundle.Trivialization (E [⋀^Fin k]→L[ℝ] ℝ)
      (π (E [⋀^Fin k]→L[ℝ] ℝ) (fun p : M => TangentSpace I p [⋀^Fin k]→L[ℝ] ℝ)))
    [f.IsLinear ℝ]
    (Q : ∀ t : ℝ, ∀ z : D, (E [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ]
      (TangentSpace I (expMapIntrinsic g hEnorm z.val.1
        (e.symmL ℝ z.val.1 (t • (e (B.inv z.val)).2))) [⋀^Fin k]→L[ℝ] ℝ))
    (hrad : ∀ z : D, ∀ t ∈ Icc (0:ℝ) 1,
      (z.val.1,expMapIntrinsic g hEnorm z.val.1
        (e.symmL ℝ z.val.1 (t • (e (B.inv z.val)).2))) ∈ D ∧
      (e (B.inv (z.val.1,expMapIntrinsic g hEnorm z.val.1
        (e.symmL ℝ z.val.1 (t • (e (B.inv z.val)).2))))).2 = t • (e (B.inv z.val)).2)
    (h0 : ∀ z : D, ∀ a : E [⋀^Fin k]→L[ℝ] ℝ, Q 0 z a = f.symmL ℝ z.val.1 a)
    (hmd : ∀ z : D, ∀ a : E [⋀^Fin k]→L[ℝ] ℝ,
      MDifferentiableOn 𝓘(ℝ,ℝ) (I.prod 𝓘(ℝ,E [⋀^Fin k]→L[ℝ] ℝ))
        (fun t => (⟨expMapIntrinsic g hEnorm z.val.1
          (e.symmL ℝ z.val.1 (t • (e (B.inv z.val)).2)),Q t z a⟩ :
          TotalSpace (E [⋀^Fin k]→L[ℝ] ℝ)
            (fun p : M => TangentSpace I p [⋀^Fin k]→L[ℝ] ℝ))) (Icc (0:ℝ) 1))
    (hpar : ∀ z : D, ∀ a : E [⋀^Fin k]→L[ℝ] ℝ, ∀ t ∈ Icc (0:ℝ) 1,
      (residualAlternatingConnection g k).derivAlongWithin
        (fun s => expMapIntrinsic g hEnorm z.val.1
          (e.symmL ℝ z.val.1 (s • (e (B.inv z.val)).2)))
        (fun s => Q s z a) (Icc (0:ℝ) 1) t = 0)
    (T : M → ∀ q : M, (E [⋀^Fin k]→L[ℝ] ℝ) ≃L[ℝ]
      (TangentSpace I q [⋀^Fin k]→L[ℝ] ℝ))
    (h1 : ∀ z : D, ∀ a : E [⋀^Fin k]→L[ℝ] ℝ, Q 1 z a = T z.val.1 z.val.2 a)
    (Φ : M → E → M) (Ψ : M → M → E)
    (hΦe : Φ = fun p v => expMapIntrinsic g hEnorm p (e.symmL ℝ p v))
    (hΨe : Ψ = fun p q => (e (B.inv (p,q))).2)
    (z : D) (a : E [⋀^Fin k]→L[ℝ] ℝ) :
    MDifferentiableOn 𝓘(ℝ,ℝ) (I.prod 𝓘(ℝ,E [⋀^Fin k]→L[ℝ] ℝ))
      (fun t => (⟨Φ z.val.1 (t • Ψ z.val.1 z.val.2),
        T z.val.1 (Φ z.val.1 (t • Ψ z.val.1 z.val.2)) a⟩ :
          TotalSpace (E [⋀^Fin k]→L[ℝ] ℝ)
            (fun q : M => TangentSpace I q [⋀^Fin k]→L[ℝ] ℝ))) (Icc (0:ℝ) 1) ∧
    ∀ τ ∈ Icc (0:ℝ) 1,
      (residualAlternatingConnection g k).derivAlongWithin
        (fun u => Φ z.val.1 (u • Ψ z.val.1 z.val.2))
        (fun u => T z.val.1 (Φ z.val.1 (u • Ψ z.val.1 z.val.2)) a) (Icc (0:ℝ) 1) τ = 0 := by
  subst hΦe hΨe
  exact residual_frame_regular g hEnorm c B e k D f Q hrad h0 hmd hpar T h1 z a

omit [I.Boundaryless] [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [PseudoEMetricSpace M]
  [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] in
/-- Joint smoothness of all alternating coefficients with a fixed initial form, in wrapped
form. -/
private theorem coefficientSmooth_alternating (g : SmoothRiemannianMetric I M) (k : ℕ)
    {K : ∀ q : M, (TangentSpace I q [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ]
      (TangentSpace I q [⋀^Fin k]→L[ℝ] ℝ)}
    {Φ : M → E → M} {Ψ : M → M → E} {J : M → E → ℝ}
    {T : M → ∀ q : M, (E [⋀^Fin k]→L[ℝ] ℝ) ≃L[ℝ]
      (TangentSpace I q [⋀^Fin k]→L[ℝ] ℝ)}
    {a : E [⋀^Fin k]→L[ℝ] ℝ} {D : Set (M × M)}
    (h : ∀ n : ℕ, ContMDiffOn (I.prod I) (I.prod 𝓘(ℝ,E [⋀^Fin k]→L[ℝ] ℝ)) ∞
      (fun z : M × M => (⟨z.2, bundleHeatCoefficientInCoordinates
          (F := E [⋀^Fin k]→L[ℝ] ℝ)
          (V := fun q : M => TangentSpace I q [⋀^Fin k]→L[ℝ] ℝ)
          g (residualAlternatingConnection g k) K
          (Φ z.1) (Ψ z.1) (J z.1) (T z.1) a n z.2⟩ :
        TotalSpace (E [⋀^Fin k]→L[ℝ] ℝ)
          (fun q : M => TangentSpace I q [⋀^Fin k]→L[ℝ] ℝ))) D) :
    CoefficientSmooth (IP := I) (F := E [⋀^Fin k]→L[ℝ] ℝ)
      (V := fun q : M => TangentSpace I q [⋀^Fin k]→L[ℝ] ℝ)
      g (residualAlternatingConnection g k) K Φ Ψ J T a D := h

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] [NeZero (Module.finrank ℝ E)]
  [SigmaCompactSpace M] [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] in
/-- Differentiability of a radial alternating frame, in wrapped form. -/
private theorem radialFrameMDiff_alternating (k : ℕ)
    {Φ : E → M}
    {T : ∀ q : M, (E [⋀^Fin k]→L[ℝ] ℝ) ≃L[ℝ] (TangentSpace I q [⋀^Fin k]→L[ℝ] ℝ)} {v : E}
    (h : ∀ b : E [⋀^Fin k]→L[ℝ] ℝ,
      MDifferentiableOn 𝓘(ℝ,ℝ) (I.prod 𝓘(ℝ,E [⋀^Fin k]→L[ℝ] ℝ))
        (fun s => (⟨Φ (s • v), T (Φ (s • v)) b⟩ :
          TotalSpace (E [⋀^Fin k]→L[ℝ] ℝ)
          (fun q : M => TangentSpace I q [⋀^Fin k]→L[ℝ] ℝ))) (Icc (0:ℝ) 1)) :
    RadialFrameMDiff (I := I) (F := E [⋀^Fin k]→L[ℝ] ℝ)
      (V := fun q : M => TangentSpace I q [⋀^Fin k]→L[ℝ] ℝ) Φ T v := h

omit [I.Boundaryless] [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [PseudoEMetricSpace M]
  [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] in
/-- Parallelism of a radial alternating frame, in wrapped form. -/
private theorem radialFrameParallel_alternating (g : SmoothRiemannianMetric I M) (k : ℕ)
    {Φ : E → M}
    {T : ∀ q : M, (E [⋀^Fin k]→L[ℝ] ℝ) ≃L[ℝ] (TangentSpace I q [⋀^Fin k]→L[ℝ] ℝ)} {v : E}
    (h : ∀ b : E [⋀^Fin k]→L[ℝ] ℝ, ∀ s ∈ Icc (0:ℝ) 1,
      (residualAlternatingConnection g k).derivAlongWithin
        (fun u => Φ (u • v)) (fun u => T (Φ (u • v)) b) (Icc (0:ℝ) 1) s = 0) :
    RadialFrameParallel (F := E [⋀^Fin k]→L[ℝ] ℝ)
      (V := fun q : M => TangentSpace I q [⋀^Fin k]→L[ℝ] ℝ)
      (residualAlternatingConnection g k) Φ T v := h

omit [I.Boundaryless] [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [PseudoEMetricSpace M]
  [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] in
/-- The successor radial transport identities at unit time on the alternating bundle, in
wrapped form. -/
private theorem successorTransportAtOne_alternating
    (g : SmoothRiemannianMetric I M) (k : ℕ)
    (K : ∀ q : M, (TangentSpace I q [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ]
      (TangentSpace I q [⋀^Fin k]→L[ℝ] ℝ))
    (Φ : E → M) (Ψ : M → E) (J : E → ℝ)
    (T : ∀ q : M, (E [⋀^Fin k]→L[ℝ] ℝ) ≃L[ℝ] (TangentSpace I q [⋀^Fin k]→L[ℝ] ℝ))
    (a : E [⋀^Fin k]→L[ℝ] ℝ) (v : E)
    (h : ∀ n : ℕ,
      J ((1:ℝ) • v) •
        ((1:ℝ) • (residualAlternatingConnection g k).derivAlongWithin
          (fun s => Φ (s • v))
          (fun s => bundleHeatCoefficientInCoordinates
          (F := E [⋀^Fin k]→L[ℝ] ℝ)
          (V := fun q : M => TangentSpace I q [⋀^Fin k]→L[ℝ] ℝ)
          g (residualAlternatingConnection g k) K
          Φ Ψ J T a (n+1) (Φ (s • v)))
          (Icc (0:ℝ) 1) 1 +
          ((n:ℝ)+1) • bundleHeatCoefficientInCoordinates
          (F := E [⋀^Fin k]→L[ℝ] ℝ)
          (V := fun q : M => TangentSpace I q [⋀^Fin k]→L[ℝ] ℝ)
          g (residualAlternatingConnection g k) K
          Φ Ψ J T a (n+1) (Φ ((1:ℝ) • v))) +
        ((1:ℝ) * derivWithin (fun s : ℝ => J (s • v)) (Icc (0:ℝ) 1) 1 / 2) •
          bundleHeatCoefficientInCoordinates
          (F := E [⋀^Fin k]→L[ℝ] ℝ)
          (V := fun q : M => TangentSpace I q [⋀^Fin k]→L[ℝ] ℝ)
          g (residualAlternatingConnection g k) K
          Φ Ψ J T a (n+1) (Φ ((1:ℝ) • v)) =
        J ((1:ℝ) • v) •
          (rawBundleConnLap g (residualAlternatingConnection g k)
            (bundleHeatCoefficientInCoordinates
          (F := E [⋀^Fin k]→L[ℝ] ℝ)
          (V := fun q : M => TangentSpace I q [⋀^Fin k]→L[ℝ] ℝ)
          g (residualAlternatingConnection g k) K
          Φ Ψ J T a n)
            (Φ ((1:ℝ) • v)) -
            K (Φ ((1:ℝ) • v))
              (bundleHeatCoefficientInCoordinates
          (F := E [⋀^Fin k]→L[ℝ] ℝ)
          (V := fun q : M => TangentSpace I q [⋀^Fin k]→L[ℝ] ℝ)
          g (residualAlternatingConnection g k) K
          Φ Ψ J T a n (Φ ((1:ℝ) • v))))) :
    SuccessorTransportAtOne (F := E [⋀^Fin k]→L[ℝ] ℝ)
      (V := fun q : M => TangentSpace I q [⋀^Fin k]→L[ℝ] ℝ)
      g (residualAlternatingConnection g k) K Φ Ψ J T a v := h

omit [I.Boundaryless] [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [PseudoEMetricSpace M]
  [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] in
/-- The wrapped gradient transport recurrence is the explicit one on the alternating
bundle. -/
private theorem gradientTransportIdentity_alternating
    (g : SmoothRiemannianMetric I M) (k : ℕ)
    (K : ∀ q : M, (TangentSpace I q [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ]
      (TangentSpace I q [⋀^Fin k]→L[ℝ] ℝ))
    (en : M → ℝ) (d : ℝ)
    (Cc : ℕ → ∀ q : M, TangentSpace I q [⋀^Fin k]→L[ℝ] ℝ) (q : M)
    (h : GradientTransportIdentity (F := E [⋀^Fin k]→L[ℝ] ℝ)
      (V := fun q : M => TangentSpace I q [⋀^Fin k]→L[ℝ] ℝ)
      g (residualAlternatingConnection g k) K en d Cc q) (n : ℕ) :
    (residualAlternatingConnection g k) (Cc n) q (gradientFun g en q) +
        ((n : ℝ) + (laplacian (LeviCivita g) g en q - d) / 2) • Cc n q =
      match n with
      | 0 => 0
      | j + 1 => rawBundleConnLap g (residualAlternatingConnection g k) (Cc j) q - K q (Cc j q) := h
          n

omit [I.Boundaryless] [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [PseudoEMetricSpace M]
  [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] in
/-- The wrapped exact Gaussian residual is the explicit one on the alternating bundle. -/
private theorem gaussianResidualIdentity_alternating
    (g : SmoothRiemannianMetric I M) (k : ℕ)
    (K : ∀ q : M, (TangentSpace I q [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ]
      (TangentSpace I q [⋀^Fin k]→L[ℝ] ℝ))
    (en : M → ℝ) (d : ℝ)
    (Cc : ℕ → ∀ q : M, TangentSpace I q [⋀^Fin k]→L[ℝ] ℝ) (q : M)
    (h : GaussianResidualIdentity (F := E [⋀^Fin k]→L[ℝ] ℝ)
      (V := fun q : M => TangentSpace I q [⋀^Fin k]→L[ℝ] ℝ)
      g (residualAlternatingConnection g k) K en d Cc q) (N : ℕ) (s : ℝ) (hs : 0 < s) :
    deriv (fun r => bundleGaussianPolynomial
            (V := fun q : M => TangentSpace I q [⋀^Fin k]→L[ℝ] ℝ) d en Cc N r q) s -
        (rawBundleConnLap g (residualAlternatingConnection g k)
          (bundleGaussianPolynomial
            (V := fun q : M => TangentSpace I q [⋀^Fin k]→L[ℝ] ℝ) d en Cc N s) q -
          K q (bundleGaussianPolynomial
            (V := fun q : M => TangentSpace I q [⋀^Fin k]→L[ℝ] ℝ) d en Cc N s q)) =
      (-((4 * Real.pi * s) ^ (-d / 2) * Real.exp (-en q / (2 * s))) * s ^ N) •
        (rawBundleConnLap g (residualAlternatingConnection g k) (Cc N) q - K q (Cc N q)) := h N s hs

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [PseudoEMetricSpace M]
  [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] in
/-- The abstract gradient transport and residual theorem, specialized to the alternating
bundle with its Levi-Civita connection; every bundle-dependent statement is in wrapped
form. -/
private theorem alternating_gradient_residual_core
    (g : SmoothRiemannianMetric I M) (k : ℕ)
    {K : ∀ q : M, (TangentSpace I q [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ]
      (TangentSpace I q [⋀^Fin k]→L[ℝ] ℝ)}
    {Φ : M → E → M} {Ψ : M → M → E} {J : M → E → ℝ}
    {T : M → ∀ q : M, (E [⋀^Fin k]→L[ℝ] ℝ) ≃L[ℝ]
      (TangentSpace I q [⋀^Fin k]→L[ℝ] ℝ)}
    {S : Set M} {r : ℝ} (hr : 0 < r) {D : Set (M × M)} (hD : IsOpen D)
    (hJ : ContMDiffOn (I.prod 𝓘(ℝ,E)) 𝓘(ℝ,ℝ) ∞ (Function.uncurry J)
      (S ×ˢ Metric.ball (0:E) r))
    (hJpos : ∀ z ∈ S ×ˢ Metric.ball (0:E) r, 0 < J z.1 z.2)
    (hΨU : MapsTo (fun z : M × M => (z.1,Ψ z.1 z.2)) D (S ×ˢ Metric.ball (0:E) r))
    (hleft : ∀ z ∈ S ×ˢ Metric.ball (0:E) r, Ψ z.1 (Φ z.1 z.2) = z.2)
    (hright : ∀ z ∈ D, Φ z.1 (Ψ z.1 z.2) = z.2)
    {a : E [⋀^Fin k]→L[ℝ] ℝ}
    (hcoef : CoefficientSmooth (IP := I) (F := E [⋀^Fin k]→L[ℝ] ℝ)
      (V := fun q : M => TangentSpace I q [⋀^Fin k]→L[ℝ] ℝ)
      g (residualAlternatingConnection g k) K Φ Ψ J T a D)
    {p q : M} (hpq : (p,q) ∈ D)
    (hT : RadialFrameMDiff (I := I) (F := E [⋀^Fin k]→L[ℝ] ℝ)
      (V := fun q : M => TangentSpace I q [⋀^Fin k]→L[ℝ] ℝ) (Φ p) (T p) (Ψ p q))
    (hpar : RadialFrameParallel (F := E [⋀^Fin k]→L[ℝ] ℝ)
      (V := fun q : M => TangentSpace I q [⋀^Fin k]→L[ℝ] ℝ)
      (residualAlternatingConnection g k) (Φ p) (T p) (Ψ p q))
    (hsucc : SuccessorTransportAtOne (F := E [⋀^Fin k]→L[ℝ] ℝ)
      (V := fun q : M => TangentSpace I q [⋀^Fin k]→L[ℝ] ℝ)
      g (residualAlternatingConnection g k) K (Φ p) (Ψ p) (J p) (T p) a (Ψ p q))
    {en : M → ℝ} {d : ℝ}
    (hgeo : RadialGradientDerivative (F := E [⋀^Fin k]→L[ℝ] ℝ)
      (V := fun q : M => TangentSpace I q [⋀^Fin k]→L[ℝ] ℝ)
      (residualAlternatingConnection g k) (Φ p) (Ψ p q) (gradientFun g en))
    (hjac : derivWithin (fun s : ℝ => J p (s • Ψ p q)) (Icc (0:ℝ) 1) 1 =
      (laplacian (LeviCivita g) g en (Φ p ((1:ℝ) • Ψ p q)) - d) * J p ((1:ℝ) • Ψ p q))
    (he : ContMDiffAt I 𝓘(ℝ, ℝ) 2 en q)
    (heik : g.inner q (gradientFun g en q) (gradientFun g en q) = 2 * en q) :
    GradientTransportIdentity (F := E [⋀^Fin k]→L[ℝ] ℝ)
      (V := fun q : M => TangentSpace I q [⋀^Fin k]→L[ℝ] ℝ)
        g (residualAlternatingConnection g k) K en d
        (bundleHeatCoefficientInCoordinates
        (F := E [⋀^Fin k]→L[ℝ] ℝ)
        (V := fun q : M => TangentSpace I q [⋀^Fin k]→L[ℝ] ℝ)
        g (residualAlternatingConnection g k) K
        (Φ p) (Ψ p) (J p) (T p) a) q ∧
      GaussianResidualIdentity (F := E [⋀^Fin k]→L[ℝ] ℝ)
      (V := fun q : M => TangentSpace I q [⋀^Fin k]→L[ℝ] ℝ)
        g (residualAlternatingConnection g k) K en d
        (bundleHeatCoefficientInCoordinates
        (F := E [⋀^Fin k]→L[ℝ] ℝ)
        (V := fun q : M => TangentSpace I q [⋀^Fin k]→L[ℝ] ℝ)
        g (residualAlternatingConnection g k) K
        (Φ p) (Ψ p) (J p) (T p) a) q := by
  have h := gradient_and_residual_of_radial
    (IP := I) (P := M) (I := I) (M := M) (F := E [⋀^Fin k]→L[ℝ] ℝ)
    (V := fun q : M => TangentSpace I q [⋀^Fin k]→L[ℝ] ℝ)
    g (residualAlternatingConnection g k) (residualAlternatingConnection_smooth g k)
    Metric.isOpen_ball ((convex_ball (0:E) r).starConvex (Metric.mem_ball_self hr)) hD
    hJ hJpos hΨU hleft hright hcoef hpq
  exact h hT hpar hsucc hgeo hjac he heik

/-- The parallel radial frame of a common branch, in wrapped form. -/
private theorem radialFrame_wrapped
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm g) (c : M)
    (B : DiagonalInverseBranch g hEnorm c)
    (e : Bundle.Trivialization E (π E (TangentSpace I : M → Type _)))
    [e.IsLinear ℝ]
    (k : ℕ) (D : Set (M × M))
    (f : Bundle.Trivialization (E [⋀^Fin k]→L[ℝ] ℝ)
      (π (E [⋀^Fin k]→L[ℝ] ℝ) (fun p : M => TangentSpace I p [⋀^Fin k]→L[ℝ] ℝ)))
    [f.IsLinear ℝ]
    (Q : ∀ t : ℝ, ∀ z : D, (E [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ]
      (TangentSpace I (expMapIntrinsic g hEnorm z.val.1
        (e.symmL ℝ z.val.1 (t • (e (B.inv z.val)).2))) [⋀^Fin k]→L[ℝ] ℝ))
    (hrad : ∀ z : D, ∀ t ∈ Icc (0:ℝ) 1,
      (z.val.1,expMapIntrinsic g hEnorm z.val.1
        (e.symmL ℝ z.val.1 (t • (e (B.inv z.val)).2))) ∈ D ∧
      (e (B.inv (z.val.1,expMapIntrinsic g hEnorm z.val.1
        (e.symmL ℝ z.val.1 (t • (e (B.inv z.val)).2))))).2 = t • (e (B.inv z.val)).2)
    (h0 : ∀ z : D, ∀ a : E [⋀^Fin k]→L[ℝ] ℝ, Q 0 z a = f.symmL ℝ z.val.1 a)
    (hmd : ∀ z : D, ∀ a : E [⋀^Fin k]→L[ℝ] ℝ,
      MDifferentiableOn 𝓘(ℝ,ℝ) (I.prod 𝓘(ℝ,E [⋀^Fin k]→L[ℝ] ℝ))
        (fun t => (⟨expMapIntrinsic g hEnorm z.val.1
          (e.symmL ℝ z.val.1 (t • (e (B.inv z.val)).2)),Q t z a⟩ :
          TotalSpace (E [⋀^Fin k]→L[ℝ] ℝ)
            (fun p : M => TangentSpace I p [⋀^Fin k]→L[ℝ] ℝ))) (Icc (0:ℝ) 1))
    (hpar : ∀ z : D, ∀ a : E [⋀^Fin k]→L[ℝ] ℝ, ∀ t ∈ Icc (0:ℝ) 1,
      (residualAlternatingConnection g k).derivAlongWithin
        (fun s => expMapIntrinsic g hEnorm z.val.1
          (e.symmL ℝ z.val.1 (s • (e (B.inv z.val)).2)))
        (fun s => Q s z a) (Icc (0:ℝ) 1) t = 0)
    (T : M → ∀ q : M, (E [⋀^Fin k]→L[ℝ] ℝ) ≃L[ℝ]
      (TangentSpace I q [⋀^Fin k]→L[ℝ] ℝ))
    (h1 : ∀ z : D, ∀ a : E [⋀^Fin k]→L[ℝ] ℝ, Q 1 z a = T z.val.1 z.val.2 a)
    (Φ : M → E → M) (Ψ : M → M → E)
    (hΦe : Φ = fun p v => expMapIntrinsic g hEnorm p (e.symmL ℝ p v))
    (hΨe : Ψ = fun p q => (e (B.inv (p,q))).2)
    (z : D) :
    RadialFrameMDiff (I := I) (F := E [⋀^Fin k]→L[ℝ] ℝ)
      (V := fun q : M => TangentSpace I q [⋀^Fin k]→L[ℝ] ℝ)
        (Φ z.val.1) (T z.val.1) (Ψ z.val.1 z.val.2) ∧
      RadialFrameParallel (F := E [⋀^Fin k]→L[ℝ] ℝ)
      (V := fun q : M => TangentSpace I q [⋀^Fin k]→L[ℝ] ℝ)
        (residualAlternatingConnection g k) (Φ z.val.1) (T z.val.1) (Ψ z.val.1 z.val.2) := by
  have hf := fun b => residual_frame_regular_coordinates g hEnorm c B e k D f Q
    hrad h0 hmd hpar T h1 Φ Ψ hΦe hΨe z b
  exact ⟨radialFrameMDiff_alternating k (fun b => (hf b).1),
    radialFrameParallel_alternating g k (fun b => (hf b).2)⟩

omit [I.Boundaryless] [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [PseudoEMetricSpace M]
  [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] in
/-- Joint smoothness of all alternating coefficients with a fixed initial form, in wrapped
form, from the smoothness in centre, initial form and output point. -/
private theorem coefficientSmooth_of_joint (g : SmoothRiemannianMetric I M) (k : ℕ)
    {K : ∀ q : M, (TangentSpace I q [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ]
      (TangentSpace I q [⋀^Fin k]→L[ℝ] ℝ)}
    {Φ : M → E → M} {Ψ : M → M → E} {J : M → E → ℝ}
    {T : M → ∀ q : M, (E [⋀^Fin k]→L[ℝ] ℝ) ≃L[ℝ]
      (TangentSpace I q [⋀^Fin k]→L[ℝ] ℝ)}
    {D : Set (M × M)}
    (hcoef :
        (∀ j : ℕ, ContMDiffOn ((I.prod 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] ℝ)).prod I)
          (I.prod 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] ℝ)) ∞
          (fun z : (M × (E [⋀^Fin k]→L[ℝ] ℝ)) × M =>
            (⟨z.2, bundleHeatCoefficientInCoordinates (F := E [⋀^Fin k]→L[ℝ] ℝ)
                (V := fun q : M => TangentSpace I q [⋀^Fin k]→L[ℝ] ℝ)
                g (residualAlternatingConnection g k) K
              (Φ z.1.1) (Ψ z.1.1) (J z.1.1) (T z.1.1) z.1.2 j z.2⟩ :
                TotalSpace (E [⋀^Fin k]→L[ℝ] ℝ)
                  (fun q => TangentSpace I q [⋀^Fin k]→L[ℝ] ℝ)))
          {z | (z.1.1,z.2) ∈ D}))
    (a : E [⋀^Fin k]→L[ℝ] ℝ) :
    CoefficientSmooth (IP := I) (F := E [⋀^Fin k]→L[ℝ] ℝ)
      (V := fun q : M => TangentSpace I q [⋀^Fin k]→L[ℝ] ℝ)
      g (residualAlternatingConnection g k) K Φ Ψ J T a D := by
  have hi : ContMDiff (I.prod I)
      ((I.prod 𝓘(ℝ,E [⋀^Fin k]→L[ℝ] ℝ)).prod I) ∞
      (fun x : M × M => ((x.1,a),x.2)) :=
    (contMDiff_fst.prodMk contMDiff_const).prodMk contMDiff_snd
  have hσ : ∀ n : ℕ, ContMDiffOn (I.prod I) (I.prod 𝓘(ℝ,E [⋀^Fin k]→L[ℝ] ℝ)) ∞
      (fun x : M × M => (⟨x.2, bundleHeatCoefficientInCoordinates
          (F := E [⋀^Fin k]→L[ℝ] ℝ)
          (V := fun q : M => TangentSpace I q [⋀^Fin k]→L[ℝ] ℝ)
          g (residualAlternatingConnection g k) K
          (Φ x.1) (Ψ x.1) (J x.1) (T x.1) a n x.2⟩ :
        TotalSpace (E [⋀^Fin k]→L[ℝ] ℝ)
          (fun q : M => TangentSpace I q [⋀^Fin k]→L[ℝ] ℝ))) D :=
    fun n => (hcoef n).comp hi.contMDiffOn (fun _ hx => hx)
  exact coefficientSmooth_alternating g k hσ

omit [I.Boundaryless] [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [PseudoEMetricSpace M]
  [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] in
/-- The successor radial transport identities at unit time, in wrapped form, from the
radial transport clause. -/
private theorem successorTransportAtOne_of_transport
    (g : SmoothRiemannianMetric I M) (k : ℕ)
    (K : ∀ q : M, (TangentSpace I q [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ]
      (TangentSpace I q [⋀^Fin k]→L[ℝ] ℝ))
    (Φ : M → E → M) (Ψ : M → M → E) (J : M → E → ℝ)
    (T : M → ∀ q : M, (E [⋀^Fin k]→L[ℝ] ℝ) ≃L[ℝ]
      (TangentSpace I q [⋀^Fin k]→L[ℝ] ℝ))
    (D : Set (M × M))
    (htrans :
        ∀ z : D, ∀ a : E [⋀^Fin k]→L[ℝ] ℝ, ∀ n : ℕ, ∀ t ∈ Icc (0:ℝ) 1,
          J z.val.1 (t • Ψ z.val.1 z.val.2) •
            (t • (residualAlternatingConnection g k).derivAlongWithin
              (fun s => Φ z.val.1 (s • Ψ z.val.1 z.val.2))
              (fun s => bundleHeatCoefficientInCoordinates
                  (F := E [⋀^Fin k]→L[ℝ] ℝ)
                  (V := fun q : M => TangentSpace I q [⋀^Fin k]→L[ℝ] ℝ)
                  g (residualAlternatingConnection g k) K (Φ z.val.1) (Ψ z.val.1)
                  (J z.val.1) (T z.val.1) a (n+1) (Φ z.val.1 (s • Ψ z.val.1 z.val.2)))
              (Icc (0:ℝ) 1) t +
              ((n:ℝ)+1) • bundleHeatCoefficientInCoordinates
                  (F := E [⋀^Fin k]→L[ℝ] ℝ)
                  (V := fun q : M => TangentSpace I q [⋀^Fin k]→L[ℝ] ℝ)
                  g (residualAlternatingConnection g k) K (Φ z.val.1) (Ψ z.val.1)
                  (J z.val.1) (T z.val.1) a (n+1) (Φ z.val.1 (t • Ψ z.val.1 z.val.2))) +
            (t * derivWithin (fun s : ℝ => J z.val.1 (s • Ψ z.val.1 z.val.2))
              (Icc (0:ℝ) 1) t / 2) •
              bundleHeatCoefficientInCoordinates
                  (F := E [⋀^Fin k]→L[ℝ] ℝ)
                  (V := fun q : M => TangentSpace I q [⋀^Fin k]→L[ℝ] ℝ)
                  g (residualAlternatingConnection g k) K (Φ z.val.1) (Ψ z.val.1)
                  (J z.val.1) (T z.val.1) a (n+1) (Φ z.val.1 (t • Ψ z.val.1 z.val.2)) =
            J z.val.1 (t • Ψ z.val.1 z.val.2) •
              (rawBundleConnLap g (residualAlternatingConnection g k)
                  (bundleHeatCoefficientInCoordinates
                  (F := E [⋀^Fin k]→L[ℝ] ℝ)
                  (V := fun q : M => TangentSpace I q [⋀^Fin k]→L[ℝ] ℝ)
                  g (residualAlternatingConnection g k) K (Φ z.val.1) (Ψ z.val.1)
                  (J z.val.1) (T z.val.1) a n)
                (Φ z.val.1 (t • Ψ z.val.1 z.val.2)) -
                K (Φ z.val.1 (t • Ψ z.val.1 z.val.2))
                  (bundleHeatCoefficientInCoordinates
                      (F := E [⋀^Fin k]→L[ℝ] ℝ)
                      (V := fun q : M => TangentSpace I q [⋀^Fin k]→L[ℝ] ℝ)
                      g (residualAlternatingConnection g k) K (Φ z.val.1) (Ψ z.val.1)
                      (J z.val.1) (T z.val.1) a n (Φ z.val.1 (t • Ψ z.val.1 z.val.2)))))
    (z : D) (a : E [⋀^Fin k]→L[ℝ] ℝ) :
    SuccessorTransportAtOne (F := E [⋀^Fin k]→L[ℝ] ℝ)
      (V := fun q : M => TangentSpace I q [⋀^Fin k]→L[ℝ] ℝ)
      g (residualAlternatingConnection g k) K
      (Φ z.val.1) (Ψ z.val.1) (J z.val.1) (T z.val.1) a (Ψ z.val.1 z.val.2) :=
  successorTransportAtOne_alternating g k K
    (Φ z.val.1) (Ψ z.val.1) (J z.val.1) (T z.val.1) a (Ψ z.val.1 z.val.2)
    (fun n => htrans z a n 1 ⟨zero_le_one, le_rfl⟩)

/-- The radial derivative identity of the trivialization coordinates on the alternating
bundle, in wrapped form. -/
private theorem radialGradientDerivative_alternating
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm g) (c : M)
    (B : DiagonalInverseBranch g hEnorm c)
    (e : Bundle.Trivialization E (π E (TangentSpace I : M → Type _)))
    [MemTrivializationAtlas e] (k : ℕ)
    (Φ : M → E → M) (Ψ : M → M → E)
    (hΦe : Φ = fun p v => expMapIntrinsic g hEnorm p (e.symmL ℝ p v))
    (hΨe : Ψ = fun p q => (e (B.inv (p,q))).2)
    {p q : M} (hp : p ∈ e.baseSet) (hpq : (p, q) ∈ B.dom) :
    RadialGradientDerivative (F := E [⋀^Fin k]→L[ℝ] ℝ)
      (V := fun q : M => TangentSpace I q [⋀^Fin k]→L[ℝ] ℝ)
      (residualAlternatingConnection g k) (Φ p) (Ψ p q)
      (gradientFun g (branchEnergy g (B.fixed p))) := by
  have h := radialGradientDerivative_joint (F := E [⋀^Fin k]→L[ℝ] ℝ)
    (V := fun q : M => TangentSpace I q [⋀^Fin k]→L[ℝ] ℝ)
    g hEnorm c B e (residualAlternatingConnection g k) Φ Ψ hΦe hΨe hp hpq
  exact h

/-- Gradient transport and exact Gaussian residual at one point of a common branch, in
wrapped form, from the packaged frame, coordinate, coefficient and radial transport
statements. -/
private theorem common_branch_gradient_residual_wrapped
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm g) (c : M)
    (B : DiagonalInverseBranch g hEnorm c)
    (e : Bundle.Trivialization E (π E (TangentSpace I : M → Type _)))
    [MemTrivializationAtlas e] (k : ℕ)
    (f : Bundle.Trivialization (E [⋀^Fin k]→L[ℝ] ℝ)
      (π (E [⋀^Fin k]→L[ℝ] ℝ) (fun p : M => TangentSpace I p [⋀^Fin k]→L[ℝ] ℝ)))
    [MemTrivializationAtlas f]
    (K : ∀ q : M, (TangentSpace I q [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ]
      (TangentSpace I q [⋀^Fin k]→L[ℝ] ℝ))
    (Φ : M → E → M) (Ψ : M → M → E) (J : M → E → ℝ)
    (hΦe : Φ = fun p v => expMapIntrinsic g hEnorm p (e.symmL ℝ p v))
    (hΨe : Ψ = fun p q => (e (B.inv (p,q))).2)
    (hJe : J = fun p v => paramDensity g (Φ p) v / paramDensity g (Φ p) 0)
    (D : Set (M × M)) (hD : IsOpen D) (hDB : D ⊆ B.dom)
    (T : M → ∀ q : M, (E [⋀^Fin k]→L[ℝ] ℝ) ≃L[ℝ]
      (TangentSpace I q [⋀^Fin k]→L[ℝ] ℝ))
    (hTeq :
        (let δ := fun (t : ℝ) (z : D) => expMapIntrinsic g hEnorm z.val.1
           (e.symmL ℝ z.val.1 (t • (e (B.inv z.val)).2))
         ∃ Q : ∀ t : ℝ, ∀ z : D, (E [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ]
             (TangentSpace I (δ t z) [⋀^Fin k]→L[ℝ] ℝ),
           (∀ z : D, δ 0 z = z.val.1 ∧ δ 1 z = z.val.2) ∧
           (∀ z : D, ∀ t ∈ Icc (0:ℝ) 1,
             (z.val.1,δ t z) ∈ D ∧
             (e (B.inv (z.val.1,δ t z))).2 = t • (e (B.inv z.val)).2) ∧
           (∀ z : D, ∀ a : E [⋀^Fin k]→L[ℝ] ℝ, Q 0 z a = f.symmL ℝ z.val.1 a) ∧
           (∀ z : D, ∀ a : E [⋀^Fin k]→L[ℝ] ℝ, Q 1 z a = T z.val.1 z.val.2 a) ∧
           (∀ z : D, ∀ a : E [⋀^Fin k]→L[ℝ] ℝ,
             MDifferentiableOn 𝓘(ℝ,ℝ) (I.prod 𝓘(ℝ,E [⋀^Fin k]→L[ℝ] ℝ))
               (fun t => (⟨δ t z,Q t z a⟩ : TotalSpace (E [⋀^Fin k]→L[ℝ] ℝ)
                 (fun p : M => TangentSpace I p [⋀^Fin k]→L[ℝ] ℝ))) (Icc (0:ℝ) 1)) ∧
           ∀ z : D, ∀ a : E [⋀^Fin k]→L[ℝ] ℝ, ∀ t ∈ Icc (0:ℝ) 1,
             (residualAlternatingConnection g k).derivAlongWithin
               (fun s => δ s z) (fun s => Q s z a) (Icc (0:ℝ) 1) t = 0))
    (hcoord :
        (∃ S : Set M, IsOpen S ∧ c ∈ S ∧ S ⊆ e.baseSet ∧
          ∃ r : ℝ, 0 < r ∧
            ContMDiffOn (I.prod 𝓘(ℝ,E)) I ∞ (Function.uncurry Φ)
              (S ×ˢ Metric.ball (0:E) r) ∧
            ContMDiffOn (I.prod I) 𝓘(ℝ,E) ∞ (Function.uncurry Ψ) D ∧
            ContMDiffOn (I.prod 𝓘(ℝ,E)) 𝓘(ℝ,ℝ) ∞ (Function.uncurry J)
              (S ×ˢ Metric.ball (0:E) r) ∧
            (∀ z ∈ S ×ˢ Metric.ball (0:E) r, 0 < J z.1 z.2) ∧
            MapsTo (fun z : M × E => (z.1,Φ z.1 z.2)) (S ×ˢ Metric.ball (0:E) r) D ∧
            MapsTo (fun z : M × M => (z.1,Ψ z.1 z.2)) D (S ×ˢ Metric.ball (0:E) r) ∧
            (∀ z ∈ S ×ˢ Metric.ball (0:E) r, Ψ z.1 (Φ z.1 z.2) = z.2) ∧
            (∀ z ∈ D, Φ z.1 (Ψ z.1 z.2) = z.2) ∧
            ∀ p ∈ S, J p 0 = 1))
    (hcoef :
        (∀ j : ℕ, ContMDiffOn ((I.prod 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] ℝ)).prod I)
          (I.prod 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] ℝ)) ∞
          (fun z : (M × (E [⋀^Fin k]→L[ℝ] ℝ)) × M =>
            (⟨z.2, bundleHeatCoefficientInCoordinates (F := E [⋀^Fin k]→L[ℝ] ℝ)
                (V := fun q : M => TangentSpace I q [⋀^Fin k]→L[ℝ] ℝ)
                g (residualAlternatingConnection g k) K
              (Φ z.1.1) (Ψ z.1.1) (J z.1.1) (T z.1.1) z.1.2 j z.2⟩ :
                TotalSpace (E [⋀^Fin k]→L[ℝ] ℝ)
                  (fun q => TangentSpace I q [⋀^Fin k]→L[ℝ] ℝ)))
          {z | (z.1.1,z.2) ∈ D}))
    (htrans :
        ∀ z : D, ∀ a : E [⋀^Fin k]→L[ℝ] ℝ, ∀ n : ℕ, ∀ t ∈ Icc (0:ℝ) 1,
          J z.val.1 (t • Ψ z.val.1 z.val.2) •
            (t • (residualAlternatingConnection g k).derivAlongWithin
              (fun s => Φ z.val.1 (s • Ψ z.val.1 z.val.2))
              (fun s => bundleHeatCoefficientInCoordinates
                  (F := E [⋀^Fin k]→L[ℝ] ℝ)
                  (V := fun q : M => TangentSpace I q [⋀^Fin k]→L[ℝ] ℝ)
                  g (residualAlternatingConnection g k) K (Φ z.val.1) (Ψ z.val.1)
                  (J z.val.1) (T z.val.1) a (n+1) (Φ z.val.1 (s • Ψ z.val.1 z.val.2)))
              (Icc (0:ℝ) 1) t +
              ((n:ℝ)+1) • bundleHeatCoefficientInCoordinates
                  (F := E [⋀^Fin k]→L[ℝ] ℝ)
                  (V := fun q : M => TangentSpace I q [⋀^Fin k]→L[ℝ] ℝ)
                  g (residualAlternatingConnection g k) K (Φ z.val.1) (Ψ z.val.1)
                  (J z.val.1) (T z.val.1) a (n+1) (Φ z.val.1 (t • Ψ z.val.1 z.val.2))) +
            (t * derivWithin (fun s : ℝ => J z.val.1 (s • Ψ z.val.1 z.val.2))
              (Icc (0:ℝ) 1) t / 2) •
              bundleHeatCoefficientInCoordinates
                  (F := E [⋀^Fin k]→L[ℝ] ℝ)
                  (V := fun q : M => TangentSpace I q [⋀^Fin k]→L[ℝ] ℝ)
                  g (residualAlternatingConnection g k) K (Φ z.val.1) (Ψ z.val.1)
                  (J z.val.1) (T z.val.1) a (n+1) (Φ z.val.1 (t • Ψ z.val.1 z.val.2)) =
            J z.val.1 (t • Ψ z.val.1 z.val.2) •
              (rawBundleConnLap g (residualAlternatingConnection g k)
                  (bundleHeatCoefficientInCoordinates
                  (F := E [⋀^Fin k]→L[ℝ] ℝ)
                  (V := fun q : M => TangentSpace I q [⋀^Fin k]→L[ℝ] ℝ)
                  g (residualAlternatingConnection g k) K (Φ z.val.1) (Ψ z.val.1)
                  (J z.val.1) (T z.val.1) a n)
                (Φ z.val.1 (t • Ψ z.val.1 z.val.2)) -
                K (Φ z.val.1 (t • Ψ z.val.1 z.val.2))
                  (bundleHeatCoefficientInCoordinates
                      (F := E [⋀^Fin k]→L[ℝ] ℝ)
                      (V := fun q : M => TangentSpace I q [⋀^Fin k]→L[ℝ] ℝ)
                      g (residualAlternatingConnection g k) K (Φ z.val.1) (Ψ z.val.1)
                      (J z.val.1) (T z.val.1) a n (Φ z.val.1 (t • Ψ z.val.1 z.val.2)))))
    (z : D) (a : E [⋀^Fin k]→L[ℝ] ℝ) :
    GradientTransportIdentity (F := E [⋀^Fin k]→L[ℝ] ℝ)
      (V := fun q : M => TangentSpace I q [⋀^Fin k]→L[ℝ] ℝ)
        g (residualAlternatingConnection g k) K (branchEnergy g (B.fixed z.val.1)) (Module.finrank ℝ
            E)
        (bundleHeatCoefficientInCoordinates
          (F := E [⋀^Fin k]→L[ℝ] ℝ)
          (V := fun q : M => TangentSpace I q [⋀^Fin k]→L[ℝ] ℝ)
          g (residualAlternatingConnection g k) K
          (Φ z.val.1) (Ψ z.val.1) (J z.val.1) (T z.val.1) a) z.val.2 ∧
      GaussianResidualIdentity (F := E [⋀^Fin k]→L[ℝ] ℝ)
      (V := fun q : M => TangentSpace I q [⋀^Fin k]→L[ℝ] ℝ)
        g (residualAlternatingConnection g k) K (branchEnergy g (B.fixed z.val.1)) (Module.finrank ℝ
            E)
        (bundleHeatCoefficientInCoordinates
          (F := E [⋀^Fin k]→L[ℝ] ℝ)
          (V := fun q : M => TangentSpace I q [⋀^Fin k]→L[ℝ] ℝ)
          g (residualAlternatingConnection g k) K
          (Φ z.val.1) (Ψ z.val.1) (J z.val.1) (T z.val.1) a) z.val.2 := by
  obtain ⟨S,-,-,hSe,r,hr,-,-,hJs,hJpos,-,hRV,hleft,hright,-⟩ := hcoord
  obtain ⟨Q,-,hrad,h0,h1,hmd,hpar⟩ := hTeq
  have hv := hRV z.property
  have hp : z.val.1 ∈ e.baseSet := hSe hv.1
  have hzB : (z.val.1, z.val.2) ∈ B.dom := hDB z.property
  have hq : z.val.2 ∈ (B.fixed z.val.1).dom := (B.fixed_target z.val.2).mpr hzB
  have hfr := radialFrame_wrapped g hEnorm c B e k D f Q hrad h0 hmd hpar T h1
    Φ Ψ hΦe hΨe z
  have hco := coefficientSmooth_of_joint g k hcoef a
  have hsu := successorTransportAtOne_of_transport g k K Φ Ψ J T D htrans z a
  have hge := radialGradientDerivative_alternating g hEnorm c B e k Φ Ψ hΦe hΨe hp hzB
  have hja := derivWithin_density_ratio_joint g hEnorm c B e Φ Ψ J hΦe hΨe hJe hp hzB
  have he : ContMDiffAt I 𝓘(ℝ, ℝ) 2 (branchEnergy g (B.fixed z.val.1)) z.val.2 :=
    ((contMDiffOn_branchEnergy (B.fixed z.val.1) z.val.2 hq).contMDiffAt
      ((B.fixed z.val.1).hom.open_target.mem_nhds hq)).of_le (by simp)
  have hei := branchEnergy_eikonal (B.fixed z.val.1) hq
  have h := alternating_gradient_residual_core g k hr hD hJs hJpos hRV hleft hright hco
    z.property
  exact h hfr.1 hfr.2 hsu hge hja he hei

/-- The packaged statements of a common branch, extended by the fixed-branch domain and
energy regularity, the gradient transport recurrence and the exact Gaussian residual. -/
private theorem common_branch_gradient_residual
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm g) (c : M)
    (B : DiagonalInverseBranch g hEnorm c)
    (e : Bundle.Trivialization E (π E (TangentSpace I : M → Type _)))
    [MemTrivializationAtlas e] (k : ℕ)
    (f : Bundle.Trivialization (E [⋀^Fin k]→L[ℝ] ℝ)
      (π (E [⋀^Fin k]→L[ℝ] ℝ) (fun p : M => TangentSpace I p [⋀^Fin k]→L[ℝ] ℝ)))
    [MemTrivializationAtlas f]
    (K : ∀ q : M, (TangentSpace I q [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ]
      (TangentSpace I q [⋀^Fin k]→L[ℝ] ℝ))
    (Φ : M → E → M) (Ψ : M → M → E) (J : M → E → ℝ)
    (hΦe : Φ = fun p v => expMapIntrinsic g hEnorm p (e.symmL ℝ p v))
    (hΨe : Ψ = fun p q => (e (B.inv (p,q))).2)
    (hJe : J = fun p v => paramDensity g (Φ p) v / paramDensity g (Φ p) 0)
    (D : Set (M × M)) (hD : IsOpen D) (hDB : D ⊆ B.dom)
    (T : M → ∀ q : M, (E [⋀^Fin k]→L[ℝ] ℝ) ≃L[ℝ]
      (TangentSpace I q [⋀^Fin k]→L[ℝ] ℝ))
    {P1 P2 P3 : Prop}
    (hall : P1 ∧ P2 ∧ P3 ∧
        (let δ := fun (t : ℝ) (z : D) => expMapIntrinsic g hEnorm z.val.1
           (e.symmL ℝ z.val.1 (t • (e (B.inv z.val)).2))
         ∃ Q : ∀ t : ℝ, ∀ z : D, (E [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ]
             (TangentSpace I (δ t z) [⋀^Fin k]→L[ℝ] ℝ),
           (∀ z : D, δ 0 z = z.val.1 ∧ δ 1 z = z.val.2) ∧
           (∀ z : D, ∀ t ∈ Icc (0:ℝ) 1,
             (z.val.1,δ t z) ∈ D ∧
             (e (B.inv (z.val.1,δ t z))).2 = t • (e (B.inv z.val)).2) ∧
           (∀ z : D, ∀ a : E [⋀^Fin k]→L[ℝ] ℝ, Q 0 z a = f.symmL ℝ z.val.1 a) ∧
           (∀ z : D, ∀ a : E [⋀^Fin k]→L[ℝ] ℝ, Q 1 z a = T z.val.1 z.val.2 a) ∧
           (∀ z : D, ∀ a : E [⋀^Fin k]→L[ℝ] ℝ,
             MDifferentiableOn 𝓘(ℝ,ℝ) (I.prod 𝓘(ℝ,E [⋀^Fin k]→L[ℝ] ℝ))
               (fun t => (⟨δ t z,Q t z a⟩ : TotalSpace (E [⋀^Fin k]→L[ℝ] ℝ)
                 (fun p : M => TangentSpace I p [⋀^Fin k]→L[ℝ] ℝ))) (Icc (0:ℝ) 1)) ∧
           ∀ z : D, ∀ a : E [⋀^Fin k]→L[ℝ] ℝ, ∀ t ∈ Icc (0:ℝ) 1,
             (residualAlternatingConnection g k).derivAlongWithin
               (fun s => δ s z) (fun s => Q s z a) (Icc (0:ℝ) 1) t = 0) ∧
        (∃ S : Set M, IsOpen S ∧ c ∈ S ∧ S ⊆ e.baseSet ∧
          ∃ r : ℝ, 0 < r ∧
            ContMDiffOn (I.prod 𝓘(ℝ,E)) I ∞ (Function.uncurry Φ)
              (S ×ˢ Metric.ball (0:E) r) ∧
            ContMDiffOn (I.prod I) 𝓘(ℝ,E) ∞ (Function.uncurry Ψ) D ∧
            ContMDiffOn (I.prod 𝓘(ℝ,E)) 𝓘(ℝ,ℝ) ∞ (Function.uncurry J)
              (S ×ˢ Metric.ball (0:E) r) ∧
            (∀ z ∈ S ×ˢ Metric.ball (0:E) r, 0 < J z.1 z.2) ∧
            MapsTo (fun z : M × E => (z.1,Φ z.1 z.2)) (S ×ˢ Metric.ball (0:E) r) D ∧
            MapsTo (fun z : M × M => (z.1,Ψ z.1 z.2)) D (S ×ˢ Metric.ball (0:E) r) ∧
            (∀ z ∈ S ×ˢ Metric.ball (0:E) r, Ψ z.1 (Φ z.1 z.2) = z.2) ∧
            (∀ z ∈ D, Φ z.1 (Ψ z.1 z.2) = z.2) ∧
            ∀ p ∈ S, J p 0 = 1) ∧
        (∀ j : ℕ, ContMDiffOn ((I.prod 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] ℝ)).prod I)
          (I.prod 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] ℝ)) ∞
          (fun z : (M × (E [⋀^Fin k]→L[ℝ] ℝ)) × M =>
            (⟨z.2, bundleHeatCoefficientInCoordinates (F := E [⋀^Fin k]→L[ℝ] ℝ)
                (V := fun q : M => TangentSpace I q [⋀^Fin k]→L[ℝ] ℝ)
                g (residualAlternatingConnection g k) K
              (Φ z.1.1) (Ψ z.1.1) (J z.1.1) (T z.1.1) z.1.2 j z.2⟩ :
                TotalSpace (E [⋀^Fin k]→L[ℝ] ℝ)
                  (fun q => TangentSpace I q [⋀^Fin k]→L[ℝ] ℝ)))
          {z | (z.1.1,z.2) ∈ D}) ∧
        (∀ z : D, ∀ a : E [⋀^Fin k]→L[ℝ] ℝ, ∀ n : ℕ, ∀ t ∈ Icc (0:ℝ) 1,
          J z.val.1 (t • Ψ z.val.1 z.val.2) •
            (t • (residualAlternatingConnection g k).derivAlongWithin
              (fun s => Φ z.val.1 (s • Ψ z.val.1 z.val.2))
              (fun s => bundleHeatCoefficientInCoordinates
                  (F := E [⋀^Fin k]→L[ℝ] ℝ)
                  (V := fun q : M => TangentSpace I q [⋀^Fin k]→L[ℝ] ℝ)
                  g (residualAlternatingConnection g k) K (Φ z.val.1) (Ψ z.val.1)
                  (J z.val.1) (T z.val.1) a (n+1) (Φ z.val.1 (s • Ψ z.val.1 z.val.2)))
              (Icc (0:ℝ) 1) t +
              ((n:ℝ)+1) • bundleHeatCoefficientInCoordinates
                  (F := E [⋀^Fin k]→L[ℝ] ℝ)
                  (V := fun q : M => TangentSpace I q [⋀^Fin k]→L[ℝ] ℝ)
                  g (residualAlternatingConnection g k) K (Φ z.val.1) (Ψ z.val.1)
                  (J z.val.1) (T z.val.1) a (n+1) (Φ z.val.1 (t • Ψ z.val.1 z.val.2))) +
            (t * derivWithin (fun s : ℝ => J z.val.1 (s • Ψ z.val.1 z.val.2))
              (Icc (0:ℝ) 1) t / 2) •
              bundleHeatCoefficientInCoordinates
                  (F := E [⋀^Fin k]→L[ℝ] ℝ)
                  (V := fun q : M => TangentSpace I q [⋀^Fin k]→L[ℝ] ℝ)
                  g (residualAlternatingConnection g k) K (Φ z.val.1) (Ψ z.val.1)
                  (J z.val.1) (T z.val.1) a (n+1) (Φ z.val.1 (t • Ψ z.val.1 z.val.2)) =
            J z.val.1 (t • Ψ z.val.1 z.val.2) •
              (rawBundleConnLap g (residualAlternatingConnection g k)
                  (bundleHeatCoefficientInCoordinates
                  (F := E [⋀^Fin k]→L[ℝ] ℝ)
                  (V := fun q : M => TangentSpace I q [⋀^Fin k]→L[ℝ] ℝ)
                  g (residualAlternatingConnection g k) K (Φ z.val.1) (Ψ z.val.1)
                  (J z.val.1) (T z.val.1) a n)
                (Φ z.val.1 (t • Ψ z.val.1 z.val.2)) -
                K (Φ z.val.1 (t • Ψ z.val.1 z.val.2))
                  (bundleHeatCoefficientInCoordinates
                      (F := E [⋀^Fin k]→L[ℝ] ℝ)
                      (V := fun q : M => TangentSpace I q [⋀^Fin k]→L[ℝ] ℝ)
                      g (residualAlternatingConnection g k) K (Φ z.val.1) (Ψ z.val.1)
                      (J z.val.1) (T z.val.1) a n (Φ z.val.1 (t • Ψ z.val.1 z.val.2)))))) :
    P1 ∧ P2 ∧ P3 ∧
        (let δ := fun (t : ℝ) (z : D) => expMapIntrinsic g hEnorm z.val.1
           (e.symmL ℝ z.val.1 (t • (e (B.inv z.val)).2))
         ∃ Q : ∀ t : ℝ, ∀ z : D, (E [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ]
             (TangentSpace I (δ t z) [⋀^Fin k]→L[ℝ] ℝ),
           (∀ z : D, δ 0 z = z.val.1 ∧ δ 1 z = z.val.2) ∧
           (∀ z : D, ∀ t ∈ Icc (0:ℝ) 1,
             (z.val.1,δ t z) ∈ D ∧
             (e (B.inv (z.val.1,δ t z))).2 = t • (e (B.inv z.val)).2) ∧
           (∀ z : D, ∀ a : E [⋀^Fin k]→L[ℝ] ℝ, Q 0 z a = f.symmL ℝ z.val.1 a) ∧
           (∀ z : D, ∀ a : E [⋀^Fin k]→L[ℝ] ℝ, Q 1 z a = T z.val.1 z.val.2 a) ∧
           (∀ z : D, ∀ a : E [⋀^Fin k]→L[ℝ] ℝ,
             MDifferentiableOn 𝓘(ℝ,ℝ) (I.prod 𝓘(ℝ,E [⋀^Fin k]→L[ℝ] ℝ))
               (fun t => (⟨δ t z,Q t z a⟩ : TotalSpace (E [⋀^Fin k]→L[ℝ] ℝ)
                 (fun p : M => TangentSpace I p [⋀^Fin k]→L[ℝ] ℝ))) (Icc (0:ℝ) 1)) ∧
           ∀ z : D, ∀ a : E [⋀^Fin k]→L[ℝ] ℝ, ∀ t ∈ Icc (0:ℝ) 1,
             (residualAlternatingConnection g k).derivAlongWithin
               (fun s => δ s z) (fun s => Q s z a) (Icc (0:ℝ) 1) t = 0) ∧
        (∃ S : Set M, IsOpen S ∧ c ∈ S ∧ S ⊆ e.baseSet ∧
          ∃ r : ℝ, 0 < r ∧
            ContMDiffOn (I.prod 𝓘(ℝ,E)) I ∞ (Function.uncurry Φ)
              (S ×ˢ Metric.ball (0:E) r) ∧
            ContMDiffOn (I.prod I) 𝓘(ℝ,E) ∞ (Function.uncurry Ψ) D ∧
            ContMDiffOn (I.prod 𝓘(ℝ,E)) 𝓘(ℝ,ℝ) ∞ (Function.uncurry J)
              (S ×ˢ Metric.ball (0:E) r) ∧
            (∀ z ∈ S ×ˢ Metric.ball (0:E) r, 0 < J z.1 z.2) ∧
            MapsTo (fun z : M × E => (z.1,Φ z.1 z.2)) (S ×ˢ Metric.ball (0:E) r) D ∧
            MapsTo (fun z : M × M => (z.1,Ψ z.1 z.2)) D (S ×ˢ Metric.ball (0:E) r) ∧
            (∀ z ∈ S ×ˢ Metric.ball (0:E) r, Ψ z.1 (Φ z.1 z.2) = z.2) ∧
            (∀ z ∈ D, Φ z.1 (Ψ z.1 z.2) = z.2) ∧
            ∀ p ∈ S, J p 0 = 1) ∧
        (∀ j : ℕ, ContMDiffOn ((I.prod 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] ℝ)).prod I)
          (I.prod 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] ℝ)) ∞
          (fun z : (M × (E [⋀^Fin k]→L[ℝ] ℝ)) × M =>
            (⟨z.2, bundleHeatCoefficientInCoordinates (F := E [⋀^Fin k]→L[ℝ] ℝ)
                (V := fun q : M => TangentSpace I q [⋀^Fin k]→L[ℝ] ℝ)
                g (residualAlternatingConnection g k) K
              (Φ z.1.1) (Ψ z.1.1) (J z.1.1) (T z.1.1) z.1.2 j z.2⟩ :
                TotalSpace (E [⋀^Fin k]→L[ℝ] ℝ)
                  (fun q => TangentSpace I q [⋀^Fin k]→L[ℝ] ℝ)))
          {z | (z.1.1,z.2) ∈ D}) ∧
        (∀ z : D, ∀ a : E [⋀^Fin k]→L[ℝ] ℝ, ∀ n : ℕ, ∀ t ∈ Icc (0:ℝ) 1,
          J z.val.1 (t • Ψ z.val.1 z.val.2) •
            (t • (residualAlternatingConnection g k).derivAlongWithin
              (fun s => Φ z.val.1 (s • Ψ z.val.1 z.val.2))
              (fun s => bundleHeatCoefficientInCoordinates
                  (F := E [⋀^Fin k]→L[ℝ] ℝ)
                  (V := fun q : M => TangentSpace I q [⋀^Fin k]→L[ℝ] ℝ)
                  g (residualAlternatingConnection g k) K (Φ z.val.1) (Ψ z.val.1)
                  (J z.val.1) (T z.val.1) a (n+1) (Φ z.val.1 (s • Ψ z.val.1 z.val.2)))
              (Icc (0:ℝ) 1) t +
              ((n:ℝ)+1) • bundleHeatCoefficientInCoordinates
                  (F := E [⋀^Fin k]→L[ℝ] ℝ)
                  (V := fun q : M => TangentSpace I q [⋀^Fin k]→L[ℝ] ℝ)
                  g (residualAlternatingConnection g k) K (Φ z.val.1) (Ψ z.val.1)
                  (J z.val.1) (T z.val.1) a (n+1) (Φ z.val.1 (t • Ψ z.val.1 z.val.2))) +
            (t * derivWithin (fun s : ℝ => J z.val.1 (s • Ψ z.val.1 z.val.2))
              (Icc (0:ℝ) 1) t / 2) •
              bundleHeatCoefficientInCoordinates
                  (F := E [⋀^Fin k]→L[ℝ] ℝ)
                  (V := fun q : M => TangentSpace I q [⋀^Fin k]→L[ℝ] ℝ)
                  g (residualAlternatingConnection g k) K (Φ z.val.1) (Ψ z.val.1)
                  (J z.val.1) (T z.val.1) a (n+1) (Φ z.val.1 (t • Ψ z.val.1 z.val.2)) =
            J z.val.1 (t • Ψ z.val.1 z.val.2) •
              (rawBundleConnLap g (residualAlternatingConnection g k)
                  (bundleHeatCoefficientInCoordinates
                  (F := E [⋀^Fin k]→L[ℝ] ℝ)
                  (V := fun q : M => TangentSpace I q [⋀^Fin k]→L[ℝ] ℝ)
                  g (residualAlternatingConnection g k) K (Φ z.val.1) (Ψ z.val.1)
                  (J z.val.1) (T z.val.1) a n)
                (Φ z.val.1 (t • Ψ z.val.1 z.val.2)) -
                K (Φ z.val.1 (t • Ψ z.val.1 z.val.2))
                  (bundleHeatCoefficientInCoordinates
                      (F := E [⋀^Fin k]→L[ℝ] ℝ)
                      (V := fun q : M => TangentSpace I q [⋀^Fin k]→L[ℝ] ℝ)
                      g (residualAlternatingConnection g k) K (Φ z.val.1) (Ψ z.val.1)
                      (J z.val.1) (T z.val.1) a n (Φ z.val.1 (t • Ψ z.val.1 z.val.2))))) ∧
        (∀ z ∈ D, z.2 ∈ (B.fixed z.1).dom) ∧
        (∀ z ∈ D, ContMDiffAt I 𝓘(ℝ, ℝ) 2 (branchEnergy g (B.fixed z.1)) z.2) ∧
        (∀ z ∈ D, ∀ a : E [⋀^Fin k]→L[ℝ] ℝ, ∀ n : ℕ,
          (residualAlternatingConnection g k) (bundleHeatCoefficientInCoordinates
              (F := E [⋀^Fin k]→L[ℝ] ℝ)
              (V := fun q : M => TangentSpace I q [⋀^Fin k]→L[ℝ] ℝ)
              g (residualAlternatingConnection g k) K (Φ z.1) (Ψ z.1)
              (J z.1) (T z.1) a n) z.2
              (gradientFun g (branchEnergy g (B.fixed z.1)) z.2) +
            ((n : ℝ) + (laplacian (LeviCivita g) g (branchEnergy g (B.fixed z.1)) z.2 -
              Module.finrank ℝ E) / 2) • bundleHeatCoefficientInCoordinates
                  (F := E [⋀^Fin k]→L[ℝ] ℝ)
                  (V := fun q : M => TangentSpace I q [⋀^Fin k]→L[ℝ] ℝ)
                  g (residualAlternatingConnection g k) K (Φ z.1) (Ψ z.1)
                  (J z.1) (T z.1) a n z.2 =
          match n with
          | 0 => 0
          | j + 1 => rawBundleConnLap g (residualAlternatingConnection g k)
              (bundleHeatCoefficientInCoordinates
              (F := E [⋀^Fin k]→L[ℝ] ℝ)
              (V := fun q : M => TangentSpace I q [⋀^Fin k]→L[ℝ] ℝ)
              g (residualAlternatingConnection g k) K (Φ z.1) (Ψ z.1)
              (J z.1) (T z.1) a j) z.2 -
              K z.2 (bundleHeatCoefficientInCoordinates
                  (F := E [⋀^Fin k]→L[ℝ] ℝ)
                  (V := fun q : M => TangentSpace I q [⋀^Fin k]→L[ℝ] ℝ)
                  g (residualAlternatingConnection g k) K (Φ z.1) (Ψ z.1)
                  (J z.1) (T z.1) a j z.2)) ∧
        ∀ z ∈ D, ∀ a : E [⋀^Fin k]→L[ℝ] ℝ, ∀ N : ℕ, ∀ s : ℝ, 0 < s →
          deriv (fun r => bundleGaussianPolynomial
              (V := fun q : M => TangentSpace I q [⋀^Fin k]→L[ℝ] ℝ)
              (Module.finrank ℝ E) (branchEnergy g (B.fixed z.1))
              (bundleHeatCoefficientInCoordinates
                  (F := E [⋀^Fin k]→L[ℝ] ℝ)
                  (V := fun q : M => TangentSpace I q [⋀^Fin k]→L[ℝ] ℝ)
                  g (residualAlternatingConnection g k) K (Φ z.1) (Ψ z.1)
                  (J z.1) (T z.1) a) N r z.2) s -
            (rawBundleConnLap g (residualAlternatingConnection g k)
              (bundleGaussianPolynomial
              (V := fun q : M => TangentSpace I q [⋀^Fin k]→L[ℝ] ℝ)
              (Module.finrank ℝ E) (branchEnergy g (B.fixed z.1))
              (bundleHeatCoefficientInCoordinates
                  (F := E [⋀^Fin k]→L[ℝ] ℝ)
                  (V := fun q : M => TangentSpace I q [⋀^Fin k]→L[ℝ] ℝ)
                  g (residualAlternatingConnection g k) K (Φ z.1) (Ψ z.1)
                  (J z.1) (T z.1) a) N s) z.2 -
              K z.2 (bundleGaussianPolynomial
              (V := fun q : M => TangentSpace I q [⋀^Fin k]→L[ℝ] ℝ)
              (Module.finrank ℝ E) (branchEnergy g (B.fixed z.1))
              (bundleHeatCoefficientInCoordinates
                  (F := E [⋀^Fin k]→L[ℝ] ℝ)
                  (V := fun q : M => TangentSpace I q [⋀^Fin k]→L[ℝ] ℝ)
                  g (residualAlternatingConnection g k) K (Φ z.1) (Ψ z.1)
                  (J z.1) (T z.1) a) N s z.2)) =
          (-((4 * Real.pi * s) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
            Real.exp (-branchEnergy g (B.fixed z.1) z.2 / (2 * s))) * s ^ N) •
            (rawBundleConnLap g (residualAlternatingConnection g k)
                (bundleHeatCoefficientInCoordinates
                (F := E [⋀^Fin k]→L[ℝ] ℝ)
                (V := fun q : M => TangentSpace I q [⋀^Fin k]→L[ℝ] ℝ)
                g (residualAlternatingConnection g k) K (Φ z.1) (Ψ z.1)
                (J z.1) (T z.1) a N) z.2 -
              K z.2 (bundleHeatCoefficientInCoordinates
                  (F := E [⋀^Fin k]→L[ℝ] ℝ)
                  (V := fun q : M => TangentSpace I q [⋀^Fin k]→L[ℝ] ℝ)
                  g (residualAlternatingConnection g k) K (Φ z.1) (Ψ z.1)
                  (J z.1) (T z.1) a N z.2)) := by
  obtain ⟨h1, h2, h3, hTeq, hcoord, hcoef, htrans⟩ := hall
  have hGR := fun (z : D) (a : E [⋀^Fin k]→L[ℝ] ℝ) =>
    common_branch_gradient_residual_wrapped g hEnorm c B e k f K Φ Ψ J hΦe hΨe hJe D hD hDB T
      hTeq hcoord hcoef htrans z a
  refine ⟨h1, h2, h3, hTeq, hcoord, hcoef, htrans, ?_, ?_, ?_, ?_⟩
  · intro z hz
    exact (B.fixed_target z.2).mpr (hDB hz)
  · intro z hz
    have hq : z.2 ∈ (B.fixed z.1).dom := (B.fixed_target z.2).mpr (hDB hz)
    exact ((contMDiffOn_branchEnergy (B.fixed z.1) z.2 hq).contMDiffAt
      ((B.fixed z.1).hom.open_target.mem_nhds hq)).of_le (by simp)
  · intro z hz a n
    have h : GradientTransportIdentity (F := E [⋀^Fin k]→L[ℝ] ℝ)
      (V := fun q : M => TangentSpace I q [⋀^Fin k]→L[ℝ] ℝ)
        g (residualAlternatingConnection g k) K (branchEnergy g (B.fixed z.1)) (Module.finrank ℝ E)
        (bundleHeatCoefficientInCoordinates
          (F := E [⋀^Fin k]→L[ℝ] ℝ)
          (V := fun q : M => TangentSpace I q [⋀^Fin k]→L[ℝ] ℝ)
          g (residualAlternatingConnection g k) K
          (Φ z.1) (Ψ z.1) (J z.1) (T z.1) a) z.2 := (hGR ⟨z, hz⟩ a).1
    exact gradientTransportIdentity_alternating g k K _ _ _ _ h n
  · intro z hz a N s hs
    have h : GaussianResidualIdentity (F := E [⋀^Fin k]→L[ℝ] ℝ)
      (V := fun q : M => TangentSpace I q [⋀^Fin k]→L[ℝ] ℝ)
        g (residualAlternatingConnection g k) K (branchEnergy g (B.fixed z.1)) (Module.finrank ℝ E)
        (bundleHeatCoefficientInCoordinates
          (F := E [⋀^Fin k]→L[ℝ] ℝ)
          (V := fun q : M => TangentSpace I q [⋀^Fin k]→L[ℝ] ℝ)
          g (residualAlternatingConnection g k) K
          (Φ z.1) (Ψ z.1) (J z.1) (T z.1) a) z.2 := (hGR ⟨z, hz⟩ a).2
    exact gaussianResidualIdentity_alternating g k K _ _ _ _ h N s hs

/-- Actual alternating heat coefficients on one common normal branch: besides the joint
smoothness package and every successor radial transport equation, they satisfy the covariant
gradient transport recurrence against the gradient of the fixed-centre branch energy, and
every uncut joint Gaussian polynomial has exactly its last coefficient source as residual.
The domain is the one of the transport theorem; on it every output point lies in the domain
of the fixed branch at its centre, where the branch energy is smooth. -/
theorem exists_radial_alternating_heat_coefficients_joint_residual
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm g) (c : M)
    (B : DiagonalInverseBranch g hEnorm c)
    (e : Bundle.Trivialization E (π E (TangentSpace I : M → Type _)))
    [MemTrivializationAtlas e] (hc : c ∈ e.baseSet) (k : ℕ)
    (f : Bundle.Trivialization (E [⋀^Fin k]→L[ℝ] ℝ)
      (π (E [⋀^Fin k]→L[ℝ] ℝ) (fun p : M => TangentSpace I p [⋀^Fin k]→L[ℝ] ℝ)))
    [MemTrivializationAtlas f] (hcf : c ∈ f.baseSet)
    (K : ∀ q : M, (TangentSpace I q [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ]
      (TangentSpace I q [⋀^Fin k]→L[ℝ] ℝ))
    (hK : ContMDiff I
      (I.prod 𝓘(ℝ, (E [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ] (E [⋀^Fin k]→L[ℝ] ℝ))) ∞
      (fun q => (⟨q,K q⟩ : TotalSpace
        ((E [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ] (E [⋀^Fin k]→L[ℝ] ℝ))
        (fun q : M => (TangentSpace I q [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ]
          (TangentSpace I q [⋀^Fin k]→L[ℝ] ℝ))))) :
    let Φ : M → E → M := fun p v => expMapIntrinsic g hEnorm p (e.symmL ℝ p v)
    let Ψ : M → M → E := fun p q => (e (B.inv (p,q))).2
    let J : M → E → ℝ := fun p v => paramDensity g (Φ p) v / paramDensity g (Φ p) 0
    ∃ D : Set (M × M), IsOpen D ∧ (c,c) ∈ D ∧ D ⊆ B.dom ∧
      (∀ z ∈ D, z.1 ∈ f.baseSet) ∧
      ∃ T : M → ∀ q : M, (E [⋀^Fin k]→L[ℝ] ℝ) ≃L[ℝ]
          (TangentSpace I q [⋀^Fin k]→L[ℝ] ℝ),
        let C := fun (p : M) (a : E [⋀^Fin k]→L[ℝ] ℝ) (n : ℕ) =>
          bundleHeatCoefficientInCoordinates
            (F := E [⋀^Fin k]→L[ℝ] ℝ)
            (V := fun q : M => TangentSpace I q [⋀^Fin k]→L[ℝ] ℝ)
            g (residualAlternatingConnection g k) K
            (Φ p) (Ψ p) (J p) (T p) a n
        ContMDiffOn (I.prod I)
          (I.prod 𝓘(ℝ, (E [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ] (E [⋀^Fin k]→L[ℝ] ℝ))) ∞
          (fun z : M × M => (⟨z.2, (T z.1 z.2).toContinuousLinearMap⟩ :
            TotalSpace ((E [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ] (E [⋀^Fin k]→L[ℝ] ℝ))
              (fun q => (E [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ]
                (TangentSpace I q [⋀^Fin k]→L[ℝ] ℝ)))) D ∧
        ContMDiffOn (I.prod I)
          (I.prod 𝓘(ℝ, (E [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ] (E [⋀^Fin k]→L[ℝ] ℝ))) ∞
          (fun z : M × M => (⟨z.2, (T z.1 z.2).symm.toContinuousLinearMap⟩ :
            TotalSpace ((E [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ] (E [⋀^Fin k]→L[ℝ] ℝ))
              (fun q => (TangentSpace I q [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ]
                (E [⋀^Fin k]→L[ℝ] ℝ)))) D ∧
        (∀ p : M, (p,p) ∈ D → ∀ᶠ q in 𝓝 p, ∀ a : E [⋀^Fin k]→L[ℝ] ℝ,
          T p q a = radialTransportAlternatingSection g p (f.symmL ℝ p a) q) ∧
        (let δ := fun (t : ℝ) (z : D) => expMapIntrinsic g hEnorm z.val.1
           (e.symmL ℝ z.val.1 (t • (e (B.inv z.val)).2))
         ∃ Q : ∀ t : ℝ, ∀ z : D, (E [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ]
             (TangentSpace I (δ t z) [⋀^Fin k]→L[ℝ] ℝ),
           (∀ z : D, δ 0 z = z.val.1 ∧ δ 1 z = z.val.2) ∧
           (∀ z : D, ∀ t ∈ Icc (0:ℝ) 1,
             (z.val.1,δ t z) ∈ D ∧
             (e (B.inv (z.val.1,δ t z))).2 = t • (e (B.inv z.val)).2) ∧
           (∀ z : D, ∀ a : E [⋀^Fin k]→L[ℝ] ℝ, Q 0 z a = f.symmL ℝ z.val.1 a) ∧
           (∀ z : D, ∀ a : E [⋀^Fin k]→L[ℝ] ℝ, Q 1 z a = T z.val.1 z.val.2 a) ∧
           (∀ z : D, ∀ a : E [⋀^Fin k]→L[ℝ] ℝ,
             MDifferentiableOn 𝓘(ℝ,ℝ) (I.prod 𝓘(ℝ,E [⋀^Fin k]→L[ℝ] ℝ))
               (fun t => (⟨δ t z,Q t z a⟩ : TotalSpace (E [⋀^Fin k]→L[ℝ] ℝ)
                 (fun p : M => TangentSpace I p [⋀^Fin k]→L[ℝ] ℝ))) (Icc (0:ℝ) 1)) ∧
           ∀ z : D, ∀ a : E [⋀^Fin k]→L[ℝ] ℝ, ∀ t ∈ Icc (0:ℝ) 1,
             (residualAlternatingConnection g k).derivAlongWithin
               (fun s => δ s z) (fun s => Q s z a) (Icc (0:ℝ) 1) t = 0) ∧
        (∃ S : Set M, IsOpen S ∧ c ∈ S ∧ S ⊆ e.baseSet ∧
          ∃ r : ℝ, 0 < r ∧
            ContMDiffOn (I.prod 𝓘(ℝ,E)) I ∞ (Function.uncurry Φ)
              (S ×ˢ Metric.ball (0:E) r) ∧
            ContMDiffOn (I.prod I) 𝓘(ℝ,E) ∞ (Function.uncurry Ψ) D ∧
            ContMDiffOn (I.prod 𝓘(ℝ,E)) 𝓘(ℝ,ℝ) ∞ (Function.uncurry J)
              (S ×ˢ Metric.ball (0:E) r) ∧
            (∀ z ∈ S ×ˢ Metric.ball (0:E) r, 0 < J z.1 z.2) ∧
            MapsTo (fun z : M × E => (z.1,Φ z.1 z.2)) (S ×ˢ Metric.ball (0:E) r) D ∧
            MapsTo (fun z : M × M => (z.1,Ψ z.1 z.2)) D (S ×ˢ Metric.ball (0:E) r) ∧
            (∀ z ∈ S ×ˢ Metric.ball (0:E) r, Ψ z.1 (Φ z.1 z.2) = z.2) ∧
            (∀ z ∈ D, Φ z.1 (Ψ z.1 z.2) = z.2) ∧
            ∀ p ∈ S, J p 0 = 1) ∧
        (∀ j : ℕ, ContMDiffOn ((I.prod 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] ℝ)).prod I)
          (I.prod 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] ℝ)) ∞
          (fun z : (M × (E [⋀^Fin k]→L[ℝ] ℝ)) × M =>
            (⟨z.2, bundleHeatCoefficientInCoordinates (F := E [⋀^Fin k]→L[ℝ] ℝ)
                (V := fun q : M => TangentSpace I q [⋀^Fin k]→L[ℝ] ℝ)
                g (residualAlternatingConnection g k) K
              (Φ z.1.1) (Ψ z.1.1) (J z.1.1) (T z.1.1) z.1.2 j z.2⟩ :
                TotalSpace (E [⋀^Fin k]→L[ℝ] ℝ)
                  (fun q => TangentSpace I q [⋀^Fin k]→L[ℝ] ℝ)))
          {z | (z.1.1,z.2) ∈ D}) ∧
        (∀ z : D, ∀ a : E [⋀^Fin k]→L[ℝ] ℝ, ∀ n : ℕ, ∀ t ∈ Icc (0:ℝ) 1,
          J z.val.1 (t • Ψ z.val.1 z.val.2) •
            (t • (residualAlternatingConnection g k).derivAlongWithin
              (fun s => Φ z.val.1 (s • Ψ z.val.1 z.val.2))
              (fun s => C z.val.1 a (n+1) (Φ z.val.1 (s • Ψ z.val.1 z.val.2)))
              (Icc (0:ℝ) 1) t +
              ((n:ℝ)+1) • C z.val.1 a (n+1) (Φ z.val.1 (t • Ψ z.val.1 z.val.2))) +
            (t * derivWithin (fun s : ℝ => J z.val.1 (s • Ψ z.val.1 z.val.2))
              (Icc (0:ℝ) 1) t / 2) •
              C z.val.1 a (n+1) (Φ z.val.1 (t • Ψ z.val.1 z.val.2)) =
            J z.val.1 (t • Ψ z.val.1 z.val.2) •
              (rawBundleConnLap g (residualAlternatingConnection g k) (C z.val.1 a n)
                (Φ z.val.1 (t • Ψ z.val.1 z.val.2)) -
                K (Φ z.val.1 (t • Ψ z.val.1 z.val.2))
                  (C z.val.1 a n (Φ z.val.1 (t • Ψ z.val.1 z.val.2))))) ∧
        (∀ z ∈ D, z.2 ∈ (B.fixed z.1).dom) ∧
        (∀ z ∈ D, ContMDiffAt I 𝓘(ℝ, ℝ) 2 (branchEnergy g (B.fixed z.1)) z.2) ∧
        (∀ z ∈ D, ∀ a : E [⋀^Fin k]→L[ℝ] ℝ, ∀ n : ℕ,
          (residualAlternatingConnection g k) (C z.1 a n) z.2
              (gradientFun g (branchEnergy g (B.fixed z.1)) z.2) +
            ((n : ℝ) + (laplacian (LeviCivita g) g (branchEnergy g (B.fixed z.1)) z.2 -
              Module.finrank ℝ E) / 2) • C z.1 a n z.2 =
          match n with
          | 0 => 0
          | j + 1 => rawBundleConnLap g (residualAlternatingConnection g k) (C z.1 a j) z.2 -
              K z.2 (C z.1 a j z.2)) ∧
        ∀ z ∈ D, ∀ a : E [⋀^Fin k]→L[ℝ] ℝ, ∀ N : ℕ, ∀ s : ℝ, 0 < s →
          deriv (fun r => bundleGaussianPolynomial
              (V := fun q : M => TangentSpace I q [⋀^Fin k]→L[ℝ] ℝ)
              (Module.finrank ℝ E) (branchEnergy g (B.fixed z.1))
              (C z.1 a) N r z.2) s -
            (rawBundleConnLap g (residualAlternatingConnection g k)
              (bundleGaussianPolynomial
              (V := fun q : M => TangentSpace I q [⋀^Fin k]→L[ℝ] ℝ)
              (Module.finrank ℝ E) (branchEnergy g (B.fixed z.1))
              (C z.1 a) N s) z.2 -
              K z.2 (bundleGaussianPolynomial
              (V := fun q : M => TangentSpace I q [⋀^Fin k]→L[ℝ] ℝ)
              (Module.finrank ℝ E) (branchEnergy g (B.fixed z.1))
              (C z.1 a) N s z.2)) =
          (-((4 * Real.pi * s) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
            Real.exp (-branchEnergy g (B.fixed z.1) z.2 / (2 * s))) * s ^ N) •
            (rawBundleConnLap g (residualAlternatingConnection g k) (C z.1 a N) z.2 -
              K z.2 (C z.1 a N z.2)) := by
  intro Φ Ψ J
  obtain ⟨D,hD,hcD,hDB,hDf,T,hall⟩ :=
    exists_radial_alternating_heat_coefficients_joint_transport g hEnorm c B e hc k f hcf K hK
  refine ⟨D,hD,hcD,hDB,hDf,T,?_⟩
  intro C
  exact common_branch_gradient_residual g hEnorm c B e k f K Φ Ψ J rfl rfl rfl D hD hDB T hall

end DifferentialGeometry.Geometry.Riemannian.Variation
end
