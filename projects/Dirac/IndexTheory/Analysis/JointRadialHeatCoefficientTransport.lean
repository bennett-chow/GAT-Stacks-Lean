import IndexTheory.Geometry.TwoFormCurvaturePotential
import IndexTheory.Analysis.BundleHeatCoefficientCoordinates
import IndexTheory.Connection.JointRadialAlternatingTransport
import DifferentialGeometry.Bundle.Equiv
import DifferentialGeometry.Bundle.ContinuousLinearMapSection.PointwiseSmoothness
import DifferentialGeometry.Geometry.Comparison.Volume.ExponentialDensity
import IndexTheory.Analysis.JointRadialHeatCoefficient
import IndexTheory.Analysis.BundleHeatCoefficientTransport
import IndexTheory.Connection.RadialParallelTransportScaling

/-! # Radial transport for the joint alternating heat coefficients on a common normal branch

The supplied-coordinate transport engine `bundleHeatCoefficientInCoordinates_transport`
is first combined, for an abstract bundle and abstract jointly smooth coordinates, with the
joint smoothness of the coefficient source.  The result is then specialized to the
alternating bundle, the common diagonal inverse exponential branch and the radial
parallel frame, giving every successor transport equation jointly in the centre.

Implementation note.  The alternating connection is declared while the model norm on
`TangentSpace` is still an instance, whereas the statements below are elaborated with the
norm of the Riemannian bundle structure.  Specializing an abstract normed-fibre statement to
the alternating bundle therefore costs a definitional unfolding of the bundle structures for
every bundle-dependent hypothesis.  To keep each elaboration problem small, every such
hypothesis and the conclusion of the abstract theorem are stated through `Prop`-valued
wrappers (`PotentialSmooth`, `InverseFrameSmooth`, `CoefficientSmooth`, `RadialFrameMDiff`,
`RadialFrameParallel`, `SuccessorTransportIdentity`), and each wrapper is converted to and
from its explicit alternating form in a separate one-line lemma. -/
noncomputable section
open Bundle Manifold Set Filter DifferentialGeometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Riemannian.Exponential
open DifferentialGeometry.Analysis.HeatEquation
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Analysis.HeatEquation
section GenericCore
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [BoundarylessManifold I M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, NormedSpace ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]
  {EP : Type*} [NormedAddCommGroup EP] [NormedSpace ℝ EP]
  {HP : Type*} [TopologicalSpace HP] {IP : ModelWithCorners ℝ EP HP}
  {P : Type*} [TopologicalSpace P] [ChartedSpace HP P] [IsManifold IP ∞ P]

private local instance : IsManifold IP 1 P := IsManifold.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ ∞)
private local instance : IsManifold I 1 M := IsManifold.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ ∞)

/-- The weighted source of the next coefficient is jointly smooth in the parameter and the
coordinate vector whenever the current coefficient is jointly smooth. -/
private theorem contMDiffOn_coefficient_source_partial
    (g : SmoothRiemannianMetric I M) (cov : CovariantDerivative I F V)
    (hcov : CovariantDerivative.ContMDiffCovariantDerivative cov ∞)
    {K : ∀ q, V q →L[ℝ] V q}
    (hK : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] F)) ∞
      (fun q => (⟨q, K q⟩ : TotalSpace (F →L[ℝ] F) (fun q => V q →L[ℝ] V q))))
    {Φ : P → E → M} {J : P → E → ℝ} {T : P → ∀ q, F ≃L[ℝ] V q} {σ : P → ∀ q, V q}
    {W : Set (P × E)} {D : Set (P × M)} (hD : IsOpen D)
    (hΦ : ContMDiffOn (IP.prod 𝓘(ℝ, E)) I ∞ (Function.uncurry Φ) W)
    (hJ : ContMDiffOn (IP.prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞ (Function.uncurry J) W)
    (hJpos : ∀ z ∈ W, 0 < J z.1 z.2)
    (hΦD : MapsTo (fun z : P × E => (z.1, Φ z.1 z.2)) W D)
    (hTi : ContMDiffOn (IP.prod I) (I.prod 𝓘(ℝ, F →L[ℝ] F)) ∞
      (fun z => (⟨z.2, (T z.1 z.2).symm.toContinuousLinearMap⟩ :
        TotalSpace (F →L[ℝ] F) (fun q => V q →L[ℝ] F))) D)
    (hσ : ContMDiffOn (IP.prod I) (I.prod 𝓘(ℝ, F)) ∞
      (fun z => (⟨z.2, σ z.1 z.2⟩ : TotalSpace F V)) D) :
    ContMDiffOn (IP.prod 𝓘(ℝ, E)) 𝓘(ℝ, F) ∞
      (fun z : P × E => Real.sqrt (J z.1 z.2) • (T z.1 (Φ z.1 z.2)).symm
        (rawBundleConnLap g cov (σ z.1) (Φ z.1 z.2) -
          K (Φ z.1 z.2) (σ z.1 (Φ z.1 z.2)))) W := by
  have hsqrt : ContMDiffOn (IP.prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞
      (fun z : P × E => Real.sqrt (J z.1 z.2)) W := by
    intro z hz
    exact (Real.contDiffAt_sqrt (hJpos z hz).ne').contMDiffAt.comp_contMDiffWithinAt z
      (hJ z hz)
  have hA : ContMDiffOn (IP.prod 𝓘(ℝ, E)) (IP.prod I) ∞
      (fun z : P × E => (z.1, Φ z.1 z.2)) W := contMDiffOn_fst.prodMk hΦ
  have hΔ := contMDiffOn_rawBundleConnLap_partial g cov hcov hD (σ := σ) hσ
  have hpot := (hK.comp contMDiff_snd).contMDiffOn.clm_bundle_apply hσ
  have hsource : ContMDiffOn (IP.prod I) (I.prod 𝓘(ℝ, F)) ∞
      (fun z => (⟨z.2, rawBundleConnLap g cov (σ z.1) z.2 - K z.2 (σ z.1 z.2)⟩ :
        TotalSpace F V)) D := by
    simpa only [neg_one_smul, sub_eq_add_neg] using
      hΔ.add_bundle ((contMDiffOn_const (c := (-1 : ℝ))).smul_bundle hpot)
  have hback : ContMDiffOn (IP.prod I) 𝓘(ℝ, F) ∞
      (fun z => (T z.1 z.2).symm
        (rawBundleConnLap g cov (σ z.1) z.2 - K z.2 (σ z.1 z.2))) D := by
    have h := hTi.clm_bundle_apply (F₂ := F) (E₂ := Trivial M F) hsource
    intro z hz
    simpa using (contMDiffWithinAt_totalSpace.mp (h z hz)).2
  exact hsqrt.smul (hback.comp hA hΦD)

/-- A fixed parameter slice of the weighted source is continuously differentiable. -/
private theorem contDiffOn_coefficient_source_slice
    (g : SmoothRiemannianMetric I M) (cov : CovariantDerivative I F V)
    (hcov : CovariantDerivative.ContMDiffCovariantDerivative cov ∞)
    {K : ∀ q, V q →L[ℝ] V q}
    (hK : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] F)) ∞
      (fun q => (⟨q, K q⟩ : TotalSpace (F →L[ℝ] F) (fun q => V q →L[ℝ] V q))))
    {Φ : P → E → M} {J : P → E → ℝ} {T : P → ∀ q, F ≃L[ℝ] V q} {σ : P → ∀ q, V q}
    {S : Set P} {U : Set E} {D : Set (P × M)} (hD : IsOpen D)
    (hΦ : ContMDiffOn (IP.prod 𝓘(ℝ, E)) I ∞ (Function.uncurry Φ) (S ×ˢ U))
    (hJ : ContMDiffOn (IP.prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞ (Function.uncurry J) (S ×ˢ U))
    (hJpos : ∀ z ∈ S ×ˢ U, 0 < J z.1 z.2)
    (hΦD : MapsTo (fun z : P × E => (z.1, Φ z.1 z.2)) (S ×ˢ U) D)
    (hTi : ContMDiffOn (IP.prod I) (I.prod 𝓘(ℝ, F →L[ℝ] F)) ∞
      (fun z => (⟨z.2, (T z.1 z.2).symm.toContinuousLinearMap⟩ :
        TotalSpace (F →L[ℝ] F) (fun q => V q →L[ℝ] F))) D)
    (hσ : ContMDiffOn (IP.prod I) (I.prod 𝓘(ℝ, F)) ∞
      (fun z => (⟨z.2, σ z.1 z.2⟩ : TotalSpace F V)) D)
    {p : P} (hp : p ∈ S) :
    ContDiffOn ℝ 1
      (fun v : E => Real.sqrt (J p v) • (T p (Φ p v)).symm
        (rawBundleConnLap g cov (σ p) (Φ p v) - K (Φ p v) (σ p (Φ p v)))) U := by
  have h := contMDiffOn_coefficient_source_partial g cov hcov hK
    (Φ := Φ) (J := J) (T := T) (σ := σ) hD hΦ hJ hJpos hΦD hTi hσ
  exact ((h.comp (contMDiff_const.prodMk contMDiff_id).contMDiffOn
    (fun v hv => (show (p, v) ∈ S ×ˢ U from ⟨hp, hv⟩))).contDiffOn.of_le (by simp))

/-- Smoothness of a bundle potential, as a section of the endomorphism bundle.
The wrappers below let each specialization to a concrete bundle be checked once, in a
small term, instead of inside one large unification problem. -/
private def PotentialSmooth (K : ∀ q, V q →L[ℝ] V q) : Prop :=
  ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] F)) ∞
    (fun q => (⟨q, K q⟩ : TotalSpace (F →L[ℝ] F) (fun q => V q →L[ℝ] V q)))

/-- Joint smoothness of the inverse of a parameterized frame. -/
private def InverseFrameSmooth (T : P → ∀ q, F ≃L[ℝ] V q) (D : Set (P × M)) : Prop :=
  ContMDiffOn (IP.prod I) (I.prod 𝓘(ℝ, F →L[ℝ] F)) ∞
    (fun z => (⟨z.2, (T z.1 z.2).symm.toContinuousLinearMap⟩ :
      TotalSpace (F →L[ℝ] F) (fun q => V q →L[ℝ] F))) D

/-- Joint smoothness of one coefficient of the supplied-coordinate recursion. -/
private def CoefficientSmooth
    (g : SmoothRiemannianMetric I M) (cov : CovariantDerivative I F V)
    (K : ∀ q, V q →L[ℝ] V q) (Φ : P → E → M) (Ψ : P → M → E) (J : P → E → ℝ)
    (T : P → ∀ q, F ≃L[ℝ] V q) (a : F) (n : ℕ) (D : Set (P × M)) : Prop :=
  ContMDiffOn (IP.prod I) (I.prod 𝓘(ℝ, F)) ∞
    (fun z => (⟨z.2, bundleHeatCoefficientInCoordinates g cov K
      (Φ z.1) (Ψ z.1) (J z.1) (T z.1) a n z.2⟩ : TotalSpace F V)) D

/-- Pointwise differentiability of a radial frame along the radial path of `v`.
The wrapper lets a specialization to a concrete bundle be checked once, in a small term. -/
private def RadialFrameMDiff (Φ : E → M) (T : ∀ q, F ≃L[ℝ] V q) (v : E) : Prop :=
  ∀ b : F, MDifferentiableOn 𝓘(ℝ,ℝ) (I.prod 𝓘(ℝ,F))
    (fun s => (⟨Φ (s • v), T (Φ (s • v)) b⟩ : TotalSpace F V)) (Icc (0:ℝ) 1)

/-- Parallelism of a radial frame along the radial path of `v`. -/
private def RadialFrameParallel (cov : CovariantDerivative I F V) (Φ : E → M)
    (T : ∀ q, F ≃L[ℝ] V q) (v : E) : Prop :=
  ∀ b : F, ∀ s ∈ Icc (0:ℝ) 1,
    cov.derivAlongWithin (fun u => Φ (u • v)) (fun u => T (Φ (u • v)) b) (Icc (0:ℝ) 1) s = 0

/-- The successor radial transport identity of the supplied-coordinate recursion at time `t`
along the radial path of `v`. -/
private def SuccessorTransportIdentity
    (g : SmoothRiemannianMetric I M) (cov : CovariantDerivative I F V)
    (K : ∀ q, V q →L[ℝ] V q) (Φ : E → M) (Ψ : M → E) (J : E → ℝ)
    (T : ∀ q, F ≃L[ℝ] V q) (a : F) (n : ℕ) (v : E) (t : ℝ) : Prop :=
  J (t • v) •
      (t • cov.derivAlongWithin (fun s => Φ (s • v))
        (fun s => bundleHeatCoefficientInCoordinates g cov K Φ Ψ J T a (n+1) (Φ (s • v)))
        (Icc (0:ℝ) 1) t +
        ((n:ℝ)+1) • bundleHeatCoefficientInCoordinates g cov K Φ Ψ J T a (n+1) (Φ (t • v))) +
      (t * derivWithin (fun s : ℝ => J (s • v)) (Icc (0:ℝ) 1) t / 2) •
        bundleHeatCoefficientInCoordinates g cov K Φ Ψ J T a (n+1) (Φ (t • v)) =
      J (t • v) •
        (rawBundleConnLap g cov (bundleHeatCoefficientInCoordinates g cov K Φ Ψ J T a n)
          (Φ (t • v)) -
          K (Φ (t • v)) (bundleHeatCoefficientInCoordinates g cov K Φ Ψ J T a n (Φ (t • v))))

/-- The successor transport equation of the supplied-coordinate recursion, for a jointly
smooth family of coordinates: the source regularity required by the fixed-parameter engine is
derived from the joint smoothness of the current coefficient. -/
private theorem bundleHeatCoefficientInCoordinates_transport_of_joint
    (g : SmoothRiemannianMetric I M) (cov : CovariantDerivative I F V)
    (hcov : CovariantDerivative.ContMDiffCovariantDerivative cov ∞)
    {K : ∀ q, V q →L[ℝ] V q} (hK : PotentialSmooth (I := I) (F := F) K)
    {Φ : P → E → M} {Ψ : P → M → E} {J : P → E → ℝ} {T : P → ∀ q, F ≃L[ℝ] V q}
    {S : Set P} {U : Set E} {D : Set (P × M)}
    (hU : IsOpen U) (hstar : StarConvex ℝ 0 U) (hD : IsOpen D)
    (hΦ : ContMDiffOn (IP.prod 𝓘(ℝ, E)) I ∞ (Function.uncurry Φ) (S ×ˢ U))
    (hJ : ContMDiffOn (IP.prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞ (Function.uncurry J) (S ×ˢ U))
    (hJpos : ∀ z ∈ S ×ˢ U, 0 < J z.1 z.2)
    (hΦD : MapsTo (fun z : P × E => (z.1, Φ z.1 z.2)) (S ×ˢ U) D)
    (hΨU : MapsTo (fun z : P × M => (z.1, Ψ z.1 z.2)) D (S ×ˢ U))
    (hleft : ∀ z ∈ S ×ˢ U, Ψ z.1 (Φ z.1 z.2) = z.2)
    (hTi : InverseFrameSmooth (I := I) (IP := IP) T D)
    (a : F) (n : ℕ)
    (hcoef : CoefficientSmooth (IP := IP) g cov K Φ Ψ J T a n D)
    {p : P} {q : M} (hpq : (p, q) ∈ D)
    (hT : RadialFrameMDiff (I := I) (Φ p) (T p) (Ψ p q))
    (hpar : RadialFrameParallel cov (Φ p) (T p) (Ψ p q))
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    SuccessorTransportIdentity g cov K (Φ p) (Ψ p) (J p) (T p) a n (Ψ p q) t := by
  have hv := hΨU hpq
  have hsrc := contDiffOn_coefficient_source_slice g cov hcov hK
    (Φ := Φ) (J := J) (T := T)
    (σ := fun p => bundleHeatCoefficientInCoordinates g cov K (Φ p) (Ψ p) (J p) (T p) a n)
    hD hΦ hJ hJpos hΦD hTi hcoef hv.1
  have hJp := hJ.comp (contMDiff_const.prodMk contMDiff_id).contMDiffOn
    (fun v hv' => (show (p, v) ∈ S ×ˢ U from ⟨hv.1, hv'⟩))
  exact bundleHeatCoefficientInCoordinates_transport g cov K (Φ p) (Ψ p) (J p) (T p) a n
    hU hstar (fun v hv' => hleft (p, v) ⟨hv.1, hv'⟩)
    (hJp.contDiffOn.of_le (by simp))
    (fun v hv' => hJpos (p, v) ⟨hv.1, hv'⟩) hsrc hv.2 hT hpar ht

end GenericCore
end DifferentialGeometry.Analysis.HeatEquation

namespace DifferentialGeometry.Geometry.Riemannian.Variation
variable {E : Type*} [normE : NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

private instance transportTangentFiberBundle : FiberBundle E (TangentSpace I : M → Type _) :=
  TangentSpace.fiberBundle (I := I) (M := M)

private instance transportTangentVectorBundle : VectorBundle ℝ E (TangentSpace I : M → Type _) :=
  TangentSpace.vectorBundle (I := I) (M := M)

private instance transportTangentSmoothVectorBundle :
    ContMDiffVectorBundle ∞ E (TangentSpace I : M → Type _) I := by
  have h : IsManifold I ∞ M := inferInstance
  have : IsManifold I (∞ + 1) M := h
  exact TangentBundle.contMDiffVectorBundle (I := I) (M := M)

private local instance (k : ℕ) : FiniteDimensional ℝ (E [⋀^Fin k]→L[ℝ] ℝ) :=
  (ContinuousAlternatingMap.elementaryCovectorBasis (k := k)
    (Module.finBasis ℝ E)).finiteDimensional_of_finite

private local instance transportModelFormTotalSpace (k : ℕ) :
    TopologicalSpace (TotalSpace (E [⋀^Fin k]→L[ℝ] ℝ)
      (Trivial M (E [⋀^Fin k]→L[ℝ] ℝ))) :=
  Trivial.topologicalSpace M (E [⋀^Fin k]→L[ℝ] ℝ)

private local instance transportModelFormFiberBundle (k : ℕ) :
    FiberBundle (E [⋀^Fin k]→L[ℝ] ℝ) (Trivial M (E [⋀^Fin k]→L[ℝ] ℝ)) :=
  Trivial.fiberBundle M (E [⋀^Fin k]→L[ℝ] ℝ)

private local instance transportModelFormVectorBundle (k : ℕ) :
    VectorBundle ℝ (E [⋀^Fin k]→L[ℝ] ℝ) (Trivial M (E [⋀^Fin k]→L[ℝ] ℝ)) :=
  Trivial.vectorBundle ℝ M (E [⋀^Fin k]→L[ℝ] ℝ)

private abbrev transportAlternatingConnection (g : SmoothRiemannianMetric I M) (k : ℕ) :=
  (LeviCivita g).alternating k


omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
private theorem transportAlternatingConnection_smooth
    (g : SmoothRiemannianMetric I M) (k : ℕ) :
    CovariantDerivative.ContMDiffCovariantDerivative (transportAlternatingConnection g k) ∞ :=
  inferInstance

attribute [-instance] DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedSpace
variable [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

private theorem transported_frame_regular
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
      (transportAlternatingConnection g k).derivAlongWithin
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
      (transportAlternatingConnection g k).derivAlongWithin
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
private theorem transported_frame_regular_coordinates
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
      (transportAlternatingConnection g k).derivAlongWithin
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
      (transportAlternatingConnection g k).derivAlongWithin
        (fun u => Φ z.val.1 (u • Ψ z.val.1 z.val.2))
        (fun u => T z.val.1 (Φ z.val.1 (u • Ψ z.val.1 z.val.2)) a) (Icc (0:ℝ) 1) τ = 0 := by
  subst hΦe hΨe
  exact transported_frame_regular g hEnorm c B e k D f Q hrad h0 hmd hpar T h1 z a

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M]
  [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M]
  [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] in
/-- Smoothness of an alternating bundle potential, in wrapped form. -/
private theorem potentialSmooth_alternating (k : ℕ)
    {K : ∀ q : M, (TangentSpace I q [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ]
      (TangentSpace I q [⋀^Fin k]→L[ℝ] ℝ)}
    (h : ContMDiff I
      (I.prod 𝓘(ℝ, (E [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ] (E [⋀^Fin k]→L[ℝ] ℝ))) ∞
      (fun q => (⟨q,K q⟩ : TotalSpace
        ((E [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ] (E [⋀^Fin k]→L[ℝ] ℝ))
        (fun q : M => (TangentSpace I q [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ]
          (TangentSpace I q [⋀^Fin k]→L[ℝ] ℝ))))) :
    PotentialSmooth (I := I) (F := E [⋀^Fin k]→L[ℝ] ℝ)
      (V := fun q : M => TangentSpace I q [⋀^Fin k]→L[ℝ] ℝ) K := h

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M]
  [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M]
  [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] in
/-- Joint smoothness of the inverse alternating frame, in wrapped form. -/
private theorem inverseFrameSmooth_alternating (k : ℕ)
    {T : M → ∀ q : M, (E [⋀^Fin k]→L[ℝ] ℝ) ≃L[ℝ]
      (TangentSpace I q [⋀^Fin k]→L[ℝ] ℝ)} {D : Set (M × M)}
    (h : ContMDiffOn (I.prod I)
      (I.prod 𝓘(ℝ, (E [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ] (E [⋀^Fin k]→L[ℝ] ℝ))) ∞
      (fun z : M × M => (⟨z.2,(T z.1 z.2).symm.toContinuousLinearMap⟩ :
        TotalSpace ((E [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ] (E [⋀^Fin k]→L[ℝ] ℝ))
          (fun q : M => (TangentSpace I q [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ]
            (E [⋀^Fin k]→L[ℝ] ℝ)))) D) :
    InverseFrameSmooth (I := I) (IP := I) (F := E [⋀^Fin k]→L[ℝ] ℝ)
      (V := fun q : M => TangentSpace I q [⋀^Fin k]→L[ℝ] ℝ) T D := h

omit [I.Boundaryless] [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M]
  [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] in
/-- Joint smoothness of one alternating coefficient, in wrapped form. -/
private theorem coefficientSmooth_alternating (g : SmoothRiemannianMetric I M) (k : ℕ)
    {K : ∀ q : M, (TangentSpace I q [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ]
      (TangentSpace I q [⋀^Fin k]→L[ℝ] ℝ)}
    {Φ : M → E → M} {Ψ : M → M → E} {J : M → E → ℝ}
    {T : M → ∀ q : M, (E [⋀^Fin k]→L[ℝ] ℝ) ≃L[ℝ]
      (TangentSpace I q [⋀^Fin k]→L[ℝ] ℝ)}
    {a : E [⋀^Fin k]→L[ℝ] ℝ} {n : ℕ} {D : Set (M × M)}
    (h : ContMDiffOn (I.prod I) (I.prod 𝓘(ℝ,E [⋀^Fin k]→L[ℝ] ℝ)) ∞
      (fun z : M × M => (⟨z.2, bundleHeatCoefficientInCoordinates
          (F := E [⋀^Fin k]→L[ℝ] ℝ)
          (V := fun q : M => TangentSpace I q [⋀^Fin k]→L[ℝ] ℝ)
          g (transportAlternatingConnection g k) K
          (Φ z.1) (Ψ z.1) (J z.1) (T z.1) a n z.2⟩ :
        TotalSpace (E [⋀^Fin k]→L[ℝ] ℝ)
          (fun q : M => TangentSpace I q [⋀^Fin k]→L[ℝ] ℝ))) D) :
    CoefficientSmooth (IP := I) (F := E [⋀^Fin k]→L[ℝ] ℝ)
      (V := fun q : M => TangentSpace I q [⋀^Fin k]→L[ℝ] ℝ)
      g (transportAlternatingConnection g k) K Φ Ψ J T a n D := h

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M]
  [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M]
  [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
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

omit [I.Boundaryless] [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M]
  [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] in
/-- Parallelism of a radial alternating frame, in wrapped form. -/
private theorem radialFrameParallel_alternating (g : SmoothRiemannianMetric I M) (k : ℕ)
    {Φ : E → M}
    {T : ∀ q : M, (E [⋀^Fin k]→L[ℝ] ℝ) ≃L[ℝ] (TangentSpace I q [⋀^Fin k]→L[ℝ] ℝ)} {v : E}
    (h : ∀ b : E [⋀^Fin k]→L[ℝ] ℝ, ∀ s ∈ Icc (0:ℝ) 1,
      (transportAlternatingConnection g k).derivAlongWithin
        (fun u => Φ (u • v)) (fun u => T (Φ (u • v)) b) (Icc (0:ℝ) 1) s = 0) :
    RadialFrameParallel (F := E [⋀^Fin k]→L[ℝ] ℝ)
      (V := fun q : M => TangentSpace I q [⋀^Fin k]→L[ℝ] ℝ)
      (transportAlternatingConnection g k) Φ T v := h

omit [I.Boundaryless] [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M]
  [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] in
/-- The wrapped successor transport identity is the explicit one on the alternating bundle. -/
private theorem successorTransportIdentity_alternating
    (g : SmoothRiemannianMetric I M) (k : ℕ)
    (K : ∀ q : M, (TangentSpace I q [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ]
      (TangentSpace I q [⋀^Fin k]→L[ℝ] ℝ))
    (Φ : E → M) (Ψ : M → E) (J : E → ℝ)
    (T : ∀ q : M, (E [⋀^Fin k]→L[ℝ] ℝ) ≃L[ℝ] (TangentSpace I q [⋀^Fin k]→L[ℝ] ℝ))
    (a : E [⋀^Fin k]→L[ℝ] ℝ) (n : ℕ) (v : E) (t : ℝ)
    (h : SuccessorTransportIdentity (F := E [⋀^Fin k]→L[ℝ] ℝ)
      (V := fun q : M => TangentSpace I q [⋀^Fin k]→L[ℝ] ℝ)
      g (transportAlternatingConnection g k) K Φ Ψ J T a n v t) :
    J (t • v) •
      (t • (transportAlternatingConnection g k).derivAlongWithin
        (fun s => Φ (s • v))
        (fun s => bundleHeatCoefficientInCoordinates
          (F := E [⋀^Fin k]→L[ℝ] ℝ)
          (V := fun q : M => TangentSpace I q [⋀^Fin k]→L[ℝ] ℝ)
          g (transportAlternatingConnection g k) K Φ Ψ J T a (n+1) (Φ (s • v)))
        (Icc (0:ℝ) 1) t +
        ((n:ℝ)+1) • bundleHeatCoefficientInCoordinates
          (F := E [⋀^Fin k]→L[ℝ] ℝ)
          (V := fun q : M => TangentSpace I q [⋀^Fin k]→L[ℝ] ℝ)
          g (transportAlternatingConnection g k) K Φ Ψ J T a (n+1) (Φ (t • v))) +
      (t * derivWithin (fun s : ℝ => J (s • v)) (Icc (0:ℝ) 1) t / 2) •
        bundleHeatCoefficientInCoordinates
          (F := E [⋀^Fin k]→L[ℝ] ℝ)
          (V := fun q : M => TangentSpace I q [⋀^Fin k]→L[ℝ] ℝ)
          g (transportAlternatingConnection g k) K Φ Ψ J T a (n+1) (Φ (t • v)) =
      J (t • v) •
        (rawBundleConnLap g (transportAlternatingConnection g k)
          (bundleHeatCoefficientInCoordinates
          (F := E [⋀^Fin k]→L[ℝ] ℝ)
          (V := fun q : M => TangentSpace I q [⋀^Fin k]→L[ℝ] ℝ)
          g (transportAlternatingConnection g k) K Φ Ψ J T a n)
          (Φ (t • v)) -
          K (Φ (t • v))
            (bundleHeatCoefficientInCoordinates
          (F := E [⋀^Fin k]→L[ℝ] ℝ)
          (V := fun q : M => TangentSpace I q [⋀^Fin k]→L[ℝ] ℝ)
          g (transportAlternatingConnection g k) K Φ Ψ J T a n (Φ (t • v)))) := h

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M]
  [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] in
/-- The abstract joint transport equation, specialized to the alternating bundle with its
Levi-Civita connection and to a ball of coordinate vectors; every bundle-dependent
statement is in wrapped form. -/
private theorem alternating_transport_core
    (g : SmoothRiemannianMetric I M) (k : ℕ)
    {K : ∀ q : M, (TangentSpace I q [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ]
      (TangentSpace I q [⋀^Fin k]→L[ℝ] ℝ)}
    (hK : PotentialSmooth (I := I) (F := E [⋀^Fin k]→L[ℝ] ℝ)
      (V := fun q : M => TangentSpace I q [⋀^Fin k]→L[ℝ] ℝ) K)
    {Φ : M → E → M} {Ψ : M → M → E} {J : M → E → ℝ}
    {T : M → ∀ q : M, (E [⋀^Fin k]→L[ℝ] ℝ) ≃L[ℝ]
      (TangentSpace I q [⋀^Fin k]→L[ℝ] ℝ)}
    {S : Set M} {r : ℝ} (hr : 0 < r) {D : Set (M × M)} (hD : IsOpen D)
    (hΦ : ContMDiffOn (I.prod 𝓘(ℝ,E)) I ∞ (Function.uncurry Φ) (S ×ˢ Metric.ball (0:E) r))
    (hJ : ContMDiffOn (I.prod 𝓘(ℝ,E)) 𝓘(ℝ,ℝ) ∞ (Function.uncurry J)
      (S ×ˢ Metric.ball (0:E) r))
    (hJpos : ∀ z ∈ S ×ˢ Metric.ball (0:E) r, 0 < J z.1 z.2)
    (hΦD : MapsTo (fun z : M × E => (z.1,Φ z.1 z.2)) (S ×ˢ Metric.ball (0:E) r) D)
    (hΨU : MapsTo (fun z : M × M => (z.1,Ψ z.1 z.2)) D (S ×ˢ Metric.ball (0:E) r))
    (hleft : ∀ z ∈ S ×ˢ Metric.ball (0:E) r, Ψ z.1 (Φ z.1 z.2) = z.2)
    (hTi : InverseFrameSmooth (I := I) (IP := I) (F := E [⋀^Fin k]→L[ℝ] ℝ)
      (V := fun q : M => TangentSpace I q [⋀^Fin k]→L[ℝ] ℝ) T D)
    (a : E [⋀^Fin k]→L[ℝ] ℝ) (n : ℕ)
    (hcoef : CoefficientSmooth (IP := I) (F := E [⋀^Fin k]→L[ℝ] ℝ)
      (V := fun q : M => TangentSpace I q [⋀^Fin k]→L[ℝ] ℝ)
      g (transportAlternatingConnection g k) K Φ Ψ J T a n D)
    {p q : M} (hpq : (p,q) ∈ D)
    (hT : RadialFrameMDiff (I := I) (F := E [⋀^Fin k]→L[ℝ] ℝ)
      (V := fun q : M => TangentSpace I q [⋀^Fin k]→L[ℝ] ℝ) (Φ p) (T p) (Ψ p q))
    (hpar : RadialFrameParallel (F := E [⋀^Fin k]→L[ℝ] ℝ)
      (V := fun q : M => TangentSpace I q [⋀^Fin k]→L[ℝ] ℝ)
      (transportAlternatingConnection g k) (Φ p) (T p) (Ψ p q))
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    SuccessorTransportIdentity (F := E [⋀^Fin k]→L[ℝ] ℝ)
      (V := fun q : M => TangentSpace I q [⋀^Fin k]→L[ℝ] ℝ)
      g (transportAlternatingConnection g k) K (Φ p) (Ψ p) (J p) (T p) a n (Ψ p q) t := by
  have h := bundleHeatCoefficientInCoordinates_transport_of_joint
    (IP := I) (P := M) (I := I) (M := M) (F := E [⋀^Fin k]→L[ℝ] ℝ)
    (V := fun q : M => TangentSpace I q [⋀^Fin k]→L[ℝ] ℝ)
    g (transportAlternatingConnection g k) (transportAlternatingConnection_smooth g k) hK
    Metric.isOpen_ball ((convex_ball (0:E) r).starConvex (Metric.mem_ball_self hr)) hD
    hΦ hJ hJpos hΦD hΨU hleft hTi a n hcoef hpq
  exact h hT hpar ht

/-- The successor transport equation on a common branch, from the packaged frame,
coordinate and coefficient regularity statements. -/
private theorem common_branch_coefficient_transport
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm g) (c : M)
    (B : DiagonalInverseBranch g hEnorm c)
    (e : Bundle.Trivialization E (π E (TangentSpace I : M → Type _)))
    [MemTrivializationAtlas e] (k : ℕ)
    (f : Bundle.Trivialization (E [⋀^Fin k]→L[ℝ] ℝ)
      (π (E [⋀^Fin k]→L[ℝ] ℝ) (fun p : M => TangentSpace I p [⋀^Fin k]→L[ℝ] ℝ)))
    [MemTrivializationAtlas f]
    (K : ∀ q : M, (TangentSpace I q [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ]
      (TangentSpace I q [⋀^Fin k]→L[ℝ] ℝ))
    (hK : ContMDiff I
      (I.prod 𝓘(ℝ, (E [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ] (E [⋀^Fin k]→L[ℝ] ℝ))) ∞
      (fun q => (⟨q,K q⟩ : TotalSpace
        ((E [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ] (E [⋀^Fin k]→L[ℝ] ℝ))
        (fun q : M => (TangentSpace I q [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ]
          (TangentSpace I q [⋀^Fin k]→L[ℝ] ℝ)))))
    (Φ : M → E → M) (Ψ : M → M → E) (J : M → E → ℝ)
    (hΦe : Φ = fun p v => expMapIntrinsic g hEnorm p (e.symmL ℝ p v))
    (hΨe : Ψ = fun p q => (e (B.inv (p,q))).2)
    (D : Set (M × M)) (hD : IsOpen D)
    (T : M → ∀ q : M, (E [⋀^Fin k]→L[ℝ] ℝ) ≃L[ℝ]
          (TangentSpace I q [⋀^Fin k]→L[ℝ] ℝ))
    (hTi : ContMDiffOn (I.prod I)
          (I.prod 𝓘(ℝ, (E [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ] (E [⋀^Fin k]→L[ℝ] ℝ))) ∞
          (fun z : M × M => (⟨z.2, (T z.1 z.2).symm.toContinuousLinearMap⟩ :
            TotalSpace ((E [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ] (E [⋀^Fin k]→L[ℝ] ℝ))
              (fun q => (TangentSpace I q [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ]
                (E [⋀^Fin k]→L[ℝ] ℝ)))) D)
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
             (transportAlternatingConnection g k).derivAlongWithin
               (fun s => δ s z) (fun s => Q s z a) (Icc (0:ℝ) 1) t = 0))
    (hcoord : ∃ S : Set M, IsOpen S ∧ c ∈ S ∧ S ⊆ e.baseSet ∧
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
            ∀ p ∈ S, J p 0 = 1)
    (hcoef : ∀ j : ℕ, ContMDiffOn ((I.prod 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] ℝ)).prod I)
          (I.prod 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] ℝ)) ∞
          (fun z : (M × (E [⋀^Fin k]→L[ℝ] ℝ)) × M =>
            (⟨z.2, bundleHeatCoefficientInCoordinates (F := E [⋀^Fin k]→L[ℝ] ℝ)
                (V := fun q : M => TangentSpace I q [⋀^Fin k]→L[ℝ] ℝ)
                g (transportAlternatingConnection g k) K
              (Φ z.1.1) (Ψ z.1.1) (J z.1.1) (T z.1.1) z.1.2 j z.2⟩ :
                TotalSpace (E [⋀^Fin k]→L[ℝ] ℝ)
                  (fun q => TangentSpace I q [⋀^Fin k]→L[ℝ] ℝ)))
          {z | (z.1.1,z.2) ∈ D})
    (z : D) (a : E [⋀^Fin k]→L[ℝ] ℝ) (n : ℕ) (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
    J z.val.1 (t • Ψ z.val.1 z.val.2) •
      (t • (transportAlternatingConnection g k).derivAlongWithin
        (fun s => Φ z.val.1 (s • Ψ z.val.1 z.val.2))
        (fun s => bundleHeatCoefficientInCoordinates
          (F := E [⋀^Fin k]→L[ℝ] ℝ)
          (V := fun q : M => TangentSpace I q [⋀^Fin k]→L[ℝ] ℝ)
          g (transportAlternatingConnection g k) K
          (Φ z.val.1) (Ψ z.val.1) (J z.val.1) (T z.val.1) a (n+1)
          (Φ z.val.1 (s • Ψ z.val.1 z.val.2)))
        (Icc (0:ℝ) 1) t +
        ((n:ℝ)+1) • bundleHeatCoefficientInCoordinates
          (F := E [⋀^Fin k]→L[ℝ] ℝ)
          (V := fun q : M => TangentSpace I q [⋀^Fin k]→L[ℝ] ℝ)
          g (transportAlternatingConnection g k) K
          (Φ z.val.1) (Ψ z.val.1) (J z.val.1) (T z.val.1) a (n+1)
          (Φ z.val.1 (t • Ψ z.val.1 z.val.2))) +
      (t * derivWithin (fun s : ℝ => J z.val.1 (s • Ψ z.val.1 z.val.2))
        (Icc (0:ℝ) 1) t / 2) •
        bundleHeatCoefficientInCoordinates
          (F := E [⋀^Fin k]→L[ℝ] ℝ)
          (V := fun q : M => TangentSpace I q [⋀^Fin k]→L[ℝ] ℝ)
          g (transportAlternatingConnection g k) K
          (Φ z.val.1) (Ψ z.val.1) (J z.val.1) (T z.val.1) a (n+1)
          (Φ z.val.1 (t • Ψ z.val.1 z.val.2)) =
      J z.val.1 (t • Ψ z.val.1 z.val.2) •
        (rawBundleConnLap g (transportAlternatingConnection g k)
          (bundleHeatCoefficientInCoordinates
            (F := E [⋀^Fin k]→L[ℝ] ℝ)
            (V := fun q : M => TangentSpace I q [⋀^Fin k]→L[ℝ] ℝ)
            g (transportAlternatingConnection g k) K
            (Φ z.val.1) (Ψ z.val.1) (J z.val.1) (T z.val.1) a n)
          (Φ z.val.1 (t • Ψ z.val.1 z.val.2)) -
          K (Φ z.val.1 (t • Ψ z.val.1 z.val.2))
            (bundleHeatCoefficientInCoordinates
              (F := E [⋀^Fin k]→L[ℝ] ℝ)
              (V := fun q : M => TangentSpace I q [⋀^Fin k]→L[ℝ] ℝ)
              g (transportAlternatingConnection g k) K
              (Φ z.val.1) (Ψ z.val.1) (J z.val.1) (T z.val.1) a n
              (Φ z.val.1 (t • Ψ z.val.1 z.val.2)))) := by
  obtain ⟨S,-,-,-,r,hr,hΦs,-,hJs,hJpos,hFV,hRV,hleft,-,-⟩ := hcoord
  obtain ⟨Q,-,hrad,h0,h1,hmd,hpar⟩ := hTeq
  have hi : ContMDiff (I.prod I)
      ((I.prod 𝓘(ℝ,E [⋀^Fin k]→L[ℝ] ℝ)).prod I) ∞
      (fun x : M × M => ((x.1,a),x.2)) :=
    (contMDiff_fst.prodMk contMDiff_const).prodMk contMDiff_snd
  have hσ : ContMDiffOn (I.prod I) (I.prod 𝓘(ℝ,E [⋀^Fin k]→L[ℝ] ℝ)) ∞
      (fun x : M × M => (⟨x.2, bundleHeatCoefficientInCoordinates
          (F := E [⋀^Fin k]→L[ℝ] ℝ)
          (V := fun q : M => TangentSpace I q [⋀^Fin k]→L[ℝ] ℝ)
          g (transportAlternatingConnection g k) K
          (Φ x.1) (Ψ x.1) (J x.1) (T x.1) a n x.2⟩ :
        TotalSpace (E [⋀^Fin k]→L[ℝ] ℝ)
          (fun q : M => TangentSpace I q [⋀^Fin k]→L[ℝ] ℝ))) D :=
    (hcoef n).comp hi.contMDiffOn (fun _ hx => hx)
  have hf := fun b => transported_frame_regular_coordinates g hEnorm c B e k D f Q
    hrad h0 hmd hpar T h1 Φ Ψ hΦe hΨe z b
  exact successorTransportIdentity_alternating g k K
    (Φ z.val.1) (Ψ z.val.1) (J z.val.1) (T z.val.1) a n (Ψ z.val.1 z.val.2) t
    (alternating_transport_core g k (potentialSmooth_alternating k hK) hr hD hΦs hJs hJpos
      hFV hRV hleft (inverseFrameSmooth_alternating k hTi) a n
      (coefficientSmooth_alternating g k hσ)
      z.property (radialFrameMDiff_alternating k (fun b => (hf b).1))
      (radialFrameParallel_alternating g k (fun b => (hf b).2)) ht)

/-- Actual alternating heat coefficients on one common normal branch satisfy every
successor transport equation, and are jointly smooth in the center,
initial model form and output point on one actual inverse exponential branch.
The frame is produced by radial parallel transport and agrees with the canonical
fixed-center radial frame as a germ. The Jacobian is the actual normalized
Riemannian volume density, not an assumed smooth auxiliary scalar. -/
theorem exists_radial_alternating_heat_coefficients_joint_transport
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
            g (transportAlternatingConnection g k) K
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
             (transportAlternatingConnection g k).derivAlongWithin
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
                g (transportAlternatingConnection g k) K
              (Φ z.1.1) (Ψ z.1.1) (J z.1.1) (T z.1.1) z.1.2 j z.2⟩ :
                TotalSpace (E [⋀^Fin k]→L[ℝ] ℝ)
                  (fun q => TangentSpace I q [⋀^Fin k]→L[ℝ] ℝ)))
          {z | (z.1.1,z.2) ∈ D}) ∧
        ∀ z : D, ∀ a : E [⋀^Fin k]→L[ℝ] ℝ, ∀ n : ℕ, ∀ t ∈ Icc (0:ℝ) 1,
          J z.val.1 (t • Ψ z.val.1 z.val.2) •
            (t • (transportAlternatingConnection g k).derivAlongWithin
              (fun s => Φ z.val.1 (s • Ψ z.val.1 z.val.2))
              (fun s => C z.val.1 a (n+1) (Φ z.val.1 (s • Ψ z.val.1 z.val.2)))
              (Icc (0:ℝ) 1) t +
              ((n:ℝ)+1) • C z.val.1 a (n+1) (Φ z.val.1 (t • Ψ z.val.1 z.val.2))) +
            (t * derivWithin (fun s : ℝ => J z.val.1 (s • Ψ z.val.1 z.val.2))
              (Icc (0:ℝ) 1) t / 2) •
              C z.val.1 a (n+1) (Φ z.val.1 (t • Ψ z.val.1 z.val.2)) =
            J z.val.1 (t • Ψ z.val.1 z.val.2) •
              (rawBundleConnLap g (transportAlternatingConnection g k) (C z.val.1 a n)
                (Φ z.val.1 (t • Ψ z.val.1 z.val.2)) -
                K (Φ z.val.1 (t • Ψ z.val.1 z.val.2))
                  (C z.val.1 a n (Φ z.val.1 (t • Ψ z.val.1 z.val.2)))) := by
  intro Φ Ψ J
  obtain ⟨D,hD,hcD,hDB,hDf,T,hT,hTi,hgerm,hTeq,hcoord,hcoef⟩ :=
    exists_contMDiffOn_radial_alternating_heat_coefficients_joint g hEnorm c B e hc k f hcf K hK
  refine ⟨D,hD,hcD,hDB,hDf,T,?_⟩
  intro C
  refine ⟨hT,hTi,hgerm,hTeq,hcoord,hcoef,?_⟩
  exact common_branch_coefficient_transport g hEnorm c B e k f K hK Φ Ψ J rfl rfl
    D hD T hTi hTeq hcoord hcoef

end DifferentialGeometry.Geometry.Riemannian.Variation
end
