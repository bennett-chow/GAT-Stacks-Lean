import IndexTheory.Analysis.JointRadialHeatCoefficient

/-! # Global cutoff coefficients on the same joint radial branch -/
noncomputable section
open Bundle Manifold Set Filter DifferentialGeometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Riemannian.Exponential
open DifferentialGeometry.Analysis.HeatEquation
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.Geometry.Riemannian.Variation
variable {E : Type*} [normE : NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

private instance tangentFiberBundle : FiberBundle E (TangentSpace I : M → Type _) :=
  TangentSpace.fiberBundle (I := I) (M := M)

private instance tangentVectorBundle : VectorBundle ℝ E (TangentSpace I : M → Type _) :=
  TangentSpace.vectorBundle (I := I) (M := M)

private instance tangentSmoothVectorBundle :
    ContMDiffVectorBundle ∞ E (TangentSpace I : M → Type _) I := by
  have h : IsManifold I ∞ M := inferInstance
  have : IsManifold I (∞ + 1) M := h
  exact TangentBundle.contMDiffVectorBundle (I := I) (M := M)

private local instance (k : ℕ) : FiniteDimensional ℝ (E [⋀^Fin k]→L[ℝ] ℝ) :=
  (ContinuousAlternatingMap.elementaryCovectorBasis (k := k)
    (Module.finBasis ℝ E)).finiteDimensional_of_finite

private local instance modelFormTotalSpace (k : ℕ) :
    TopologicalSpace (TotalSpace (E [⋀^Fin k]→L[ℝ] ℝ)
      (Trivial M (E [⋀^Fin k]→L[ℝ] ℝ))) :=
  Trivial.topologicalSpace M (E [⋀^Fin k]→L[ℝ] ℝ)

private local instance modelFormFiberBundle (k : ℕ) :
    FiberBundle (E [⋀^Fin k]→L[ℝ] ℝ) (Trivial M (E [⋀^Fin k]→L[ℝ] ℝ)) :=
  Trivial.fiberBundle M (E [⋀^Fin k]→L[ℝ] ℝ)

private local instance modelFormVectorBundle (k : ℕ) :
    VectorBundle ℝ (E [⋀^Fin k]→L[ℝ] ℝ) (Trivial M (E [⋀^Fin k]→L[ℝ] ℝ)) :=
  Trivial.vectorBundle ℝ M (E [⋀^Fin k]→L[ℝ] ℝ)

private abbrev coefficientAlternatingConnection (g : SmoothRiemannianMetric I M) (k : ℕ) :=
  (LeviCivita g).alternating k


attribute [-instance] DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedSpace
variable [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

/-- The actual jointly smooth radial coefficients admit global smooth cutoffs
while preserving the same frame, inverse branch, radial transport and density. -/
theorem exists_contMDiff_cutoff_radial_alternating_heat_coefficients_joint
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
             (coefficientAlternatingConnection g k).derivAlongWithin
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
                g (coefficientAlternatingConnection g k) K
              (Φ z.1.1) (Ψ z.1.1) (J z.1.1) (T z.1.1) z.1.2 j z.2⟩ :
                TotalSpace (E [⋀^Fin k]→L[ℝ] ℝ)
                  (fun q => TangentSpace I q [⋀^Fin k]→L[ℝ] ℝ)))
          {z | (z.1.1,z.2) ∈ D}) ∧
        ∀ χ : M × M → ℝ, ContMDiff (I.prod I) 𝓘(ℝ,ℝ) ∞ χ →
          tsupport χ ⊆ D → ∀ j : ℕ,
          ContMDiff ((I.prod 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] ℝ)).prod I)
            (I.prod 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] ℝ)) ∞
            (fun z : (M × (E [⋀^Fin k]→L[ℝ] ℝ)) × M =>
              (⟨z.2, χ (z.1.1,z.2) •
                bundleHeatCoefficientInCoordinates (F := E [⋀^Fin k]→L[ℝ] ℝ)
                  (V := fun q : M => TangentSpace I q [⋀^Fin k]→L[ℝ] ℝ)
                  g (coefficientAlternatingConnection g k) K
                  (Φ z.1.1) (Ψ z.1.1) (J z.1.1) (T z.1.1) z.1.2 j z.2⟩ :
                TotalSpace (E [⋀^Fin k]→L[ℝ] ℝ)
                  (fun q => TangentSpace I q [⋀^Fin k]→L[ℝ] ℝ))) := by
  dsimp only
  obtain ⟨D,hD,hcD,hDB,hDf,T,hT,hTi,hgerm,hQ,hdata,hcoef⟩ :=
    exists_contMDiffOn_radial_alternating_heat_coefficients_joint
      g hEnorm c B e hc k f hcf K hK
  refine ⟨D,hD,hcD,hDB,hDf,T,hT,hTi,hgerm,hQ,hdata,hcoef,?_⟩
  intro χ hχ hs j
  have hπ : ContMDiff ((I.prod 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] ℝ)).prod I)
      (I.prod I) ∞ (fun z : (M × (E [⋀^Fin k]→L[ℝ] ℝ)) × M => (z.1.1,z.2)) :=
    contMDiff_fst.fst.prodMk contMDiff_snd
  have hχlift := hχ.comp hπ
  have hU : IsOpen {z : (M × (E [⋀^Fin k]→L[ℝ] ℝ)) × M | (z.1.1,z.2) ∈ D} :=
    hD.preimage hπ.continuous
  intro z
  by_cases hz : (z.1.1,z.2) ∈ tsupport χ
  · exact hχlift.contMDiffAt.smul_bundle
      ((hcoef j).contMDiffAt (hU.mem_nhds (hs hz)))
  · have hzero : ∀ᶠ w in 𝓝 z, χ (w.1.1,w.2) = 0 :=
      (notMem_tsupport_iff_eventuallyEq.mp hz).comp_tendsto hπ.continuous.continuousAt
    have h0 : ContMDiffAt ((I.prod 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] ℝ)).prod I)
        (I.prod 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] ℝ)) ∞
        (fun w : (M × (E [⋀^Fin k]→L[ℝ] ℝ)) × M =>
          (⟨w.2,0⟩ : TotalSpace (E [⋀^Fin k]→L[ℝ] ℝ)
            (fun q => TangentSpace I q [⋀^Fin k]→L[ℝ] ℝ))) z :=
      (contMDiff_zeroSection ℝ (fun q : M => TangentSpace I q [⋀^Fin k]→L[ℝ] ℝ)).contMDiffAt.comp z
        contMDiffAt_snd
    apply h0.congr_of_eventuallyEq
    filter_upwards [hzero] with w hw
    simp only [hw,zero_smul]

end DifferentialGeometry.Geometry.Riemannian.Variation
