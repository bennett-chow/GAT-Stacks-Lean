import IndexTheory.Analysis.BundleHeatCoefficientCoordinates
import IndexTheory.Connection.JointRadialAlternatingTransport
import DifferentialGeometry.Bundle.Equiv
import DifferentialGeometry.Bundle.ContinuousLinearMapSection.PointwiseSmoothness
import DifferentialGeometry.Geometry.Comparison.Volume.ExponentialDensity

/-! # Jointly smooth alternating heat coefficients on a common normal branch -/
noncomputable section
open Bundle Manifold Set Filter DifferentialGeometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Riemannian.Exponential
open DifferentialGeometry.Analysis.HeatEquation
open scoped Manifold ContDiff Topology

section Pointwise
variable {EP : Type*} [NormedAddCommGroup EP] [NormedSpace ℝ EP]
  {HP : Type*} [TopologicalSpace HP] {IP : ModelWithCorners ℝ EP HP}
  {P : Type*} [TopologicalSpace P] [ChartedSpace HP P]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ q, NormedAddCommGroup (V q)] [∀ q, NormedSpace ℝ (V q)]
  [FiberBundle F V] [VectorBundle ℝ F V]

private theorem frame_hom_smooth {b : P → M} {A : ∀ p, F →L[ℝ] V (b p)}
    {D : Set P} {n : ℕ∞ω}
    (h : ∀ a : F, ContMDiffOn IP (I.prod 𝓘(ℝ, F)) n
      (fun p => (⟨b p, A p a⟩ : TotalSpace F V)) D) :
    ContMDiffOn IP (I.prod 𝓘(ℝ, F →L[ℝ] F)) n
      (fun p => (⟨b p, A p⟩ : TotalSpace (F →L[ℝ] F) (fun q => F →L[ℝ] V q))) D := by
  intro p hp
  rw [contMDiffWithinAt_hom_bundle]
  refine ⟨(contMDiffWithinAt_totalSpace.mp (h 0 p hp)).1, ?_⟩
  apply contMDiffWithinAt_clm_of_pointwise
  intro a
  have ha := (contMDiffWithinAt_totalSpace.mp (h a p hp)).2
  have hb := (contMDiffWithinAt_totalSpace.mp (h 0 p hp)).1.continuousWithinAt
  let e := trivializationAt F V (b p)
  have hep : b p ∈ e.baseSet := mem_baseSet_trivializationAt F V (b p)
  have heq (q : P) (hq : b q ∈ e.baseSet) :
      ContinuousLinearMap.inCoordinates F (Trivial M F) F V
        (b p) (b q) (b p) (b q) (A q) a =
          (e (⟨b q,A q a⟩ : TotalSpace F V)).2 := by
    simp only [ContinuousLinearMap.inCoordinates, ContinuousLinearMap.comp_apply,
      Bundle.Trivial.fiberBundle_trivializationAt', Bundle.Trivial.symmL_trivialization,
      ContinuousLinearMap.id_apply]
    exact e.continuousLinearMapAt_apply_of_mem ℝ hq _
  apply ha.congr_of_eventuallyEq _ (heq p hep)
  filter_upwards [hb (e.open_baseSet.mem_nhds hep)] with q hq
  exact heq q hq

end Pointwise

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


omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
private theorem coefficientAlternatingConnection_smooth
    (g : SmoothRiemannianMetric I M) (k : ℕ) :
    CovariantDerivative.ContMDiffCovariantDerivative (coefficientAlternatingConnection g k) ∞ :=
  inferInstance

attribute [-instance] DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedSpace
variable [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

/-- An actual radial parallel frame, expressed from one fixed model trivialization,
is jointly smooth with its inverse on a neighborhood of the diagonal. -/
theorem exists_smooth_radial_alternating_frame_on_diagonal_branch
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm g) (c : M)
    (B : DiagonalInverseBranch g hEnorm c)
    (e : Bundle.Trivialization E (π E (TangentSpace I : M → Type _)))
    [MemTrivializationAtlas e] (hc : c ∈ e.baseSet) (k : ℕ)
    (f : Bundle.Trivialization (E [⋀^Fin k]→L[ℝ] ℝ)
      (π (E [⋀^Fin k]→L[ℝ] ℝ) (fun p : M => TangentSpace I p [⋀^Fin k]→L[ℝ] ℝ)))
    [MemTrivializationAtlas f] (hcf : c ∈ f.baseSet) :
    ∃ D : Set (M × M), IsOpen D ∧ (c, c) ∈ D ∧ D ⊆ B.dom ∧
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
        (∀ p : M, (p, p) ∈ D → ∀ᶠ q in 𝓝 p, ∀ a : E [⋀^Fin k]→L[ℝ] ℝ,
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
               (fun s => δ s z) (fun s => Q s z a) (Icc (0:ℝ) 1) t = 0) := by
  classical
  obtain ⟨W, hcW, hWB, P, hPs, _, _, hgerm, hQ⟩ :=
    exists_smooth_alternating_transport_on_diagonal_branch g hEnorm c B e hc k
  let D : TopologicalSpace.Opens (M × M) :=
    ⟨(W : Set (M × M)) ∩ Prod.fst ⁻¹' f.baseSet,
      W.isOpen.inter (f.open_baseSet.preimage continuous_fst)⟩
  let T : M → ∀ q : M, (E [⋀^Fin k]→L[ℝ] ℝ) ≃L[ℝ]
      (TangentSpace I q [⋀^Fin k]→L[ℝ] ℝ) := fun p q =>
    if h : (p, q) ∈ D then
      ((f.continuousLinearEquivAt ℝ p h.2).symm.trans (P ⟨(p,q),h.1⟩))
    else ((trivializationAt (E [⋀^Fin k]→L[ℝ] ℝ)
      (fun y : M => TangentSpace I y [⋀^Fin k]→L[ℝ] ℝ) q).continuousLinearEquivAt ℝ q
        (mem_baseSet_trivializationAt _ _ _)).symm
  have happ (z : D) (a : E [⋀^Fin k]→L[ℝ] ℝ) :
      T z.val.1 z.val.2 a = P ⟨z.val,z.property.1⟩ (f.symmL ℝ z.val.1 a) := by
    dsimp only [T]
    rw [dite_eq_left z.property]
    change P _ ((f.continuousLinearEquivAt ℝ z.val.1 z.property.2).symm a) = _
    rw [f.symm_continuousLinearEquivAt_eq (R := ℝ) z.property.2]
  have hs : ContMDiffOn (I.prod I)
      (I.prod 𝓘(ℝ, (E [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ] (E [⋀^Fin k]→L[ℝ] ℝ))) ∞
      (fun z : M × M => (⟨z.2, (T z.1 z.2).toContinuousLinearMap⟩ :
        TotalSpace ((E [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ] (E [⋀^Fin k]→L[ℝ] ℝ))
          (fun q => (E [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ]
            (TangentSpace I q [⋀^Fin k]→L[ℝ] ℝ)))) D := by
    apply frame_hom_smooth (IP := I.prod I) (I := I)
      (F := E [⋀^Fin k]→L[ℝ] ℝ)
      (V := fun q : M => TangentSpace I q [⋀^Fin k]→L[ℝ] ℝ)
      (b := Prod.snd) (A := fun z => (T z.1 z.2).toContinuousLinearMap)
    intro a z hz
    have hi : ContMDiff (I.prod I) (I.prod I) ∞
        (fun x : D => (⟨x.val,x.property.1⟩ : W)) :=
      contMDiff_inclusion (show D ≤ W from inter_subset_left)
    have h := (hPs f).comp_contMDiff (hi.prodMk (contMDiff_const (c := a)))
      (fun x : D => x.property.2)
    have heval : ContMDiff (I.prod I) (I.prod 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] ℝ)) ∞
        (fun x : D => (⟨x.val.2,T x.val.1 x.val.2 a⟩ :
          TotalSpace (E [⋀^Fin k]→L[ℝ] ℝ)
            (fun q => TangentSpace I q [⋀^Fin k]→L[ℝ] ℝ))) := by
      apply h.congr
      intro x
      rw [happ]
      rfl
    exact ((contMDiffAt_subtype_iff (I := I.prod I)
      (I' := I.prod 𝓘(ℝ,E [⋀^Fin k]→L[ℝ] ℝ)) (U := D)
      (f := fun z : M × M => (⟨z.2,T z.1 z.2 a⟩ :
        TotalSpace (E [⋀^Fin k]→L[ℝ] ℝ)
          (fun q => TangentSpace I q [⋀^Fin k]→L[ℝ] ℝ)))
      (x := ⟨z,hz⟩)).mp (heval ⟨z,hz⟩)).contMDiffWithinAt
  refine ⟨D, D.isOpen, ⟨hcW,hcf⟩, inter_subset_left.trans hWB,
    (fun _ hz => hz.2), T, hs, ?_, ?_, ?_⟩
  · have hi := ContMDiffOn.clm_bundle_inverse
      (V₁ := Trivial M (E [⋀^Fin k]→L[ℝ] ℝ))
      (V₂ := fun q : M => TangentSpace I q [⋀^Fin k]→L[ℝ] ℝ)
      (b := Prod.snd) (φ := fun z : M × M => (T z.1 z.2).toContinuousLinearMap)
      hs (fun z _ => ContinuousLinearMap.isInvertible_equiv (f := T z.1 z.2))
    simpa only [ContinuousLinearMap.inverse_equiv] using hi
  · intro p hp
    have hnear : ∀ᶠ q in 𝓝 p, (p,q) ∈ D :=
      (continuous_const.prodMk continuous_id).continuousAt.eventually (D.isOpen.mem_nhds hp)
    filter_upwards [hgerm p hp.1, hnear] with q hq hD
    obtain ⟨hqW,hqP⟩ := hq
    intro a
    exact (happ ⟨(p,q),hD⟩ a).trans (hqP (f.symmL ℝ p a))
  · obtain ⟨Q,hbase,hrad,h0,h1,hmd,hpar⟩ := hQ
    refine ⟨fun t z => (Q t ⟨z.val,z.property.1⟩).toContinuousLinearMap.comp
      (f.symmL ℝ z.val.1), (fun z => hbase ⟨z.val,z.property.1⟩), ?_,
      (fun z a => h0 ⟨z.val,z.property.1⟩ (f.symmL ℝ z.val.1 a)), ?_,
      (fun z a => hmd ⟨z.val,z.property.1⟩ (f.symmL ℝ z.val.1 a)),
      (fun z a => hpar ⟨z.val,z.property.1⟩ (f.symmL ℝ z.val.1 a))⟩
    · intro z t ht
      have h := hrad ⟨z.val,z.property.1⟩ t ht
      exact ⟨⟨h.1,z.property.2⟩,h.2⟩
    · intro z a
      exact (h1 ⟨z.val,z.property.1⟩ (f.symmL ℝ z.val.1 a)).trans (happ z a).symm

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M]
  [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] in
private theorem coefficient_initial_parameter_smooth
    (g : SmoothRiemannianMetric I M) (k : ℕ)
    {K : ∀ q : M, (TangentSpace I q [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ]
      (TangentSpace I q [⋀^Fin k]→L[ℝ] ℝ)}
    (hK : ContMDiff I
      (I.prod 𝓘(ℝ, (E [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ] (E [⋀^Fin k]→L[ℝ] ℝ))) ∞
      (fun q => (⟨q,K q⟩ : TotalSpace
        ((E [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ] (E [⋀^Fin k]→L[ℝ] ℝ))
        (fun q : M => (TangentSpace I q [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ]
          (TangentSpace I q [⋀^Fin k]→L[ℝ] ℝ)))))
    {Φ : M → E → M} {Ψ : M → M → E} {J : M → E → ℝ}
    {T : M → ∀ q : M, (E [⋀^Fin k]→L[ℝ] ℝ) ≃L[ℝ]
      (TangentSpace I q [⋀^Fin k]→L[ℝ] ℝ)}
    {S : Set M} {U : Set E} {D : Set (M × M)}
    (hS : IsOpen S) (hU : IsOpen U) (hstar : StarConvex ℝ 0 U) (hD : IsOpen D)
    (hΦ : ContMDiffOn (I.prod 𝓘(ℝ,E)) I ∞ (Function.uncurry Φ) (S ×ˢ U))
    (hΨ : ContMDiffOn (I.prod I) 𝓘(ℝ,E) ∞ (Function.uncurry Ψ) D)
    (hJ : ContMDiffOn (I.prod 𝓘(ℝ,E)) 𝓘(ℝ,ℝ) ∞ (Function.uncurry J) (S ×ˢ U))
    (hJpos : ∀ z ∈ S ×ˢ U, 0 < J z.1 z.2)
    (hΦD : MapsTo (fun z : M × E => (z.1,Φ z.1 z.2)) (S ×ˢ U) D)
    (hΨU : MapsTo (fun z : M × M => (z.1,Ψ z.1 z.2)) D (S ×ˢ U))
    (hT : ContMDiffOn (I.prod I)
      (I.prod 𝓘(ℝ, (E [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ] (E [⋀^Fin k]→L[ℝ] ℝ))) ∞
      (fun z : M × M => (⟨z.2,(T z.1 z.2).toContinuousLinearMap⟩ :
        TotalSpace ((E [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ] (E [⋀^Fin k]→L[ℝ] ℝ))
          (fun q : M => (E [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ]
            (TangentSpace I q [⋀^Fin k]→L[ℝ] ℝ)))) D)
    (hTi : ContMDiffOn (I.prod I)
      (I.prod 𝓘(ℝ, (E [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ] (E [⋀^Fin k]→L[ℝ] ℝ))) ∞
      (fun z : M × M => (⟨z.2,(T z.1 z.2).symm.toContinuousLinearMap⟩ :
        TotalSpace ((E [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ] (E [⋀^Fin k]→L[ℝ] ℝ))
          (fun q : M => (TangentSpace I q [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ]
            (E [⋀^Fin k]→L[ℝ] ℝ)))) D) (j : ℕ) :
    ContMDiffOn ((I.prod 𝓘(ℝ,E [⋀^Fin k]→L[ℝ] ℝ)).prod I)
      (I.prod 𝓘(ℝ,E [⋀^Fin k]→L[ℝ] ℝ)) ∞
      (fun z : (M × (E [⋀^Fin k]→L[ℝ] ℝ)) × M =>
        (⟨z.2,bundleHeatCoefficientInCoordinates
          (F := E [⋀^Fin k]→L[ℝ] ℝ)
          (V := fun q : M => TangentSpace I q [⋀^Fin k]→L[ℝ] ℝ)
          g (coefficientAlternatingConnection g k) K
          (Φ z.1.1) (Ψ z.1.1) (J z.1.1) (T z.1.1) z.1.2 j z.2⟩ :
            TotalSpace (E [⋀^Fin k]→L[ℝ] ℝ)
              (fun q : M => TangentSpace I q [⋀^Fin k]→L[ℝ] ℝ)))
      {z | (z.1.1,z.2) ∈ D} := by
  let A := E [⋀^Fin k]→L[ℝ] ℝ
  let S' : Set (M × A) := S ×ˢ univ
  let D' : Set ((M × A) × M) := {z | (z.1.1,z.2) ∈ D}
  have hD' : IsOpen D' := hD.preimage ((continuous_fst.comp continuous_fst).prodMk continuous_snd)
  have hπE : ContMDiff ((I.prod 𝓘(ℝ,A)).prod 𝓘(ℝ,E)) (I.prod 𝓘(ℝ,E)) ∞
      (fun z : (M × A) × E => (z.1.1,z.2)) :=
    (contMDiff_fst.comp contMDiff_fst).prodMk contMDiff_snd
  have hπM : ContMDiff ((I.prod 𝓘(ℝ,A)).prod I) (I.prod I) ∞
      (fun z : (M × A) × M => (z.1.1,z.2)) :=
    (contMDiff_fst.comp contMDiff_fst).prodMk contMDiff_snd
  exact contMDiffOn_bundleHeatCoefficientInCoordinates_partial
    (I := I) (M := M) (F := A)
    (V := fun q : M => TangentSpace I q [⋀^Fin k]→L[ℝ] ℝ)
    (P := M × A) (IP := I.prod 𝓘(ℝ,A))
    g (coefficientAlternatingConnection g k) (coefficientAlternatingConnection_smooth g k) hK
    (Φ := fun p : M × A => Φ p.1) (Ψ := fun p : M × A => Ψ p.1)
    (J := fun p : M × A => J p.1) (T := fun p : M × A => T p.1)
    (a := fun p : M × A => p.2)
    (S := S') (U := U) (D := D') (hS.prod isOpen_univ) hU hstar hD'
    (hΦ.comp hπE.contMDiffOn (fun z hz => ⟨hz.1.1,hz.2⟩))
    (hΨ.comp hπM.contMDiffOn (fun _ hz => hz))
    (hJ.comp hπE.contMDiffOn (fun z hz => ⟨hz.1.1,hz.2⟩))
    (fun z hz => hJpos (z.1.1,z.2) ⟨hz.1.1,hz.2⟩)
    (fun z hz => by
      change (z.1.1,Φ z.1.1 z.2) ∈ D
      exact hΦD (x := (z.1.1,z.2)) ⟨hz.1.1,hz.2⟩)
    (fun z hz => ⟨⟨(hΨU hz).1,mem_univ _⟩,(hΨU hz).2⟩)
    (hT.comp hπM.contMDiffOn (fun _ hz => hz))
    (hTi.comp hπM.contMDiffOn (fun _ hz => hz))
    contMDiffOn_snd j

/-- All finite alternating heat coefficients are jointly smooth in the center,
initial model form and output point on one actual inverse exponential branch.
The frame is produced by radial parallel transport and agrees with the canonical
fixed-center radial frame as a germ. The Jacobian is the actual normalized
Riemannian volume density, not an assumed smooth auxiliary scalar. -/
theorem exists_contMDiffOn_radial_alternating_heat_coefficients_joint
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
        ∀ j : ℕ, ContMDiffOn ((I.prod 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] ℝ)).prod I)
          (I.prod 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] ℝ)) ∞
          (fun z : (M × (E [⋀^Fin k]→L[ℝ] ℝ)) × M =>
            (⟨z.2, bundleHeatCoefficientInCoordinates (F := E [⋀^Fin k]→L[ℝ] ℝ)
                (V := fun q : M => TangentSpace I q [⋀^Fin k]→L[ℝ] ℝ)
                g (coefficientAlternatingConnection g k) K
              (Φ z.1.1) (Ψ z.1.1) (J z.1.1) (T z.1.1) z.1.2 j z.2⟩ :
                TotalSpace (E [⋀^Fin k]→L[ℝ] ℝ)
                  (fun q => TangentSpace I q [⋀^Fin k]→L[ℝ] ℝ)))
          {z | (z.1.1,z.2) ∈ D} := by
  dsimp only
  let Φ : M → E → M := fun p v => expMapIntrinsic g hEnorm p (e.symmL ℝ p v)
  let Ψ : M → M → E := fun p q => (e (B.inv (p,q))).2
  let J : M → E → ℝ := fun p v => paramDensity g (Φ p) v / paramDensity g (Φ p) 0
  obtain ⟨D, hD, hcD, _, hDf, T, hT, hTi, hTgerm, hTeq⟩ :=
    exists_smooth_radial_alternating_frame_on_diagonal_branch g hEnorm c B e hc k f hcf
  obtain ⟨W, hW, hWe, hWzero, hJpos, hJ⟩ :=
    exists_contMDiffOn_paramDensity_ratio_expMapIntrinsic_trivialization g hEnorm e
  change ContMDiffOn (I.prod 𝓘(ℝ,E)) 𝓘(ℝ,ℝ) ∞ (Function.uncurry J) W at hJ
  change ∀ z ∈ W, 0 < J z.1 z.2 at hJpos
  let F : M × E → M × M := fun z => (z.1, Φ z.1 z.2)
  have hF : ContMDiffOn (I.prod 𝓘(ℝ, E)) (I.prod I) ∞ F W :=
    contMDiffOn_fst.prodMk ((contMDiffOn_expMapIntrinsic_trivialization g hEnorm e).mono hWe)
  have hWD : IsOpen (W ∩ F ⁻¹' D) := hF.continuousOn.isOpen_inter_preimage hW hD
  have hcWD : (c,(0:E)) ∈ W ∩ F ⁻¹' D := by
    refine ⟨hWzero c hc, ?_⟩
    change (c,Φ c 0) ∈ D
    simpa only [Φ, map_zero, expMapIntrinsic_zero] using hcD
  obtain ⟨S,hS,hcS,r,hr,V,hV,hcV,hVB,hSW,_,_,hF',hR,hFV,hRV,hleft,hright⟩ :=
    B.exists_ball_trivialization_domain e hc hWD hcWD
  have hVD : V ⊆ D := by
    intro z hz
    have hd := (hSW (hRV hz)).1.2
    change F (z.1, Ψ z.1 z.2) ∈ D at hd
    have heq := hright hz
    change F (z.1, Ψ z.1 z.2) = z at heq
    rwa [heq] at hd
  refine ⟨V,hV,hcV,hVB,(fun z hz => hDf z (hVD hz)),T,
    hT.mono hVD, hTi.mono hVD,
    (fun p hp => hTgerm p (hVD hp)),?_,?_,?_⟩
  · obtain ⟨Q,hbase,_,h0,h1,hmd,hpar⟩ := hTeq
    refine ⟨fun t z => Q t ⟨z.val,hVD z.property⟩,
      (fun z => hbase ⟨z.val,hVD z.property⟩), ?_,
      (fun z => h0 ⟨z.val,hVD z.property⟩),
      (fun z => h1 ⟨z.val,hVD z.property⟩),
      (fun z => hmd ⟨z.val,hVD z.property⟩),
      (fun z => hpar ⟨z.val,hVD z.property⟩)⟩
    intro z t ht
    have hv := hRV z.property
    have hball : t • (e (B.inv z.val)).2 ∈ Metric.ball (0:E) r := by
      rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
      exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans_lt
        (by simpa only [Metric.mem_ball, dist_zero_right] using hv.2)
    have hh : (z.val.1,t • (e (B.inv z.val)).2) ∈ S ×ˢ Metric.ball (0:E) r := ⟨hv.1,hball⟩
    exact ⟨hFV hh,congrArg Prod.snd (hleft hh)⟩
  · have hΦ0 := contMDiff_snd.comp_contMDiffOn hF'
    have hΨ0 := contMDiff_snd.comp_contMDiffOn hR
    refine ⟨S,hS,hcS,?_,r,hr,hΦ0,hΨ0,
      hJ.mono (fun z hz => (hSW hz).1.1),
      (fun z hz => hJpos z (hSW hz).1.1),hFV,hRV,
      (fun z hz => by
        have hh := congrArg Prod.snd (hleft hz)
        exact hh),
      (fun z hz => by
        have hh := congrArg Prod.snd (hright hz)
        exact hh),?_⟩
    · intro p hp
      exact e.mem_target.mp (hSW (show (p,(0:E)) ∈ S ×ˢ Metric.ball (0:E) r from
        ⟨hp,Metric.mem_ball_self hr⟩)).2
    · intro p hp
      have hj := hJpos (p,(0:E)) (hSW (show (p,(0:E)) ∈ S ×ˢ Metric.ball (0:E) r from
        ⟨hp,Metric.mem_ball_self hr⟩)).1.1
      have hn : paramDensity g (Φ p) 0 ≠ 0 := by
        intro hz
        simp only [J,hz,div_zero,lt_self_iff_false] at hj
      exact div_self hn
  · intro j
    have hΦ0 := contMDiff_snd.comp_contMDiffOn hF'
    have hΨ0 := contMDiff_snd.comp_contMDiffOn hR
    exact coefficient_initial_parameter_smooth g k hK
      (Φ := Φ) (Ψ := Ψ) (J := J) (T := T)
      hS Metric.isOpen_ball
      ((convex_ball (0:E) r).starConvex (Metric.mem_ball_self hr)) hV
      hΦ0 hΨ0
      (hJ.mono (fun z hz => (hSW hz).1.1))
      (fun z hz => hJpos z (hSW hz).1.1) hFV hRV
      (hT.mono hVD) (hTi.mono hVD) j

end DifferentialGeometry.Geometry.Riemannian.Variation
end
