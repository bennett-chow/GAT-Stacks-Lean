import SpinCIndex.evidence.ProFramedDensityConsumer

/-! The SAME branch inverse as a smooth map into the actual OPEN center and
vector parameter spaces used by joint parallel transport. Retain both inverse
laws and the actual Phi/J; no independently chosen inverse is introduced. -/

noncomputable section
open Bundle DifferentialGeometry Set
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Exponential
open IndexTheory.Index
open IndexTheory.SpinCIndex.ProFramedBranchConsumer
open IndexTheory.SpinCIndex.ProFramedDensityConsumer
open scoped Manifold ContDiff Topology
namespace IndexTheory.SpinCIndex.ProFramedParameterConsumer

variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M]

/-- Codomain restriction into the two actual open parameter sets. -/
def openProductInverse (S : TopologicalSpace.Opens M) (U : TopologicalSpace.Opens E)
    (D : TopologicalSpace.Opens (M × M)) (R : M × M → M × E)
    (hR : MapsTo R D ((S : Set M) ×ˢ (U : Set E))) (z : D) : S × U :=
  (⟨(R z).1, (hR z.property).1⟩, ⟨(R z).2, (hR z.property).2⟩)

omit [InnerProductSpace ℝ E] [ChartedSpace H M] in
theorem openProductInverse_value (S : TopologicalSpace.Opens M) (U : TopologicalSpace.Opens E)
    (D : TopologicalSpace.Opens (M × M)) (R : M × M → M × E)
    (hR : MapsTo R D ((S : Set M) ×ˢ (U : Set E))) (z : D) :
    (((openProductInverse S U D R hR z).1 : M),
      ((openProductInverse S U D R hR z).2 : E)) = R z := rfl

/-- Smoothness of the original inverse gives smoothness into the OPEN product
parameter manifold, not merely into the ambient product. -/
theorem contMDiff_openProductInverse (S : TopologicalSpace.Opens M) (U : TopologicalSpace.Opens E)
    (D : TopologicalSpace.Opens (M × M)) (R : M × M → M × E)
    (hRD : MapsTo R D ((S : Set M) ×ˢ (U : Set E)))
    (hR : ContMDiffOn (I.prod I) (I.prod 𝓘(ℝ, E)) ∞ R D) :
    ContMDiff (I.prod I) (I.prod 𝓘(ℝ, E)) ∞ (openProductInverse S U D R hRD) := by
  have h := hR.comp_contMDiff contMDiff_subtype_val (fun z : D => z.property)
  have h₁ : ContMDiff (I.prod I) I ∞
      (fun z : D => (⟨(R z).1, (hRD z.property).1⟩ : S)) :=
    (ContMDiff.subtypeVal_comp_iff S _).mp (contMDiff_fst.comp h)
  have h₂ : ContMDiff (I.prod I) 𝓘(ℝ, E) ∞
      (fun z : D => (⟨(R z).2, (hRD z.property).2⟩ : U)) :=
    (ContMDiff.subtypeVal_comp_iff U _).mp (contMDiff_snd.comp h)
  exact h₁.prodMk h₂

variable [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [I.Boundaryless]
  [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable [RiemannianBundle (fun p : M => TangentSpace I p)]
  [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun p : M => TangentSpace I p)]
  (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm g)
  (q : ∀ p, MetricTangentCoframe g p) {c : M}
  (B : DiagonalInverseBranch g hEnorm c)

/-- The actual joint chart/density factory supplies exactly the open parameter
spaces and smooth inverse needed by the joint transport/output-frame engines.
Both directions retain the SAME original maps and all center identities. -/
theorem originalFramedOpenParameter_exists {U₀ : Set M} (hU₀ : IsOpen U₀) (hcU₀ : c ∈ U₀)
    (hq : ∀ w : E, ContMDiffOn I I.tangent ∞
      (fun p => (⟨p, ((q p).toContinuousLinearEquiv g).symm w⟩ : TangentBundle I M)) U₀) :
    let Φ : M → E → M := fun p => framedSlice g hEnorm q B p
    let J : M → E → ℝ := fun p v => framedDensity g hEnorm q B (p, v)
    ∃ S : TopologicalSpace.Opens M, c ∈ S ∧ (S : Set M) ⊆ U₀ ∧
      ∃ r : ℝ, 0 < r ∧ ∃ D : TopologicalSpace.Opens (M × M), (c, c) ∈ D ∧
        (D : Set (M × M)) ⊆ B.dom ∧
        MapsTo (ProMetricCoframeFamilyConsumer.originalFrameInverse g q)
          ((S : Set M) ×ˢ Metric.closedBall (0 : E) (4 * r)) B.hom.source ∧
        let U : TopologicalSpace.Opens E := ⟨Metric.ball 0 (4 * r), Metric.isOpen_ball⟩
        StarConvex ℝ 0 (U : Set E) ∧
        ContMDiffOn (I.prod 𝓘(ℝ, E)) I ∞ (Function.uncurry Φ) ((S : Set M) ×ˢ (U : Set E)) ∧
        ContMDiffOn (I.prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞ (Function.uncurry J)
          ((S : Set M) ×ˢ (U : Set E)) ∧
        (∀ z ∈ (S : Set M) ×ˢ (U : Set E), 0 < J z.1 z.2) ∧
        (∀ p ∈ S, Φ p 0 = p ∧ J p 0 = 1) ∧
        ∃ Ψ : D → S × U, ContMDiff (I.prod I) (I.prod 𝓘(ℝ, E)) ∞ Ψ ∧
          (∀ z : D, (((Ψ z).1 : M), ((Ψ z).2 : E)) = framedBranchInverse g hEnorm q B z) ∧
          (∀ z : D, ((Ψ z).1 : M) = (z : M × M).1 ∧
            Φ (Ψ z).1 (Ψ z).2 = (z : M × M).2) ∧
          (∀ a : S × U, ∃ h : ((a.1 : M), Φ a.1 a.2) ∈ D,
            Ψ ⟨((a.1 : M), Φ a.1 a.2), h⟩ = a) := by
  obtain ⟨S, hS, hcS, hSU, r, hr, D, hD, hcD, hDB, hXi, _, hF, hR,
      hFD, hRD, hleft, hright, hJ, hJpos, hJzero, _⟩ :=
    originalFramedDensity_exists g hEnorm q B hU₀ hcU₀ hq
  let S' : TopologicalSpace.Opens M := ⟨S, hS⟩
  let U' : TopologicalSpace.Opens E := ⟨Metric.ball 0 (4 * r), Metric.isOpen_ball⟩
  let D' : TopologicalSpace.Opens (M × M) := ⟨D, hD⟩
  let R := framedBranchInverse g hEnorm q B
  let Ψ := openProductInverse S' U' D' R hRD
  refine ⟨S', hcS, hSU, r, hr, D', hcD, hDB, hXi,
    (convex_ball (0 : E) (4 * r)).starConvex (Metric.mem_ball_self (by positivity)),
    contMDiff_snd.comp_contMDiffOn hF, hJ, hJpos, ?_, Ψ,
    contMDiff_openProductInverse S' U' D' R hRD hR, ?_, ?_, ?_⟩
  · intro p hp
    exact ⟨congrArg Prod.snd (framedExponential_zero g hEnorm q p), hJzero p hp⟩
  · intro z
    rfl
  · intro z
    exact ⟨framedBranchInverse_fst g hEnorm q B (hDB z.property),
      congrArg Prod.snd (hright z.property)⟩
  · intro a
    let z : M × E := ((a.1 : M), (a.2 : E))
    have hz : z ∈ S ×ˢ Metric.ball (0 : E) (4 * r) := ⟨a.1.property, a.2.property⟩
    refine ⟨hFD hz, ?_⟩
    apply Prod.ext
    · apply Subtype.ext
      exact congrArg Prod.fst (hleft hz)
    · apply Subtype.ext
      exact congrArg Prod.snd (hleft hz)

#check @openProductInverse
#print axioms openProductInverse
#check @openProductInverse_value
#print axioms openProductInverse_value
#check @contMDiff_openProductInverse
#print axioms contMDiff_openProductInverse
#check @originalFramedOpenParameter_exists
#print axioms originalFramedOpenParameter_exists
end IndexTheory.SpinCIndex.ProFramedParameterConsumer
