import SpinCIndex.evidence.ProTransportedFrameConsumer

/-! Assemble the SAME joint radial transport, prescribed source frame and
actual inverse into joint output coframes. All base-fiber equalities, endpoint
values and both smooth evaluation maps are derived. This does not construct
compact covers, gauge/coherence of slices, cutoffs or heat estimates. -/

noncomputable section
open Bundle Set DifferentialGeometry
open IndexTheory.SpinCIndex.ProTransportedFrameConsumer
open scoped Manifold ContDiff Topology
namespace IndexTheory.SpinCIndex.ProJointOutputFrameConsumer

variable {E H M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  {V : M → Type*} [∀ y, NormedAddCommGroup (V y)] [∀ y, InnerProductSpace ℂ (V y)]
  (S : TopologicalSpace.Opens M) (U : TopologicalSpace.Opens E)
  (Φ : M → E → M) (hzero : ∀ p ∈ S, Φ p 0 = p)
  (q₀ : ∀ p, V p ≃ₗᵢ[ℂ] F)

/-- The prescribed original source frame in the PROVED equal initial fiber. -/
def centerInitialCoframe (a : S × U) : V (Φ a.1 ((0 : ℝ) • (a.2 : E))) ≃ₗᵢ[ℂ] F :=
  sourceCoframeAlongEqualBase (s := fun a : S × U => Φ a.1 ((0 : ℝ) • (a.2 : E)))
    (fun a : S × U => by rw [zero_smul]; exact hzero a.1 a.1.property)
    (fun a : S × U => q₀ a.1) a

variable [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V I] [FiniteDimensional ℝ F]
private local instance : InnerProductSpace ℝ F := InnerProductSpace.rclikeToReal ℂ F
private local instance : ∀ x, InnerProductSpace ℝ (V x) := fun x =>
  InnerProductSpace.rclikeToReal ℂ (V x)
variable [IsContMDiffRiemannianBundle I ∞ F V]

/-- A single joint transport produces actual output coframes on the SAME
parameter/output domain. Smooth forward evaluation is a conclusion from the
original metric and unitary inverse columns, not an extra frame hypothesis. -/
theorem exists_jointOutputCoframe
    (D : TopologicalSpace.Opens (M × M)) (Ψ : D → S × U)
    (hΨ : ContMDiff (I.prod I) (I.prod 𝓘(ℝ, E)) ∞ Ψ)
    (hout : ∀ z : D, Φ (Ψ z).1 (Ψ z).2 = (z : M × M).2)
    (hcenter : ∀ z : D, ((Ψ z).1 : M) = (z : M × M).1)
    (T : ∀ t : ℝ, ∀ a : S × U,
      V (Φ a.1 ((0 : ℝ) • (a.2 : E))) ≃L[ℝ] V (Φ a.1 (t • (a.2 : E))))
    (hc : ∀ a : S × U, ∀ b : ℂ, ∀ v, T 1 a (b • v) = b • T 1 a v)
    (hh : ∀ a : S × U, ∀ v w, inner ℂ (T 1 a v) (T 1 a w) = inner ℂ v w)
    (e : Trivialization F (TotalSpace.proj : TotalSpace F V → M))
    [MemTrivializationAtlas e] (he : (S : Set M) ⊆ e.baseSet)
    (hq₀ : ContMDiffOn (I.prod 𝓘(ℝ, F)) (I.prod 𝓘(ℝ, F)) ∞
      (fun z : M × F => (⟨z.1, (q₀ z.1).symm z.2⟩ : TotalSpace F V)) ((S : Set M) ×ˢ univ))
    (hTf : ContMDiffOn ((𝓘(ℝ, ℝ).prod (I.prod 𝓘(ℝ, E))).prod 𝓘(ℝ, F))
      (I.prod 𝓘(ℝ, F)) ∞
      (fun z : (ℝ × (S × U)) × F =>
        (⟨Φ z.1.2.1 (z.1.1 • (z.1.2.2 : E)), T z.1.1 z.1.2
          (e.symmL ℝ (Φ z.1.2.1 ((0 : ℝ) • (z.1.2.2 : E))) z.2)⟩ : TotalSpace F V))
      {z | z.1.1 ∈ Icc 0 1 ∧ Φ z.1.2.1 ((0 : ℝ) • (z.1.2.2 : E)) ∈ e.baseSet}) :
    ∃ q : M → ∀ y, V y ≃ₗᵢ[ℂ] F,
      ContMDiffOn (I.prod (I.prod 𝓘(ℝ, F))) (I.prod 𝓘(ℝ, F)) ∞
        (fun z : M × (M × F) => (⟨z.2.1, (q z.1 z.2.1).symm z.2.2⟩ : TotalSpace F V))
        {z | (z.1, z.2.1) ∈ D} ∧
      ContMDiffOn (I.prod (I.prod 𝓘(ℝ, F))) (I.prod 𝓘(ℝ, F)) ∞
        (fun z : M × TotalSpace F V => (z.2.proj, q z.1 z.2.proj z.2.snd))
        {z | (z.1, z.2.proj) ∈ D} ∧
      (∀ z : D, ∀ ξ : F, HEq ((q (z : M × M).1 (z : M × M).2).symm ξ)
        (T 1 (Ψ z) ((centerInitialCoframe S U Φ hzero q₀ (Ψ z)).symm ξ)) ∧
        HEq ((centerInitialCoframe S U Φ hzero q₀ (Ψ z)).symm ξ)
          ((q₀ (z : M × M).1).symm ξ)) := by
  let γ : ℝ → (S × U) → M := fun t a => Φ a.1 (t • (a.2 : E))
  let qI := centerInitialCoframe S U Φ hzero q₀
  have hbase (a : S × U) : γ 0 a = (a.1 : M) := by
    change Φ a.1 ((0 : ℝ) • (a.2 : E)) = _
    rw [zero_smul]
    exact hzero a.1 a.1.property
  have harg : ContMDiff ((I.prod 𝓘(ℝ, E)).prod 𝓘(ℝ, F)) (I.prod 𝓘(ℝ, F)) ∞
      (fun z : (S × U) × F => ((z.1.1 : M), z.2)) :=
    (contMDiff_subtype_val.comp (contMDiff_fst.comp contMDiff_fst)).prodMk contMDiff_snd
  have hqsource : ContMDiff ((I.prod 𝓘(ℝ, E)).prod 𝓘(ℝ, F)) (I.prod 𝓘(ℝ, F)) ∞
      (fun z : (S × U) × F => (⟨(z.1.1 : M), (q₀ z.1.1).symm z.2⟩ : TotalSpace F V)) :=
    hq₀.comp_contMDiff harg (fun z => ⟨z.1.1.property, mem_univ _⟩)
  have hqI : ContMDiff ((I.prod 𝓘(ℝ, E)).prod 𝓘(ℝ, F)) (I.prod 𝓘(ℝ, F)) ∞
      (fun z : (S × U) × F => (⟨γ 0 z.1, (qI z.1).symm z.2⟩ : TotalSpace F V)) :=
    contMDiff_sourceCoframeAlongEqualBase_inverse hbase (fun a : S × U => q₀ a.1) hqsource
  let qP := transportedCoframe qI (T 1) hc hh
  have hqP : ContMDiff ((I.prod 𝓘(ℝ, E)).prod 𝓘(ℝ, F)) (I.prod 𝓘(ℝ, F)) ∞
      (fun z : (S × U) × F => (⟨γ 1 z.1, (qP z.1).symm z.2⟩ : TotalSpace F V)) :=
    contMDiff_transportedCoframe_inverse (s := γ 0) (t := γ 1) qI (T 1) hc hh e
      (fun a => by rw [hbase a]; exact he a.1.property) hqI
      (contMDiffOn_transport_time_one γ T e hTf)
  have hout' (z : D) : γ 1 (Ψ z) = (z : M × M).2 := by
    simpa only [γ, one_smul] using hout z
  let q := coframeOnParameterDomain D Ψ hout' qP q₀
  refine ⟨q, contMDiffOn_coframeOnParameterDomain_inverse D Ψ hout' qP q₀ hΨ hqP,
    contMDiffOn_coframeOnParameterDomain_forward D Ψ hout' qP q₀ hΨ hqP, ?_⟩
  intro z ξ
  refine ⟨coframeOnParameterDomain_transported_inverse_heq D Ψ hout' q₀ qI (T 1) hc hh z ξ, ?_⟩
  have hinit := sourceCoframeAlongEqualBase_inverse_heq hbase
    (fun a : S × U => q₀ a.1) (Ψ z) ξ
  have hqbase (x y : M) (hxy : x = y) : HEq ((q₀ x).symm ξ) ((q₀ y).symm ξ) := by
    cases hxy
    rfl
  exact hinit.trans (hqbase _ _ (hcenter z))

#check @centerInitialCoframe
#print axioms centerInitialCoframe
#check @exists_jointOutputCoframe
#print axioms exists_jointOutputCoframe
end IndexTheory.SpinCIndex.ProJointOutputFrameConsumer
