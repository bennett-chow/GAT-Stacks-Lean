import SpinCIndex.evidence.ProJointRadialCoherenceConsumer
import SpinCIndex.evidence.ProJointOutputFrameConsumer

/-! Whole-segment parallelism and radial gauge of the SAME joint output frame.
Use the actual inverse left law, original endpoint vectors and slice coherence.
No fixed-center existence theorem or unrelated radial coframe is selected. -/

noncomputable section
open Bundle Set DifferentialGeometry
open IndexTheory.SpinCIndex.ProJointOutputFrameConsumer
open IndexTheory.SpinCIndex.ProTransportedFrameConsumer
open scoped Manifold ContDiff Topology
namespace IndexTheory.SpinCIndex.ProJointFrameParallelConsumer

variable {D M F : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [TopologicalSpace M] [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  {V : M → Type*} [∀ y, NormedAddCommGroup (V y)] [∀ y, InnerProductSpace ℂ (V y)]
  (S : TopologicalSpace.Opens M) (U : TopologicalSpace.Opens D)
  (Φ : M → D → M) (hzero : ∀ p ∈ S, Φ p 0 = p)
  (q₀ : ∀ p, V p ≃ₗᵢ[ℂ] F)

/-- All source vectors on a fixed-center slice are the SAME original vector. -/
theorem initialVectors_same_center (p : S) (v w : U) (ξ : F) :
    HEq ((centerInitialCoframe S U Φ hzero q₀ (p, v)).symm ξ)
      ((centerInitialCoframe S U Φ hzero q₀ (p, w)).symm ξ) := by
  have h (a : S × U) : HEq ((centerInitialCoframe S U Φ hzero q₀ a).symm ξ)
      ((q₀ a.1).symm ξ) :=
    sourceCoframeAlongEqualBase_inverse_heq
      (s := fun a : S × U => Φ a.1 ((0 : ℝ) • (a.2 : D)))
      (fun a => by rw [zero_smul]; exact hzero a.1 a.1.property)
      (fun a : S × U => q₀ a.1) a ξ
  exact (h (p, v)).trans (h (p, w)).symm

variable (O : TopologicalSpace.Opens (M × M)) (Ψ : O → S × U)
  (T : ∀ t : ℝ, ∀ a : S × U,
    V (Φ a.1 ((0 : ℝ) • (a.2 : D))) ≃L[ℝ] V (Φ a.1 (t • (a.2 : D))))
  (q : M → ∀ y, V y ≃ₗᵢ[ℂ] F)
  (hleft : ∀ a : S × U, ∃ h : ((a.1 : M), Φ a.1 a.2) ∈ O,
    Ψ ⟨((a.1 : M), Φ a.1 a.2), h⟩ = a)
  (hendpoint : ∀ z : O, ∀ ξ : F,
    HEq ((q (z : M × M).1 (z : M × M).2).symm ξ)
      (T 1 (Ψ z) ((centerInitialCoframe S U Φ hzero q₀ (Ψ z)).symm ξ)))

include hleft hendpoint in
/-- The actual inverse left law identifies the SAME output frame at Phi(p,v)
with its time-one transport from the original source vector. -/
theorem jointOutputCoframe_endpoint (a : S × U) (ξ : F) :
    HEq ((q a.1 (Φ a.1 a.2)).symm ξ)
      (T 1 a ((centerInitialCoframe S U Φ hzero q₀ a).symm ξ)) := by
  obtain ⟨ha, hΨa⟩ := hleft a
  have h := hendpoint ⟨((a.1 : M), Φ a.1 a.2), ha⟩ ξ
  have hval (b c : S × U) (hbc : b = c) :
      HEq (T 1 b ((centerInitialCoframe S U Φ hzero q₀ b).symm ξ))
        (T 1 c ((centerInitialCoframe S U Φ hzero q₀ c).symm ξ)) := by
    cases hbc
    rfl
  exact h.trans (hval _ _ hΨa)

variable (hU : StarConvex ℝ 0 (U : Set D))
  (hscale : ∀ (p : S) (v : U) (r : ℝ) (hr : r ∈ Icc 0 1)
    (ξ : V (Φ p ((0 : ℝ) • (v : D))))
    (η : V (Φ p ((0 : ℝ) • (r • (v : D))))), HEq η ξ → ∀ t ∈ Icc 0 1,
    HEq (T t (p, ⟨r • (v : D), hU.smul_mem v.property hr.1 hr.2⟩) η)
      (T (r * t) (p, v) ξ))

include hleft hendpoint hscale in
/-- The output frame's actual section equals the SAME transported section
on the whole closed radial segment, including both endpoints. -/
theorem jointOutputCoframe_radial_eq_transport (p : S) (v : U) (ξ : F)
    (t : ℝ) (ht : t ∈ Icc 0 1) :
    (q p (Φ p (t • (v : D)))).symm ξ =
      T t (p, v) ((centerInitialCoframe S U Φ hzero q₀ (p, v)).symm ξ) := by
  exact radial_endpoint_section_eq_transport (Φ := Φ p) U hU (fun t v => T t (p, v))
    (hscale p) (fun v => (centerInitialCoframe S U Φ hzero q₀ (p, v)).symm ξ)
    (fun v w => initialVectors_same_center S U Φ hzero q₀ p v w ξ)
    (fun y => (q p y).symm ξ)
    (fun v => jointOutputCoframe_endpoint S U Φ hzero q₀ O Ψ T q hleft hendpoint (p, v) ξ)
    v t ht

variable [FiniteDimensional ℝ F]

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [ChartedSpace H M]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V I]
  (cov : CovariantDerivative I F V)
  (hTpar : ∀ a : S × U, ∀ v : V (Φ a.1 ((0 : ℝ) • (a.2 : D))), ∀ t ∈ Icc 0 1,
    cov.derivAlongWithin (fun s : ℝ => Φ a.1 (s • (a.2 : D)))
      (fun s => T s a v) (Icc 0 1) t = 0)

include hleft hendpoint hscale hTpar in
/-- Parallelism is derived for the SAME output coframe, rather than supplied
as a new hypothesis about a separately chosen frame. -/
theorem jointOutputCoframe_radial_parallel (p : S) (v : U) (ξ : F)
    (t : ℝ) (ht : t ∈ Icc 0 1) :
    cov.derivAlongWithin (fun s : ℝ => Φ p (s • (v : D)))
      (fun s => (q p (Φ p (s • (v : D)))).symm ξ) (Icc 0 1) t = 0 := by
  have h := jointOutputCoframe_radial_eq_transport S U Φ hzero q₀ O Ψ T q
    hleft hendpoint hU hscale p v ξ
  exact (cov.derivAlongWithin_congr h (h t ht)).trans
    (hTpar (p, v) ((centerInitialCoframe S U Φ hzero q₀ (p, v)).symm ξ) t ht)

private local instance : InnerProductSpace ℝ F := InnerProductSpace.rclikeToReal ℂ F
private local instance : ∀ y, InnerProductSpace ℝ (V y) := fun y =>
  InnerProductSpace.rclikeToReal ℂ (V y)
include hleft hendpoint hscale hTpar in
/-- Joint inverse-frame smoothness and the actual joint chart yield radial
gauge for the SAME output coframe. No separate gauge assumption is added. -/
theorem jointOutputCoframe_radial_gauge
    (hqi : ContMDiffOn (I.prod (I.prod 𝓘(ℝ, F))) (I.prod 𝓘(ℝ, F)) ∞
      (fun z : M × (M × F) => (⟨z.2.1, (q z.1 z.2.1).symm z.2.2⟩ : TotalSpace F V))
      {z | (z.1, z.2.1) ∈ O})
    (hΦ : ContMDiffOn (I.prod 𝓘(ℝ, D)) I ∞ (Function.uncurry Φ)
      ((S : Set M) ×ˢ (U : Set D))) (p : S) (v : U) :
    pulledColumnConnectionForm cov (realUnitaryCoframe (q p)) (Φ p) (v : D) (v : D) = 0 := by
  obtain ⟨hpv, _⟩ := hleft (p, v)
  have hopen : IsOpen {y : M | ((p : M), y) ∈ O} :=
    O.isOpen.preimage (continuous_const.prodMk continuous_id)
  have hcol (ξ : F) : ContMDiffOn I (I.prod 𝓘(ℝ, F)) ∞
      (fun y => (⟨y, (q p y).symm ξ⟩ : TotalSpace F V)) {y | ((p : M), y) ∈ O} :=
    hqi.comp (contMDiffOn_const.prodMk (contMDiffOn_id.prodMk contMDiffOn_const))
      (fun _ hy => hy)
  have hΦp : ContMDiffOn 𝓘(ℝ, D) I ∞ (Φ p) U :=
    hΦ.comp (contMDiffOn_const.prodMk contMDiffOn_id) (fun _ hv => ⟨p.property, hv⟩)
  apply pulledColumnConnection_radial_zero_of_parallel cov (realUnitaryCoframe (q p)) (v : D)
  · intro ξ
    exact ((hcol ξ).contMDiffAt (hopen.mem_nhds hpv)).of_le (by simp)
  · exact (hΦp.contMDiffAt (U.isOpen.mem_nhds v.property)).mdifferentiableAt (by simp)
  · intro ξ
    exact jointOutputCoframe_radial_parallel S U Φ hzero q₀ O Ψ T q
      hleft hendpoint hU hscale cov hTpar p v ξ 1 (by constructor <;> norm_num)

#check @initialVectors_same_center
#print axioms initialVectors_same_center
#check @jointOutputCoframe_endpoint
#print axioms jointOutputCoframe_endpoint
#check @jointOutputCoframe_radial_eq_transport
#print axioms jointOutputCoframe_radial_eq_transport
#check @jointOutputCoframe_radial_parallel
#print axioms jointOutputCoframe_radial_parallel
#check @jointOutputCoframe_radial_gauge
#print axioms jointOutputCoframe_radial_gauge
end IndexTheory.SpinCIndex.ProJointFrameParallelConsumer
