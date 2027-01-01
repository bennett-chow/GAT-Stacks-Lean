import Continuation.SignatureJointDensity.SliceTransfer
import Continuation.SignatureJointGeometry.LocalChart

/-! The joint original exponential chart carries its actual normalized metric density. -/
noncomputable section
open Bundle Manifold Set DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.Geometry.Riemannian.Exponential
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

/-- Original exponential coordinates have a positive jointly smooth normalized density on
the same product source as their smooth inverse. The density is computed from the original
metric, original model basis and original exponential, including its actual center value. -/
theorem exists_expMap_trivialization_density_chart (g : SmoothRiemannianMetric I M)
    (e : Trivialization E (π E (TangentSpace I : M → Type _)))
    [MemTrivializationAtlas e] {c : M} (hc : c ∈ e.baseSet)
    {O : Set (M × M)} (hO : IsOpen O) (hcO : (c, c) ∈ O) :
    let Φ : M → E → M := fun x v => expMap g x (e.symmL ℝ x v)
    ∃ S : Set M, IsOpen S ∧ c ∈ S ∧ S ⊆ e.baseSet ∧ ∃ r > 0,
      ∃ χ : OpenPartialHomeomorph (M × E) (M × M),
        χ.source = S ×ˢ Metric.ball 0 (2 * r) ∧ χ.target ⊆ O ∧
        (∀ z ∈ χ.source, χ z = (z.1, Φ z.1 z.2)) ∧
        ContMDiffOn (I.prod 𝓘(ℝ, E)) (I.prod I) ∞ χ χ.source ∧
        ContMDiffOn (I.prod I) (I.prod 𝓘(ℝ, E)) ∞ χ.symm χ.target ∧
        (S ×ˢ Metric.closedBall 0 r ⊆ χ.source) ∧
        (∀ z ∈ χ.source, e.symmL ℝ z.1 z.2 ∈ expDomain g z.1) ∧
        (∀ q ∈ χ.target, (χ.symm q).1 = q.1) ∧
        (∀ x ∈ S, (x, x) ∈ χ.target ∧ χ.symm (x, x) = (x, 0)) ∧
        (∀ z ∈ χ.source, 0 < paramDensity g (Φ z.1) z.2) ∧
        (∀ z ∈ χ.source, 0 < normalizedParamDensity g (Φ z.1) z.2) ∧
        ContMDiffOn (I.prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞
          (fun z => normalizedParamDensity g (Φ z.1) z.2) χ.source ∧
        ∀ x ∈ S, normalizedParamDensity g (Φ x) 0 = 1 := by
  let Φ : M → E → M := fun x v => expMap g x (e.symmL ℝ x v)
  obtain ⟨S, hS, hcS, hSe, r, hr, χ, hs, ht, hf, hsm, hsmInv, hmargin, hdom,
    hbase, hcenter⟩ := exists_expMap_trivialization_chart g e hc hO hcO
  have hb : ∀ p ∈ χ.source, (χ p).1 = p.1 :=
    fun p hp => congrArg Prod.fst (hf p hp)
  have hΦ : ∀ p ∈ χ.source, Φ p.1 p.2 = (χ p).2 :=
    fun p hp => (congrArg Prod.snd (hf p hp)).symm
  have hzero (x : M) (hx : x ∈ S) : (x, (0 : E)) ∈ χ.source := by
    rw [hs]
    exact ⟨hx, Metric.mem_ball_self (mul_pos (by norm_num) hr)⟩
  have hz : MapsTo (fun p : M × E => (p.1, (0 : E))) χ.source χ.source :=
    fun p hp => hzero p.1 ((hs ▸ hp).1)
  have hpos (p : M × E) (hp : p ∈ χ.source) : 0 < paramDensity g (Φ p.1) p.2 :=
    paramDensity_pos_of_slice_eq g χ hb hsm hsmInv Φ hΦ hp
  refine ⟨S, hS, hcS, hSe, r, hr, χ, hs, ht, hf, hsm, hsmInv, hmargin, hdom,
    hbase, hcenter, hpos, ?_, ?_, ?_⟩
  · exact fun p hp => normalizedParamDensity_pos g _ (hpos p hp) (hpos _ (hz hp))
  · exact contMDiffOn_normalizedParamDensity_of_slice_eq g χ hb hsm hsmInv Φ hΦ hz
  · exact fun x hx => normalizedParamDensity_zero g _ (hpos _ (hzero x hx)).ne'

end DifferentialGeometry.Geometry.Riemannian.Exponential
