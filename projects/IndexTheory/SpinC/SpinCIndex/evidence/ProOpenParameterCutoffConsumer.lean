import SpinCIndex.evidence.ProFramedCutoffConsumer
import SpinCIndex.evidence.ProFramedParameterConsumer

/-! Recover the ambient actual inverse laws from the retained OPEN parameter
inverse, then construct a cutoff for that SAME family. This consumes exactly
the data retained by the original two-chirality local family construction. -/

noncomputable section
open Bundle DifferentialGeometry Set
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Exponential
open IndexTheory.Index
open IndexTheory.SpinCIndex.ProFramedBranchConsumer
open IndexTheory.SpinCIndex.ProFramedDensityConsumer
open IndexTheory.SpinCIndex.ProFramedCutoffConsumer
open scoped Manifold ContDiff Topology
namespace IndexTheory.SpinCIndex.ProOpenParameterCutoffConsumer

variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

variable [RiemannianBundle (fun p : M => TangentSpace I p)]
  [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun p : M => TangentSpace I p)]
  (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm g)
  (q : ∀ p, MetricTangentCoframe g p) {c : M}
  (B : DiagonalInverseBranch g hEnorm c)

/-- The open parameter inverse retained by the spinor family suffices for a
cutoff on that SAME domain/radius. Neither branch nor frames are reselected. -/
theorem originalOpenParameterCutoff_exists
    (S : TopologicalSpace.Opens M) {r : ℝ} (hr : 0 < r)
    (O : TopologicalSpace.Opens (M × M)) (hOB : (O : Set (M × M)) ⊆ B.dom)
    (hΦ : ContMDiffOn (I.prod 𝓘(ℝ, E)) I ∞
      (fun z : M × E => framedSlice g hEnorm q B z.1 z.2)
      ((S : Set M) ×ˢ Metric.ball (0 : E) (4 * r)))
    (Ψ : O → S × (⟨Metric.ball (0 : E) (4 * r), Metric.isOpen_ball⟩ : TopologicalSpace.Opens E))
    (hΨ : ContMDiff (I.prod I) (I.prod 𝓘(ℝ, E)) ∞ Ψ)
    (hΨeq : ∀ z : O, (((Ψ z).1 : M), ((Ψ z).2 : E)) = framedBranchInverse g hEnorm q B z)
    (hΨright : ∀ z : O, ((Ψ z).1 : M) = (z : M × M).1 ∧
      framedSlice g hEnorm q B (Ψ z).1 (Ψ z).2 = (z : M × M).2)
    (hΨleft : ∀ a : S × (⟨Metric.ball (0 : E) (4 * r), Metric.isOpen_ball⟩ : TopologicalSpace.Opens E),
      ∃ h : ((a.1 : M), framedSlice g hEnorm q B a.1 a.2) ∈ O,
        Ψ ⟨((a.1 : M), framedSlice g hEnorm q B a.1 a.2), h⟩ = a) :
    ∃ χ : S × M → ℝ,
      (∀ z, 0 ≤ χ z ∧ χ z ≤ 1) ∧
      ContMDiff (I.prod I) 𝓘(ℝ, ℝ) ∞ χ ∧
      (∀ (p : S) v, v ∈ Metric.closedBall (0 : E) r →
        χ (p, framedSlice g hEnorm q B p v) = 1) ∧
      tsupport χ ⊆ {z | ∃ v ∈ Metric.closedBall (0 : E) (2 * r),
        z.2 = framedSlice g hEnorm q B z.1 v} ∧
      tsupport χ ⊆ {z | ((z.1 : M), z.2) ∈ O} := by
  have hval : ContMDiff (I.prod I) (I.prod 𝓘(ℝ, E)) ∞
      (fun z : O => (((Ψ z).1 : M), ((Ψ z).2 : E))) :=
    (contMDiff_subtype_val.comp (contMDiff_fst.comp hΨ)).prodMk
      (contMDiff_subtype_val.comp (contMDiff_snd.comp hΨ))
  have hRsub : ContMDiff (I.prod I) (I.prod 𝓘(ℝ, E)) ∞
      (fun z : O => framedBranchInverse g hEnorm q B z) :=
    hval.congr (fun z => (hΨeq z).symm)
  have hR : ContMDiffOn (I.prod I) (I.prod 𝓘(ℝ, E)) ∞
      (framedBranchInverse g hEnorm q B) O := by
    intro z hz
    exact (contMDiffAt_subtype_iff.mp (hRsub ⟨z, hz⟩)).contMDiffWithinAt
  apply originalFramedCutoff_exists g hEnorm q B S hr O hOB
    (contMDiffOn_fst.prodMk hΦ) hR
  · intro z hz
    exact (hΨleft (⟨z.1, hz.1⟩, ⟨z.2, hz.2⟩)).choose
  · intro z hz
    obtain ⟨h, he⟩ := hΨleft (⟨z.1, hz.1⟩, ⟨z.2, hz.2⟩)
    have hv := hΨeq ⟨(z.1, framedSlice g hEnorm q B z.1 z.2), h⟩
    rw [he] at hv
    exact hv.symm
  · intro z hz
    rw [← hΨeq ⟨z, hz⟩]
    exact Prod.ext (hΨright ⟨z, hz⟩).1 (hΨright ⟨z, hz⟩).2

#check @originalOpenParameterCutoff_exists
#print axioms originalOpenParameterCutoff_exists

end IndexTheory.SpinCIndex.ProOpenParameterCutoffConsumer
