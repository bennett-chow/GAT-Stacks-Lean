import SpinCIndex.evidence.ProFamilyCutoffConsumer
import SpinCIndex.evidence.ProFramedDensityConsumer

/-! A genuine smooth cutoff for the SAME framed exponential family. The
center manifold is the actual open set S. Closed coordinate fibers control
support relative to S × M; no global frame across the boundary of S is claimed. -/

noncomputable section
open Bundle DifferentialGeometry Set
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Exponential
open IndexTheory.Index
open IndexTheory.SpinCIndex.ProFramedBranchConsumer
open IndexTheory.SpinCIndex.ProFramedDensityConsumer
open IndexTheory.SpinCIndex.ProFamilyCutoffConsumer
open scoped Manifold ContDiff Topology
namespace IndexTheory.SpinCIndex.ProFramedCutoffConsumer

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

/-- Specialize the cutoff construction to this original joint branch, keeping
the center and both actual inverse laws. The support is closed relative to S × M. -/
theorem originalFramedCutoff_exists
    (S : TopologicalSpace.Opens M) {r : ℝ} (hr : 0 < r)
    (O : TopologicalSpace.Opens (M × M)) (hOB : (O : Set (M × M)) ⊆ B.dom)
    (hF : ContMDiffOn (I.prod 𝓘(ℝ, E)) (I.prod I) ∞
      (framedExponential g hEnorm q) ((S : Set M) ×ˢ Metric.ball (0 : E) (4 * r)))
    (hR : ContMDiffOn (I.prod I) (I.prod 𝓘(ℝ, E)) ∞
      (framedBranchInverse g hEnorm q B) O)
    (hFD : MapsTo (framedExponential g hEnorm q)
      ((S : Set M) ×ˢ Metric.ball (0 : E) (4 * r)) O)
    (hleft : LeftInvOn (framedBranchInverse g hEnorm q B) (framedExponential g hEnorm q)
      ((S : Set M) ×ˢ Metric.ball (0 : E) (4 * r)))
    (hright : RightInvOn (framedBranchInverse g hEnorm q B) (framedExponential g hEnorm q) O) :
    ∃ χ : S × M → ℝ,
      (∀ z, 0 ≤ χ z ∧ χ z ≤ 1) ∧
      ContMDiff (I.prod I) 𝓘(ℝ, ℝ) ∞ χ ∧
      (∀ (p : S) v, v ∈ Metric.closedBall (0 : E) r →
        χ (p, framedSlice g hEnorm q B p v) = 1) ∧
      tsupport χ ⊆ {z | ∃ v ∈ Metric.closedBall (0 : E) (2 * r),
        z.2 = framedSlice g hEnorm q B z.1 v} ∧
      tsupport χ ⊆ {z | ((z.1 : M), z.2) ∈ O} := by
  let D : Set (S × M) := {z | ((z.1 : M), z.2) ∈ O}
  let Φ : S × E → M := fun z => framedSlice g hEnorm q B z.1 z.2
  let Ψ : S × M → E := fun z => (framedBranchInverse g hEnorm q B ((z.1 : M), z.2)).2
  have hD : IsOpen D := O.isOpen.preimage
    ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
  have hΦ : ContMDiffOn (I.prod 𝓘(ℝ, E)) I ∞ Φ
      (univ ×ˢ Metric.ball (0 : E) (4 * r)) :=
    (contMDiff_snd.comp_contMDiffOn hF).comp
      (((contMDiff_subtype_val.comp contMDiff_fst).prodMk contMDiff_snd).contMDiffOn)
      (fun z hz => ⟨z.1.property, hz.2⟩)
  have hΨ : ContMDiffOn (I.prod I) 𝓘(ℝ, E) ∞ Ψ D :=
    (contMDiff_snd.comp_contMDiffOn hR).comp
      (((contMDiff_subtype_val.comp contMDiff_fst).prodMk contMDiff_snd).contMDiffOn)
      (fun _ hz => hz)
  apply smooth_familyCutoff_exists hr D hD Φ Ψ hΦ hΨ
  · intro p v hv
    exact @hFD ((p : M), v) ⟨p.property, hv⟩
  · intro p v hv
    exact congrArg Prod.snd (@hleft ((p : M), v) ⟨p.property, hv⟩)
  · intro z hz
    have h := congrArg Prod.snd (hright hz)
    have hb := framedBranchInverse_fst g hEnorm q B (hOB hz)
    change framedSlice g hEnorm q B
      (framedBranchInverse g hEnorm q B ((z.1 : M), z.2)).1
      (framedBranchInverse g hEnorm q B ((z.1 : M), z.2)).2 = z.2 at h
    rw [hb] at h
    exact h

#check @originalFramedCutoff_exists
#print axioms originalFramedCutoff_exists

end IndexTheory.SpinCIndex.ProFramedCutoffConsumer
