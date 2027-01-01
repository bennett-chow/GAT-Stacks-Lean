/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.Geometry.Comparison.DirectionalShadow
import CheegerColdingNaber.Geometry.Measure.NestedBallProbability
import CheegerColdingNaber.Topology.Constructions

/-! Smooth directional comparison on the exact unit-normalized closed-ball
finite measure. A strict containing-ball margin supplies ambient openness and
localizes the entire shadow before either outer mass is identified.
Source: Cheeger--Colding I, Appendix A.2, p.473, with the corrected annulus factor. -/

noncomputable section
open Bundle Manifold Set Filter MeasureTheory
open DifferentialGeometry Geometry.Riemannian Geometry.Riemannian.VolumeComparison
open DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff ENNReal ProbabilityTheory
namespace DifferentialGeometry.Geometry.Riemannian.VolumeComparison
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [T2Space (TangentBundle I M)] [ConnectedSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The actual weighted source-ball finite measure satisfies directional
comparison on relative open sets, preserving the original unit-ball denominator. -/
theorem unit_normalized_volume_open_set_le_radial_shadow
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g)
    (hn : 2 ≤ Module.finrank ℝ E) (o p : M)
    {q a b c d R T : ℝ} (hq : 0 ≤ q) (ha : 0 ≤ a) (hab : a ≤ b) (hbc : b ≤ c)
    (hcd : c ≤ d) (hdT : d < T) (hR : 0 < R)
    (hmargin : riemannianEDistOf g o p + ENNReal.ofReal d < ENNReal.ofReal R)
    (hRic : ricciBoundedBelowOn g (riemannianBallOf g p T)
      (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-(q ^ 2))))
    (U : Set (riemannianClosedBallOf g o R)) (hU : IsOpen U)
    (hUsub : ∀ z ∈ U, ENNReal.ofReal c < riemannianEDistOf g p z ∧
      riemannianEDistOf g p z ≤ ENNReal.ofReal d) :
    let μ := riemannianVolumeMeasure I M g
    let ν := (μ (riemannianBallOf g o R) / μ (riemannianBallOf g o 1)).toNNReal •
      (riemannianBallProbability g hg o R hR).toFiniteMeasure
    (ν : Measure (riemannianClosedBallOf g o R)) U *
      ENNReal.ofReal (hyperbolicRadialVolume q (Module.finrank ℝ E - 1) b -
        hyperbolicRadialVolume q (Module.finrank ℝ E - 1) a) ≤
    ENNReal.ofReal (hyperbolicRadialVolume q (Module.finrank ℝ E - 1) d -
      hyperbolicRadialVolume q (Module.finrank ℝ E - 1) c) *
      (ν : Measure (riemannianClosedBallOf g o R)) {x |
        ENNReal.ofReal a < riemannianEDistOf g p x ∧
        riemannianEDistOf g p x ≤ ENNReal.ofReal b ∧
        ∃ z ∈ U, riemannianEDistOf g p x + riemannianEDistOf g x z =
          riemannianEDistOf g p z} := by
  let : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I M
  let : T3Space M := inferInstance
  let : RiemannianBundle (fun x : M => TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x) :=
    ⟨⟨g.inner, g.contMDiff.continuous, by intro x v w; rfl⟩⟩
  let : EMetricSpace M := EMetricSpace.ofRiemannianMetric I M
  let : IsRiemannianManifold I M := ⟨fun _ _ => rfl⟩
  let : CompleteSpace M := hg.complete
  have hEnorm : IsMetricNorm (I := I) g :=
    fun x v => tensor0SBundle_enorm_eq_riemannianBundle_enorm (I := I) g x v
  let W : Set M := Subtype.val '' U
  let S : Set M := {x | ENNReal.ofReal a < riemannianEDistOf g p x ∧
    riemannianEDistOf g p x ≤ ENNReal.ofReal b ∧
    ∃ z ∈ W, riemannianEDistOf g p x + riemannianEDistOf g x z = riemannianEDistOf g p z}
  have hloc {x : M} (hx : riemannianEDistOf g p x ≤ ENNReal.ofReal d) :
      x ∈ riemannianBallOf g o R :=
    (riemannianEDistOf_triangle g o p x).trans_lt
      ((add_le_add le_rfl hx).trans_lt hmargin)
  have hW : W ⊆ riemannianBallOf g o R := by
    rintro _ ⟨x, hx, rfl⟩
    exact hloc (hUsub x hx).2
  have hS : S ⊆ riemannianBallOf g o R := by
    intro x hx
    exact hloc (hx.2.1.trans (ENNReal.ofReal_le_ofReal (hbc.trans hcd)))
  have hopen : IsOpen W := by
    apply isOpen_subtype_image_of_subset_interior hU
    apply hW.trans
    apply interior_maximal _ (isOpen_lt (continuous_riemannianEDist g o) continuous_const)
    exact fun _ hx => (show riemannianEDistOf g o _ < ENNReal.ofReal R from hx).le
  let S' : Set (riemannianClosedBallOf g o R) := Subtype.val ⁻¹' S
  have hSimage : Subtype.val '' S' = S := by
    exact image_preimage_eq_of_subset fun x hx =>
      ⟨⟨x, (show riemannianEDistOf g o x < ENNReal.ofReal R from hS hx).le⟩, rfl⟩
  have hSe : S' = {x : riemannianClosedBallOf g o R |
      ENNReal.ofReal a < riemannianEDistOf g p x ∧
      riemannianEDistOf g p x ≤ ENNReal.ofReal b ∧
      ∃ z ∈ U, riemannianEDistOf g p x + riemannianEDistOf g x z =
        riemannianEDistOf g p z} := by
    ext x
    simp only [S', S, W, mem_preimage, mem_ofPred_eq, exists_mem_image]
  have hcomp := volume_open_set_le_radial_shadow g hEnorm hn p hq ha hab hbc hcd hdT hRic
    W hopen (by rintro _ ⟨z, hz, rfl⟩; exact hUsub z hz)
  simp only [← riemannianEDistOf_eq_riemannianEDist g hEnorm] at hcomp
  dsimp only
  rw [← hSe, unit_normalized_finiteBallProbability_apply g hg o R hR U hW,
    unit_normalized_finiteBallProbability_apply g hg o R hR S' (hSimage ▸ hS), hSimage]
  have hh := mul_le_mul' hcomp
    (le_refl ((riemannianVolumeMeasure I M g) (riemannianBallOf g o 1))⁻¹)
  simpa only [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using hh

end DifferentialGeometry.Geometry.Riemannian.VolumeComparison
