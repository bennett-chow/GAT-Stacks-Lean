/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.PhysicalBufferRows
import RicciFlow.VolumeDichotomy.UniformMetricReference

/-! # Two-sided metric comparison in the original physical columns -/
noncomputable section
open Set Filter Function MeasureTheory DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.PDE.RicciFlow.Soliton
open DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Structure RicciFlow.Geometry
open scoped Manifold ContDiff Topology ENNReal
namespace RicciFlow.VolumeDichotomy
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M N : Type*} [TopologicalSpace M] [TopologicalSpace N] [ChartedSpace E M] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ M] [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space M] [T2Space N]
  [SigmaCompactSpace M] [SigmaCompactSpace N] [ConnectedSpace M] [ConnectedSpace N]
  [T2Space (TangentBundle 𝓘(ℝ, E) M)] [T2Space (TangentBundle 𝓘(ℝ, E) N)]
  {g : SmoothRiemannianMetric 𝓘(ℝ, E) M} {f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯}
  {hn : normalizedGradientRicciSoliton g f} {o : M}
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance : MeasurableSpace N := borel N
private local instance : BorelSpace N := ⟨rfl⟩
namespace CandidateCanonicalLimitWitness


/-- The original comparison map has two-sided quadratic distortion at most
a factor of two throughout a given compact spatial set and closed slab. -/
def retainsPhysicalMetric (W : CandidateCanonicalLimitWitness (N := N) g f hn o)
    (n i : ℕ) (C : Set M) {q : ℝ} (hq : 0 < q) (h : ℝ) : Prop :=
  let Φ := W.scalarPhysicalMap n i q
  C ⊆ Φ.source ∧ ∀ t ∈ Icc (-((n : ℝ) + 1)) h, ∀ x ∈ C, ∀ v : TangentSpace 𝓘(ℝ, E) x,
    let d := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) Φ x v
    let G := localSignScaledMetric hn q hq t
    let G' := W.scalarPhysicalMetric n i hq t
    G.inner x v v ≤ 2 * G'.inner (Φ x) d d ∧ G'.inner (Φ x) d d ≤ 2 * G.inner x v v

omit [ConnectedSpace N] in
/-- Compact two-sided comparison follows from the zeroth-order metric jet.
It holds at every sufficiently late original physical index. -/
theorem eventually_retainsPhysicalMetric (W : CandidateCanonicalLimitWitness (N := N) g f hn o)
    (n : ℕ) {C : Set M} (hC : IsCompact C) {q h : ℝ} (hq : 0 < q) (hh : 0 < h)
    (hs : h ≤ q / 2) : ∀ᶠ i in atTop, W.retainsPhysicalMetric n i C hq h := by
  let V := scalarDiagonalTail W.source n q
  let d := 2 * scalarSourceDepth n q + 1
  let o' := (W.tail d).offset
  let G := localSignScaledMetric hn q hq
  let cmp := W.scalarKernelComparison n hq hs V
  let a := -((n : ℝ)+1)
  have hab : a ≤ h := by dsimp [a]; linarith [Nat.cast_nonneg (α := ℝ) n]
  let T := RealTimeInterval.infiniteOpen q 0 hq
  have hflow := scalarBlowupMetric_isSolutionOn hn hq T (fun _ ht => ht)
  have hwin : Icc a h ⊆ T.regular := fun _ ht => ht.2.trans_lt (hs.trans_lt (half_lt_self hq))
  have jets := eventually_relative_metric_jets_lt cmp.reference G cmp.extensionMetric hab
    (hflow.smoothMetric.metricCLMSection_contMDiffOn hwin) hC 0 (cmp.jets _ hC 0)
    (by norm_num : (0:ℝ)<1/2)
  obtain ⟨k,hk⟩ := eventually_atTop.mp (jets.and (cmp.agrees _ hC))
  filter_upwards [eventually_ge_atTop (o'+k)] with i hi
  let j := i-o'
  have hj : k ≤ j := by dsimp [j]; omega
  have he : o'+j = i := by dsimp [j]; omega
  obtain ⟨hjet,O,_,hCO,hsource,hagree⟩ := hk j hj
  refine ⟨hCO.trans hsource,?_⟩
  intro t ht x hx v
  have hsm := hjet t ht x hx 0 le_rfl
  have hb := metricDifference_abs_le (cmp.extensionMetric j t) (G t) (G t) x v v
  rw [mul_assoc,Real.mul_self_sqrt (metric_inner_self_nonneg _ _ _)] at hb
  have heq := hagree t ht x (hCO hx) v v
  change (cmp.extensionMetric j t).inner x v v = (V.scalarRecanonicalMetric (o'+j) hq t).inner
    _ _ _ at heq
  rw [he] at heq
  let value := (cmp.extensionMetric j t).inner x v v
  have hval : value = (W.scalarPhysicalMetric n i hq t).inner (W.scalarPhysicalMap n i q x)
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (W.scalarPhysicalMap n i q) x v)
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (W.scalarPhysicalMap n i q) x v) := heq
  apply (congrArg (fun a : ℝ => (G t).inner x v v ≤ 2*a ∧ a ≤ 2*(G t).inner x v v) hval).mp
  dsimp only [value]
  have hdiff := hb.trans (mul_le_mul_of_nonneg_right hsm.le (metric_inner_self_nonneg (G t) x v))
  constructor <;>
    linarith [(abs_le.mp hdiff).1,(abs_le.mp hdiff).2,metric_inner_self_nonneg (G t) x v]

end CandidateCanonicalLimitWitness
end RicciFlow.VolumeDichotomy
