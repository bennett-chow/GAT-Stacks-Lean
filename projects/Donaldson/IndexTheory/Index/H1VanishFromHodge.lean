import IndexTheory.Index.H1KernelVanish
import IndexTheory.Index.DeRhamOneVanish
import IndexTheory.Index.OneFormPairingBridge
import IndexTheory.Index.TwoFormPairingBridge
import IndexTheory.Hodge.SmoothHodgeTheorem
import IndexTheory.Analysis.FormCodifferentialAdjoint
import IndexTheory.Index.OriginalH1ClosedCoclosedApproximation4
import IndexTheory.Index.ActualCoulombH1KernelCharacterization4
import IndexTheory.Index.ActualExactGradientExterior4
import DifferentialGeometry.Tensor.Exterior.ZeroForm
import Mathlib.Tactic.Linter

/-!
# H1 vanishing from Ayush's Hodge theory

On a compact simply connected Riemannian 4-manifold, every completed closed and co-closed real H1
one-form vanishes: `H1KernelVanish.H1ClosedCoclosedVanish` holds for every geometry. With
`SixInputsVanish`, this discharges the input `AllH1VanishInput` of the Donaldson headline.

Let `u` be a completed real H1 one-form with `δu = 0` and `du = 0`, and let `ũ` be its L² image.
1. Codex's `exists_actual_closed_coclosed_graph_sequence` gives smooth `αₙ` with
   `emb αₙ → ũ` in L² and `fullExterior αₙ → 0`.
2. For a smooth test one-form β, Ayush's smooth Hodge decomposition reads
   `β = P β + dφ + δγ`. The harmonic part `P β` vanishes because `H¹_dR = 0` (L1,
   `DeRhamOneVanish`, through `harmonicFormDeRhamEquiv`).
3. `⟪emb αₙ, emb β⟫ = ⟪emb αₙ, emb (dφ)⟫ + Re⟪emb (fullExterior αₙ), emb (i γ)⟫`, by L5
   (`OneFormPairingBridge`), Ayush's adjoint identity `metricFormL2Inner_exteriorDerivative`, and
   L6 (`TwoFormPairingBridge`). Here `dφ` is the differential of the smooth function `φ` (DG's
   0-form equivalence and Codex's `ofCotangent_gradient_eq_exterior`).
4. In the limit, the first term tends to `⟪ũ, emb (dφ)⟫ = ⟪δu, φ⟫ = 0` (Codex's
   `delta1_weak_adjoint`), and the second tends to 0. So `⟪ũ, emb β⟫ = 0` for every smooth β.
5. Hence `⟪ũ, ũ⟫ = lim ⟪ũ, emb αₙ⟫ = 0`, so `ũ = 0`, and `u = 0` because the H1-to-L² inclusion is
   injective.
-/
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 256
set_option backward.isDefEq.respectTransparency false
namespace IndexTheory.Index.H1VanishFromHodge
open Bundle Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Geometry.Curvature
open Spin4 Spin4.VariationWeitzenbock4
open MetricComplexTwoForm4 MetricTwoFormRange4 HermitianSectionH3ClosedRange
open OneFormPairingBridge TwoFormPairingBridge
open scoped Manifold ContDiff Topology
local notation "R4" => EuclideanSpace ℝ (Fin 4)
private local instance : NormedAddCommGroup positiveSpinors := inferInstance
private local instance : InnerProductSpace ℂ positiveSpinors := inferInstance
private local instance : NormedSpace ℝ positiveSpinors := inferInstance
private local instance : NormedAddCommGroup negativeSpinors := inferInstance
private local instance : InnerProductSpace ℂ negativeSpinors := inferInstance
private local instance : NormedSpace ℝ negativeSpinors := inferInstance
private local instance : NormedAddCommGroup C6 :=
  inferInstanceAs (NormedAddCommGroup (EuclideanSpace ℂ (Fin 6)))
private local instance : InnerProductSpace ℂ C6 :=
  inferInstanceAs (InnerProductSpace ℂ (EuclideanSpace ℂ (Fin 6)))
private local instance : NormedSpace ℝ C6 := NormedSpace.restrictScalars ℝ ℂ C6
variable {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ R4 H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [BoundarylessManifold I M] [T2Space M] [CompactSpace M]
  [SigmaCompactSpace M]

omit [SigmaCompactSpace M] in
/-- **L2.** On a compact simply connected manifold the harmonic projection of every smooth
one-form vanishes. -/
theorem smoothHodgeProjection_one_eq_zero [SimplyConnectedSpace M]
    (g : SmoothRiemannianMetric I M) (β : DifferentialForm I M 1) :
    smoothHodgeProjection g 1 β = 0 := by
  have hmem : smoothHodgeProjection g 1 β ∈ (metricHodgeLaplacian g 1).ker :=
    metricHodgeLaplacian_projection g 1 β
  have := DeRhamOneVanish.deRhamCohomology_one_subsingleton I (M := M)
  have h0 : (⟨_, hmem⟩ : (metricHodgeLaplacian g 1).ker) = 0 :=
    (harmonicFormDeRhamEquiv g 1).injective (Subsingleton.elim _ _)
  exact congrArg Subtype.val h0

variable {ι : Type*} (C : SpinCCocycle4 I M ι) (g : SmoothRiemannianMetric I M)
  (q : ι → ∀ x : M, MetricTangentCoframe g x)
  (hm : MatchesMetricCoframes (C := C) g q)
  (hq : ∀ i, ∀ v : R4, ContMDiffOn I I.tangent ∞
    (fun y => (⟨y, ((q i y).toContinuousLinearEquiv g).symm v⟩ : TangentBundle I M))
    (C.baseSet i))
  {κ : Type*} (Q : MetricComplexCotangent.MetricCoframeCover g κ)
  {J₀ : Type*} [Fintype J₀]
  (σ : SmoothPartitionOfUnity J₀ I M Set.univ) (a₀ b₀ : J₀ → M)
  (ha₀ : ∀ j, tsupport (σ j) ⊆ (chartAt H (a₀ j)).source)
  (hb₀ : ∀ j, tsupport (σ j) ⊆
    (trivializationAt MetricComplexCotangent.C4 Q.complexCore.Fiber (b₀ j)).baseSet)
private local instance exteriorFiberNormed : ∀ x, NormedAddCommGroup ((complexCore C).Fiber x) :=
  fun x => MetricComplexTwoForm4.fiberNormedAddCommGroup C x
private local instance exteriorFiberInner : ∀ x, InnerProductSpace ℂ ((complexCore C).Fiber x) :=
  fun x => MetricComplexTwoForm4.fiberInnerProductSpace C x
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance : NeZero (Module.finrank ℝ R4) := ⟨by simp⟩

/-- **H1 vanishing.** On a compact simply connected Riemannian 4-manifold, every completed closed
and co-closed real H1 one-form vanishes. -/
theorem h1ClosedCoclosedVanish [SimplyConnectedSpace M] :
    H1KernelVanish.H1ClosedCoclosedVanish C g q hm hq Q σ a₀ b₀ ha₀ hb₀ := by
  intro u hδ hd
  have hu := (ActualCoulombH1KernelCharacterization4.coulomb1_zero_iff_completed_closed_coclosed
    C g q hm hq Q σ a₀ b₀ ha₀ hb₀ u).mpr ⟨hδ, hd⟩
  obtain ⟨α, -, h2, h3, -⟩ :=
    OriginalH1ClosedCoclosedApproximation4.exists_actual_closed_coclosed_graph_sequence
      C g q hm hq Q σ a₀ b₀ ha₀ hb₀ u hu
  have key : ∀ (β : SmoothRealOneForm (I := I) (M := M)),
      Inner.inner ℝ (MetricCotangentH1Real.realInclusion Q σ a₀ b₀ ha₀ hb₀ u)
        (MetricCotangentL2Real.realSmoothEmbedding Q β) = 0 := by
    intro β
    let β' := DifferentialForm.ofCotangent (fun x => β x) β.contMDiff
    let φ := metricCodifferential g 0 (smoothHodgeGreen g 1 β')
    let γ := DifferentialForm.exteriorDerivative (smoothHodgeGreen g 1 β')
    have hdec : β' = DifferentialForm.exteriorDerivative φ + metricCodifferential g 1 γ := by
      have h := smooth_hodge_decomposition g 0 β'
      rw [smoothHodgeProjection_one_eq_zero g β'] at h
      exact h.trans (congrArg (· + metricCodifferential g 1 γ) (zero_add _))
    let f : C^∞⟮I, M; ℝ⟯ := DifferentialForm.toFunctionMap φ
    have hφ : DifferentialForm.exteriorDerivative φ =
        DifferentialForm.ofCotangent (fun x => WeakLocalization4.cutoffDifferential f.contMDiff x)
          (WeakLocalization4.cutoffDifferential f.contMDiff).contMDiff := by
      rw [ActualExactGradientExterior4.ofCotangent_gradient_eq_exterior]
      exact congrArg DifferentialForm.exteriorDerivative
        (DifferentialForm.ofFunctionMap_toFunctionMap φ).symm
    have hseq : ∀ n, Inner.inner ℝ (MetricCotangentL2Real.realSmoothEmbedding Q (α n))
          (MetricCotangentL2Real.realSmoothEmbedding Q β) =
        Inner.inner ℝ (MetricCotangentL2Real.realSmoothEmbedding Q (α n))
            (MetricCotangentL2Real.realSmoothEmbedding Q
              (WeakLocalization4.cutoffDifferential f.contMDiff)) +
          (Inner.inner ℂ (HermitianSectionL2.smoothEmbedding (F := C6) (V := (complexCore C).Fiber) I
              (riemannianVolumeMeasure I M g) (imaginarySection C g q hm hq
                (SmoothDPlus4.realExterior (α n))))
            (HermitianSectionL2.smoothEmbedding (F := C6) (V := (complexCore C).Fiber) I
              (riemannianVolumeMeasure I M g) (imaginarySection C g q hm hq γ))).re := by
      intro n
      rw [inner_realSmoothEmbedding_eq_metricFormL2Inner Q (α n) β,
        inner_realSmoothEmbedding_eq_metricFormL2Inner Q (α n)
          (WeakLocalization4.cutoffDifferential f.contMDiff),
        ← metricFormL2Inner_two_eq C g q hm hq]
      change metricFormL2Inner g _ β' = _
      rw [hdec, metricFormL2Inner_add_right, hφ]
      congr 1
      exact (metricFormL2Inner_exteriorDerivative g 1 _ γ).symm
    have hA0 : Inner.inner ℝ (MetricCotangentH1Real.realInclusion Q σ a₀ b₀ ha₀ hb₀ u)
        (MetricCotangentL2Real.realSmoothEmbedding Q
          (WeakLocalization4.cutoffDifferential f.contMDiff)) = 0 := by
      rw [← MetricCotangentCodifferentialH1.delta1_weak_adjoint, hδ, inner_zero_left]
    have hA := Filter.Tendsto.inner (𝕜 := ℝ) h2 (tendsto_const_nhds (x := MetricCotangentL2Real.realSmoothEmbedding Q
      (WeakLocalization4.cutoffDifferential f.contMDiff)))
    have hB : Tendsto (fun n => (Inner.inner ℂ (HermitianSectionL2.smoothEmbedding (F := C6)
          (V := (complexCore C).Fiber) I (riemannianVolumeMeasure I M g)
          (imaginarySection C g q hm hq (SmoothDPlus4.realExterior (α n))))
        (HermitianSectionL2.smoothEmbedding (F := C6) (V := (complexCore C).Fiber) I
          (riemannianVolumeMeasure I M g) (imaginarySection C g q hm hq γ))).re) atTop (𝓝 0) := by
      have h := (Complex.continuous_re.tendsto _).comp (Filter.Tendsto.inner (𝕜 := ℂ) h3 (tendsto_const_nhds
        (x := HermitianSectionL2.smoothEmbedding (F := C6) (V := (complexCore C).Fiber) I
          (riemannianVolumeMeasure I M g) (imaginarySection C g q hm hq γ))))
      rw [inner_zero_left, Complex.zero_re] at h
      exact h
    have hL := Filter.Tendsto.inner (𝕜 := ℝ) h2 (tendsto_const_nhds (x := MetricCotangentL2Real.realSmoothEmbedding Q β))
    have hR := (hA.add hB)
    rw [hA0, zero_add] at hR
    exact tendsto_nhds_unique hL (by simpa only [hseq] using hR)
  have hL := Filter.Tendsto.inner (𝕜 := ℝ)
    (tendsto_const_nhds (x := MetricCotangentH1Real.realInclusion Q σ a₀ b₀ ha₀ hb₀ u)) h2
  have h0 : Inner.inner ℝ (MetricCotangentH1Real.realInclusion Q σ a₀ b₀ ha₀ hb₀ u)
      (MetricCotangentH1Real.realInclusion Q σ a₀ b₀ ha₀ hb₀ u) = 0 :=
    tendsto_nhds_unique hL (by simpa only [key] using tendsto_const_nhds)
  apply MetricCotangentH1Real.realInclusion_injective Q σ a₀ b₀ ha₀ hb₀
  rw [map_zero]
  exact inner_self_eq_zero.mp h0

end IndexTheory.Index.H1VanishFromHodge
#lint- only unusedArguments simpNF checkType synTaut
