/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Sobolev.CanonicalPhysicalAction
import RicciFlow.Analysis.Sobolev.VectorInverseMassTimeTest
import RicciFlow.Analysis.Sobolev.VectorWeightedPairing

/-! # Physical weak terminal trace against fixed smooth covectors -/
noncomputable section
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.TensorMetric DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open scoped Manifold ContDiff Topology InnerProductSpace ENNReal BigOperators
namespace DifferentialGeometry.Analysis.Parabolic.TensorSpectral
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
open DifferentialGeometry.Geometry.Operator
attribute [local instance] normedAddCommGroupTangentSpace normedSpaceTangentSpace

/-- The moving sharp of a fixed compact covector is an admissible time test. -/
def movingSharpTestContract (q : SmoothRiemannianMetric I M)
    (g : ℝ → SmoothRiemannianMetric I M) (c : ℝ) {T : ℝ} (hT : 0 < T) : Prop :=
  ∀ {D : RealTimeInterval}, MetricFamilySmoothOn D g →
    (∀ t ∈ Icc (0 : ℝ) T, c - t ∈ D.regular) →
  ∀ β : Yuan.MovingSourceTrace.CovectorField I M, Pro.MovingMass.CovSmooth β →
    IsCompact (closure {x : M | β x ≠ 0}) →
    ∃ U : ℝ → compactlySupportedSmoothTangentSections (I := I) (M := M),
      (∀ t ∈ Icc (0 : ℝ) T, ∀ x v, (g (c - t)).inner x v ((U t).val x) = β x v) ∧
      (∀ t, tsupport ((U t).val : ∀ x, TangentSpace I x) ⊆ closure {x : M | β x ≠ 0}) ∧
      compactVectorTimeH1Contract q U hT

/-- A compact smooth test of the realized density uses the current volume. -/
def movingCompactPairingContract (q g : SmoothRiemannianMetric I M) : Prop :=
  ∀ {C : ℝ} (hb : MetricUniformEquivalentOn (univ : Set M) q g C)
    (u : TensorL2 1 0 q) (Y : ∀ x : M, TangentSpace I x), compactVectorRealization q u Y →
    ∀ X : compactlySupportedSmoothTangentSections (I := I) (M := M),
    let L := vectorL2MetricEquiv q g hb
    let f := fun x => g.inner x (Y x) (X.val x)
    Integrable f (riemannianVolumeMeasure I M g) ∧
      ⟪L u, L (compactVectorToL2 q X)⟫_ℝ = ∫ x, f x ∂riemannianVolumeMeasure I M g

open private coreOfCompactField from RicciFlow.Analysis.Sobolev.VectorInverseMassTimeTest

/-- Raise the original covector with the current metric, keeping its compact support. -/
theorem moving_sharp_test (q : SmoothRiemannianMetric I M)
    (g : ℝ → SmoothRiemannianMetric I M) (c : ℝ) {T : ℝ} (hT : 0 < T) :
    movingSharpTestContract q g c hT := by
  classical
  intro D hg hreg β hβ hc
  let J := (fun r : ℝ => c - r) ⁻¹' D.regular
  have hJ : IsOpen J := D.regular_isOpen.preimage (continuous_const.sub continuous_id)
  have hTJ : Icc (0 : ℝ) T ⊆ J := fun r hr => hreg r hr
  let Y := fun r x => metricSharp (g (c - r)) x (β x).toLinearMap
  have hY : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E)) ∞
      (fun p : ℝ × M => (⟨p.2, Y p.1 p.2⟩ : TangentBundle I M))
      (J ×ˢ (univ : Set M)) := by
    have ha : ContMDiff (𝓘(ℝ, ℝ).prod I) (𝓘(ℝ, ℝ).prod I) ∞
        (fun p : ℝ × M => (c - p.1, p.2)) :=
      (contMDiff_const.sub contMDiff_fst).prodMk contMDiff_snd
    exact (Pro.MovingMass.sharp_family_contMDiffOn g hg β hβ).comp ha.contMDiffOn
      (fun _ hp => ⟨hp.1, hp.2⟩)
  have hslice (r : ℝ) (hr : r ∈ J) :
      ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ (fun x => (⟨x, Y r x⟩ : TangentBundle I M)) :=
    contMDiffOn_univ.mp (hY.comp (contMDiffOn_const.prodMk contMDiffOn_id)
      (fun x _ => ⟨hr, mem_univ x⟩))
  have hs (r : ℝ) : tsupport (Y r) ⊆ closure {x : M | β x ≠ 0} := by
    apply closure_mono
    intro x hx he
    apply hx
    change metricSharp (g (c - r)) x (β x).toLinearMap = 0
    rw [he, metricSharp_def]
    exact map_zero _
  have hcY (r : ℝ) : HasCompactSupport (Y r) :=
    hc.of_isClosed_subset (isClosed_tsupport _) (hs r)
  let U : ℝ → compactlySupportedSmoothTangentSections (I := I) (M := M) :=
    fun r => if h : r ∈ J then coreOfCompactField (Y r) (hslice r h) (hcY r) else 0
  have hu (r : ℝ) (hr : r ∈ J) (x : M) : (U r).val x = Y r x := by
    dsimp only [U]
    rw [dite_eq_left hr]
    rfl
  have hus (r : ℝ) :
      tsupport ((U r).val : ∀ x, TangentSpace I x) ⊆ closure {x : M | β x ≠ 0} := by
    by_cases hr : r ∈ J
    · dsimp only [U]
      rw [dite_eq_left hr]
      exact hs r
    · apply closure_mono
      intro x hx
      apply False.elim (hx _)
      dsimp only [U]
      rw [dite_eq_right hr]
      rfl
  refine ⟨U, ?_, hus, ?_⟩
  · intro r hr x v
    rw [hu r (hTJ hr)]
    exact inner_metricSharp_right (g (c - r)) x (β x).toLinearMap v
  · apply exists_compactVector_timeH1 q U hJ _ hc (fun r _ => hus r) hT hTJ
    apply hY.congr
    intro p hp
    exact congrArg (fun v => (⟨p.2, v⟩ : TangentBundle I M)) (hu p.1 hp.1 p.2)

omit [I.Boundaryless] in
private lemma moving_multiplier (q g : SmoothRiemannianMetric I M) {C : ℝ}
    (hb : MetricUniformEquivalentOn (univ : Set M) q g C)
    (χ : M → ℝ) (hχ : ContMDiff I 𝓘(ℝ) ∞ χ) (ha : ∀ x, |χ x| ≤ 1)
    (u : TensorL2 1 0 q) :
    vectorL2MetricEquiv q g hb (vectorL2Mul q χ hχ 1 zero_le_one ha u) =
      vectorL2Mul g χ hχ 1 zero_le_one ha (vectorL2MetricEquiv q g hb u) := by
  refine (denseRange_compactTangentTensorL2 q).induction_on u
    (isClosed_eq (by fun_prop) (by fun_prop)) ?_
  intro X
  rw [vectorL2Mul_core, vectorL2MetricEquiv_tangent, vectorL2MetricEquiv_tangent,
    vectorL2Mul_core]

omit [I.Boundaryless] in
/-- The compact test pairing after transport equals its integral in the moving volume. -/
theorem moving_compact_pairing (q g : SmoothRiemannianMetric I M) :
    movingCompactPairingContract q g := by
  intro C hb u Y hr X L f
  let K := tsupport (X.val : ∀ x, TangentSpace I x)
  have hk : IsCompact K := compactlySupportedSmoothTangentSections_support X
  obtain ⟨χ, hχ, hc, _, hunit, hone⟩ :=
    DifferentialGeometry.Topology.exists_contMDiff_cutoff_of_isCompact (I := I)
      hk isOpen_univ (subset_univ _)
  have ha (x : M) : |χ x| ≤ 1 := (abs_of_nonneg (hunit x).1).trans_le (hunit x).2
  have h1 (x : M) (hx : x ∈ K) : χ x = 1 :=
    (eventually_nhdsSet_iff_forall.mp hone x hx).self_of_nhds
  obtain ⟨V, hv, hu⟩ := hr χ hχ hc 1 zero_le_one ha
  have he : (fun x => g.inner x (V.val x) (X.val x)) = f := by
    funext x
    dsimp only [f]
    by_cases hx : x ∈ K
    · rw [hv, h1 x hx, one_smul]
    · have h0 : X.val x = (0 : TangentSpace I x) := image_eq_zero_of_notMem_tsupport hx
      rw [h0, map_zero, map_zero]
  have hx : compactTangentMul χ hχ X = X := by
    ext x
    change χ x • X.val x = X.val x
    by_cases h : x ∈ K
    · rw [h1 x h, one_smul]
    · have h0 : X.val x = (0 : TangentSpace I x) := image_eq_zero_of_notMem_tsupport h
      rw [h0, smul_zero]
  have hm : vectorL2Mul g χ hχ 1 zero_le_one ha (L u) = compactVectorToL2 g V := by
    dsimp only [L]
    rw [← moving_multiplier q g hb χ hχ ha, hu, vectorL2MetricEquiv_tangent]
    rfl
  have hX : L (compactVectorToL2 q X) = compactVectorToL2 g X :=
    vectorL2MetricEquiv_tangent q g hb X
  have hfix : vectorL2Mul g χ hχ 1 zero_le_one ha (compactVectorToL2 g X) =
      compactVectorToL2 g X := by
    exact (vectorL2Mul_core g χ hχ 1 zero_le_one ha X).trans
      (congrArg (compactVectorToL2 g) hx)
  refine ⟨?_, ?_⟩
  · rw [← he]
    exact integrable_vectorCore_mass g (compactlySupportedSmoothTangentSections I M).subtype
      compactlySupportedSmoothTangentSections_support V X
  · have hp := vectorL2Mul_pairing_symm g χ hχ 1 zero_le_one ha (L u) (compactVectorToL2 g X)
    rw [hm, hfix, inner_compactVectorToL2, he] at hp
    rw [hX]
    exact hp.symm

end DifferentialGeometry.Analysis.Parabolic.TensorSpectral
end
