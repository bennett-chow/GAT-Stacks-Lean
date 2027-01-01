/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Sobolev.OpenDomainCompletion
import RicciFlow.Analysis.Sobolev.ScalarRelativeSeparatedDomain

/-!
# Supported geometric scalars in the native open H¹ completion

The supported ambient relative-domain producer transports through the canonical open
completion equivalence. Actual scalar restriction, compact-test extension, whole-sequence
convergence and coefficient-one ambient energy are retained without boundary traces.
-/

noncomputable section

open Bundle Manifold MeasureTheory Set Filter
open scoped Manifold ContDiff Topology ENNReal NNReal

namespace DifferentialGeometry.Analysis.Sobolev.IntrinsicLp

open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Riemannian

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance (U : TopologicalSpace.Opens M) : MeasurableSpace U := borel U
private local instance (U : TopologicalSpace.Opens M) : BorelSpace U := ⟨rfl⟩

private theorem memLp_restrictOpen (g : SmoothRiemannianMetric I M)
    (U : TopologicalSpace.Opens M) {u : M → ℝ}
    (hu : MemLp u 2 (riemannianVolumeMeasure I M g)) :
    let : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
      (Geometry.isSigmaCompact_of_isOpen I U.isOpen)
    MemLp (fun x : U => u x) 2 (riemannianVolumeMeasure I U (g.restrictOpen U)) := by
  let : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
    (Geometry.isSigmaCompact_of_isOpen I U.isOpen)
  have he : MeasurableEmbedding (Subtype.val : U → M) :=
    U.isOpenEmbedding'.measurableEmbedding
  apply he.memLp_map_measure_iff.mp
  rw [map_riemannianVolumeMeasure_restrictOpen g U]
  exact hu.restrict U

omit [T2Space M] [SigmaCompactSpace M] in
private theorem extend_restrict_eq (U : TopologicalSpace.Opens M) {u : M → ℝ}
    (hu : tsupport u ⊆ (U : Set M)) :
    (Subtype.val : U → M).extend (fun x : U => u x) 0 = u := by
  funext x
  by_cases hx : x ∈ U
  · exact Subtype.val_injective.extend_apply (fun x : U => u x) 0 ⟨x, hx⟩
  · have hn : x ∉ Set.range (Subtype.val : U → M) := by simpa using hx
    rw [Function.extend_apply' _ _ _ hn]
    exact (image_eq_zero_of_notMem_tsupport (fun h => hx (hu h))).symm

/-- Supported bounded intrinsic Lipschitz scalars have their canonical native open H¹
realization, with whole compact-test approximation and the inherited exact ambient energy. -/
theorem intrinsic_lipschitz_exists_openH1_of_cutoffs_of_separation
    (g : SmoothRiemannianMetric I M)
    [IsFiniteMeasure (riemannianVolumeMeasure I M g)]
    {u : M → ℝ} {L B : ℝ≥0}
    (hLip : ∀ x y, edist (u x) (u y) ≤
      (L : ℝ≥0∞) * riemannianEDistOf (I := I) g x y)
    (hB : ∀ x, ‖u x‖₊ ≤ B)
    (χ : ℕ → M → ℝ)
    (hχ : ∀ k, ContMDiff I 𝓘(ℝ) ∞ (χ k))
    (hχc : ∀ k, HasCompactSupport (χ k))
    (hχb : ∀ k x, χ k x ∈ Icc (0 : ℝ) 1)
    (hχlim : ∀ x, Tendsto (fun k => χ k x) atTop (𝓝 1))
    (hχenergy : Tendsto (fun k => ∫ x, g.inner x (gradFun g (χ k) x)
      (gradFun g (χ k) x) ∂riemannianVolumeMeasure I M g) atTop (𝓝 0))
    (U : TopologicalSpace.Opens M) (ε : ℝ≥0) (hε : 0 < ε)
    (hsep : ∀ x ∈ Function.support u, ∀ y ∉ U,
      (ε : ℝ≥0∞) ≤ riemannianEDistOf g x y) :
    let : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
      (Geometry.isSigmaCompact_of_isOpen I U.isOpen)
    HasWeakRiemannianGradLp g u (fun x => gradFun g u x) ∧
    ∃ hu : MemLp u 2 (riemannianVolumeMeasure I M g),
    ∃ huU : MemLp (fun x : U => u x) 2
        (riemannianVolumeMeasure I U (g.restrictOpen U)),
      MemLp (fun x => Real.sqrt (g.inner x (gradFun g u x) (gradFun g u x)))
        2 (riemannianVolumeMeasure I M g) ∧
      (∀ᵐ x ∂riemannianVolumeMeasure I M g,
        Real.sqrt (g.inner x (gradFun g u x) (gradFun g u x)) ≤ (L : ℝ)) ∧
      ∃ (v : ℕ → M → ℝ)
        (hv : ∀ k, ContMDiff I 𝓘(ℝ) ∞ (v k) ∧ HasCompactSupport (v k) ∧
          tsupport (v k) ⊆ (U : Set M)),
        Tendsto (fun k => eLpNorm (fun x => v k x - u x) 2
          (riemannianVolumeMeasure I M g)) atTop (𝓝 0) ∧
        Tendsto (fun k => eLpNorm (fun x => Real.sqrt
          (g.inner x (gradFun g (v k) x - gradFun g u x)
            (gradFun g (v k) x - gradFun g u x))) 2
          (riemannianVolumeMeasure I M g)) atTop (𝓝 0) ∧
        let S : ℕ → SmoothCcTensorH1 g 0 0 := fun k =>
          ⟨SmoothCcTensor.ofScalar g (v k) (hv k).1 (hv k).2.1⟩
        let hr := fun k => restrict_compactTest U (v k) (hv k).1 (hv k).2.1 (hv k).2.2
        let R : ℕ → SmoothCcTensorH1 (g.restrictOpen U) 0 0 := fun k =>
          ⟨SmoothCcTensor.ofScalar (g.restrictOpen U) (fun x : U => v k x)
            (hr k).1 (hr k).2.1⟩
        ∃ (a : TensorH1Compl g 0 0) (ha : a ∈ scalarRelativeFormDomain g (U : Set M))
          (b : TensorH1Compl (g.restrictOpen U) 0 0),
          Tendsto (fun k => smoothToTensorH1Compl g 0 0 (S k)) atTop (𝓝 a) ∧
          scalarH1ToL2 g a = hu.toLp u ∧
          Integrable (fun x => g.inner x (gradFun g u x) (gradFun g u x))
            (riemannianVolumeMeasure I M g) ∧
          ‖a‖ ^ 2 = ‖hu.toLp u‖ ^ 2 +
            ∫ x, g.inner x (gradFun g u x) (gradFun g u x)
              ∂riemannianVolumeMeasure I M g ∧
          (∀ c : TensorH1Compl g 0 0, scalarH1ToL2 g c = hu.toLp u → c = a) ∧
          b = (scalarOpenH1Equiv g U).symm ⟨a, ha⟩ ∧
          scalarOpenH1Isometry g U b = a ∧
          scalarH1ToL2 (g.restrictOpen U) b = huU.toLp (fun x : U => u x) ∧
          scalarOpenL2Isometry g U (huU.toLp (fun x : U => u x)) = hu.toLp u ∧
          (∀ k, (Subtype.val : U → M).extend (fun x : U => v k x) 0 = v k) ∧
          (∀ k, scalarOpenH1Isometry g U
              (smoothToTensorH1Compl (g.restrictOpen U) 0 0 (R k)) =
            smoothToTensorH1Compl g 0 0 (S k)) ∧
          Tendsto (fun k => smoothToTensorH1Compl (g.restrictOpen U) 0 0 (R k))
            atTop (𝓝 b) ∧
          Tendsto (fun k => scalarH1ToL2 (g.restrictOpen U)
            (smoothToTensorH1Compl (g.restrictOpen U) 0 0 (R k)))
            atTop (𝓝 (huU.toLp (fun x : U => u x))) ∧
          ‖b‖ = ‖a‖ ∧
          ‖b‖ ^ 2 = ‖huU.toLp (fun x : U => u x)‖ ^ 2 +
            ∫ x, g.inner x (gradFun g u x) (gradFun g u x)
              ∂riemannianVolumeMeasure I M g ∧
          ∀ c : TensorH1Compl (g.restrictOpen U) 0 0,
            scalarH1ToL2 (g.restrictOpen U) c = huU.toLp (fun x : U => u x) → c = b := by
  let : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
    (Geometry.isSigmaCompact_of_isOpen I U.isOpen)
  obtain ⟨hweak, hu, hg, hbound, v, hv, hvl, hvgrad, a, ha, hSa, hPa,
    hint, henergy, huniq⟩ :=
    intrinsic_lipschitz_exists_scalarRelativeFormDomain_of_cutoffs_of_separation
      g hLip hB χ hχ hχc hχb hχlim hχenergy U U.isOpen ε hε hsep
  let huU := memLp_restrictOpen g U hu
  have huD : tsupport u ⊆ (U : Set M) :=
    tsupport_subset_of_riemannianEDistOf_separated g hε hsep
  have hZ : scalarOpenL2Isometry g U (huU.toLp (fun x : U => u x)) = hu.toLp u := by
    apply Lp.ext
    have hz := scalarOpenL2Isometry_coe_of_ae g U
      (huU.toLp (fun x : U => u x)) (fun x : U => u x) huU.coeFn_toLp
    rw [extend_restrict_eq U huD] at hz
    exact hz.trans hu.coeFn_toLp.symm
  let S : ℕ → SmoothCcTensorH1 g 0 0 := fun k =>
    ⟨SmoothCcTensor.ofScalar g (v k) (hv k).1 (hv k).2.1⟩
  let hr := fun k => restrict_compactTest U (v k) (hv k).1 (hv k).2.1 (hv k).2.2
  let R : ℕ → SmoothCcTensorH1 (g.restrictOpen U) 0 0 := fun k =>
    ⟨SmoothCcTensor.ofScalar (g.restrictOpen U) (fun x : U => v k x)
      (hr k).1 (hr k).2.1⟩
  let b := (scalarOpenH1Equiv g U).symm ⟨a, ha⟩
  have hTb : scalarOpenH1Isometry g U b = a :=
    congrArg Subtype.val ((scalarOpenH1Equiv g U).apply_symm_apply ⟨a, ha⟩)
  have hPb : scalarH1ToL2 (g.restrictOpen U) b = huU.toLp (fun x : U => u x) := by
    apply (scalarOpenL2Isometry g U).injective
    calc
      _ = scalarH1ToL2 g (scalarOpenH1Isometry g U b) :=
        (scalarOpenH1Isometry_scalar g U b).symm
      _ = hu.toLp u := by rw [hTb, hPa]
      _ = _ := hZ.symm
  have hRmap : ∀ k, scalarOpenH1Isometry g U
      (smoothToTensorH1Compl (g.restrictOpen U) 0 0 (R k)) =
      smoothToTensorH1Compl g 0 0 (S k) := by
    intro k
    have h := scalarOpenH1Isometry_ofScalar g U (fun x : U => v k x)
      (hr k).1 (hr k).2.1
    simpa only [(hr k).2.2.2] using h
  have hRb : Tendsto (fun k => smoothToTensorH1Compl (g.restrictOpen U) 0 0 (R k))
      atTop (𝓝 b) := by
    apply (scalarOpenH1Isometry g U).isometry.tendsto_nhds_iff.mpr
    simpa only [Function.comp_def, hRmap, hTb] using hSa
  have hLb : Tendsto (fun k => scalarH1ToL2 (g.restrictOpen U)
      (smoothToTensorH1Compl (g.restrictOpen U) 0 0 (R k)))
      atTop (𝓝 (huU.toLp (fun x : U => u x))) := by
    simpa only [Function.comp_def, hPb] using
      (scalarH1ToL2 (g.restrictOpen U)).continuous.continuousAt.tendsto.comp hRb
  have hn : ‖b‖ = ‖a‖ := by
    rw [← hTb]
    exact ((scalarOpenH1Isometry g U).norm_map b).symm
  have hnL : ‖huU.toLp (fun x : U => u x)‖ = ‖hu.toLp u‖ := by
    rw [← hZ, (scalarOpenL2Isometry g U).norm_map]
  refine ⟨hweak, hu, huU, hg, hbound, v, hv, hvl, hvgrad, a, ha, b,
    hSa, hPa, hint, henergy, huniq, rfl, hTb, hPb, hZ,
    (fun k => (hr k).2.2.2), hRmap, hRb, hLb, hn, ?_, ?_⟩
  · simpa only [hn, hnL] using henergy
  · intro c hc
    apply (scalarOpenH1Isometry g U).injective
    rw [hTb]
    apply huniq
    calc
      scalarH1ToL2 g (scalarOpenH1Isometry g U c) =
          scalarOpenL2Isometry g U (scalarH1ToL2 (g.restrictOpen U) c) :=
        scalarOpenH1Isometry_scalar g U c
      _ = hu.toLp u := by rw [hc, hZ]

end DifferentialGeometry.Analysis.Sobolev.IntrinsicLp
