/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Sobolev.ScalarWeakLaplacianOperator
import RicciFlow.Analysis.Sobolev.ScalarRelativeWeakLaplacian
import RicciFlow.Analysis.Sobolev.ScalarRelativeResolvent

/-!
# Intrinsic open scalar operators and relative resolvents

The existing intrinsic positive operator corresponds to the original relative
weak equation under actual zero extension. No global ambient boundary equation
or ambient resolvent injectivity is asserted.
-/

noncomputable section
open Bundle Manifold Set MeasureTheory Filter DifferentialGeometry
open scoped Manifold ContDiff Topology ENNReal InnerProductSpace RealInnerProductSpace

namespace DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Integral.L2

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance (U : TopologicalSpace.Opens M) : MeasurableSpace U := borel U
private local instance (U : TopologicalSpace.Opens M) : BorelSpace U := ⟨rfl⟩

private abbrev openSigma (U : TopologicalSpace.Opens M) : SigmaCompactSpace U :=
  isSigmaCompact_iff_sigmaCompactSpace.mp (Geometry.isSigmaCompact_of_isOpen I U.isOpen)

variable (g : SmoothRiemannianMetric I M) (U : TopologicalSpace.Opens M)

/-- The actual relative H¹ equivalence intertwines the physical scalar realizations. -/
theorem scalarOpenH1Equiv_scalar :
    letI : SigmaCompactSpace U := openSigma (I := I) U
    ∀ a : TensorH1Compl (g.restrictOpen U) 0 0,
      scalarH1ToL2 g (scalarOpenH1Equiv g U a) =
        scalarOpenL2Isometry g U (scalarH1ToL2 (g.restrictOpen U) a) := by
  let : SigmaCompactSpace U := openSigma (I := I) U
  intro a
  rw [scalarOpenH1Equiv_coe]
  exact scalarOpenH1Isometry_scalar g U a

/-- Every relative native scalar realization is the actual zero extension of its preimage. -/
theorem scalarOpenH1Equiv_symm_scalar :
    letI : SigmaCompactSpace U := openSigma (I := I) U
    ∀ a : scalarRelativeFormDomain g (U : Set M),
      scalarH1ToL2 g a = scalarOpenL2Isometry g U
        (scalarH1ToL2 (g.restrictOpen U) ((scalarOpenH1Equiv g U).symm a)) := by
  let : SigmaCompactSpace U := openSigma (I := I) U
  intro a
  simpa only [(scalarOpenH1Equiv g U).apply_symm_apply] using
    scalarOpenH1Equiv_scalar g U ((scalarOpenH1Equiv g U).symm a)

/-- The actual scalar zero-extension range equals the original closed relative L² image. -/
theorem scalarOpenL2Isometry_range_relative :
    (scalarOpenL2Isometry g U).toLinearMap.range = scalarRelativeL2Domain g (U : Set M) := by
  let : SigmaCompactSpace U := openSigma (I := I) U
  apply le_antisymm
  · rintro w ⟨f, rfl⟩
    refine (scalarH1ToL2_denseRange (g.restrictOpen U)).induction_on f
      ((Submodule.isClosed_topologicalClosure _).preimage
        (scalarOpenL2Isometry g U).continuous) ?_
    intro a
    change scalarOpenL2Isometry g U (scalarH1ToL2 (g.restrictOpen U) a) ∈
      scalarRelativeL2Domain g (U : Set M)
    rw [← scalarOpenH1Equiv_scalar g U a]
    exact Submodule.le_topologicalClosure _ ⟨scalarOpenH1Equiv g U a, rfl⟩
  · apply Submodule.topologicalClosure_minimal
      ((scalarH1ToL2 g).comp (scalarRelativeFormDomain g (U : Set M)).subtypeL).range
      ?_ (scalarOpenL2Isometry g U).isometry.isClosedEmbedding.isClosed_range
    rintro w ⟨a, rfl⟩
    exact ⟨scalarH1ToL2 (g.restrictOpen U) ((scalarOpenH1Equiv g U).symm a),
      (scalarOpenH1Equiv_symm_scalar g U a).symm⟩

/-- The intrinsic positive operator graph is exactly the original relative weak equation. -/
theorem mem_scalarOpenWeakLaplacianOperator_graph_iff_relative :
    letI : SigmaCompactSpace U := openSigma (I := I) U
    ∀ w v : Lp ℝ 2 (riemannianVolumeMeasure I U (g.restrictOpen U)),
      (w, v) ∈ (scalarWeakLaplacianOperator (g.restrictOpen U)).graph ↔
        ∃ a : scalarRelativeFormDomain g (U : Set M),
          scalarH1ToL2 g a = scalarOpenL2Isometry g U w ∧
            HasScalarRelativeWeakLaplacian g U a (-v) := by
  let : SigmaCompactSpace U := openSigma (I := I) U
  intro w v
  rw [mem_scalarWeakLaplacianOperator_graph_iff]
  constructor
  · rintro ⟨a, ha, hf⟩
    refine ⟨scalarOpenH1Equiv g U a, ?_, ?_⟩
    · rw [scalarOpenH1Equiv_scalar, ha]
    · rw [hasScalarRelativeWeakLaplacian_iff_open, (scalarOpenH1Equiv g U).symm_apply_apply]
      exact hf
  · rintro ⟨a, ha, hf⟩
    refine ⟨(scalarOpenH1Equiv g U).symm a, ?_,
      (hasScalarRelativeWeakLaplacian_iff_open g U a (-v)).mp hf⟩
    apply (scalarOpenL2Isometry g U).injective
    rw [← scalarOpenH1Equiv_symm_scalar, ha]

/-- The intrinsic operator domain has precisely the original relative native preimages. -/
theorem mem_scalarOpenWeakLaplacianOperator_domain_iff_relative :
    letI : SigmaCompactSpace U := openSigma (I := I) U
    ∀ w : Lp ℝ 2 (riemannianVolumeMeasure I U (g.restrictOpen U)),
      w ∈ (scalarWeakLaplacianOperator (g.restrictOpen U)).domain ↔
        ∃ a : scalarRelativeFormDomain g (U : Set M),
          scalarH1ToL2 g a = scalarOpenL2Isometry g U w ∧
            ∃ f : Lp ℝ 2 (riemannianVolumeMeasure I U (g.restrictOpen U)),
              HasScalarRelativeWeakLaplacian g U a f := by
  let : SigmaCompactSpace U := openSigma (I := I) U
  intro w
  constructor
  · intro hw
    obtain ⟨a, ha, hf⟩ := (mem_scalarOpenWeakLaplacianOperator_graph_iff_relative g U w
      (scalarWeakLaplacianOperator (g.restrictOpen U) ⟨w, hw⟩)).mp
        ((scalarWeakLaplacianOperator (g.restrictOpen U)).mem_graph ⟨w, hw⟩)
    exact ⟨a, ha, _, hf⟩
  · rintro ⟨a, ha, f, hf⟩
    apply LinearPMap.mem_domain_of_mem_graph (y := -f)
    apply (mem_scalarOpenWeakLaplacianOperator_graph_iff_relative g U w (-f)).mpr
    exact ⟨a, ha, by simpa only [neg_neg] using hf⟩

/-- The original relative equation holds with the negative intrinsic operator value. -/
theorem hasScalarRelativeWeakLaplacian_neg_openOperator :
    letI : SigmaCompactSpace U := openSigma (I := I) U
    ∀ (w : (scalarWeakLaplacianOperator (g.restrictOpen U)).domain)
      (a : scalarRelativeFormDomain g (U : Set M)),
      scalarH1ToL2 g a = scalarOpenL2Isometry g U w →
      HasScalarRelativeWeakLaplacian g U a
        (-(scalarWeakLaplacianOperator (g.restrictOpen U) w)) := by
  let : SigmaCompactSpace U := openSigma (I := I) U
  intro w a ha
  rw [hasScalarRelativeWeakLaplacian_iff_open]
  apply hasScalarWeakLaplacian_neg_operator_apply
  apply (scalarOpenL2Isometry g U).injective
  rw [← scalarOpenH1Equiv_symm_scalar, ha]

/-- The original relative native energy is the intrinsic positive operator pairing. -/
theorem scalarOpenWeakLaplacianOperator_energy :
    letI : SigmaCompactSpace U := openSigma (I := I) U
    ∀ (w : (scalarWeakLaplacianOperator (g.restrictOpen U)).domain)
      (a b : scalarRelativeFormDomain g (U : Set M)),
      scalarH1ToL2 g a = scalarOpenL2Isometry g U w →
      scalarMinimalEnergy g a b = ⟪scalarWeakLaplacianOperator (g.restrictOpen U) w,
        scalarH1ToL2 (g.restrictOpen U) ((scalarOpenH1Equiv g U).symm b)⟫_ℝ := by
  let : SigmaCompactSpace U := openSigma (I := I) U
  intro w a b ha
  simpa only [inner_neg_left, neg_neg] using
    hasScalarRelativeWeakLaplacian_neg_openOperator g U w a ha b

/-- Relative physical Green identity retains both actual integrability conditions. -/
theorem scalarOpenWeakLaplacianOperator_green :
    letI : SigmaCompactSpace U := openSigma (I := I) U
    ∀ (w : (scalarWeakLaplacianOperator (g.restrictOpen U)).domain)
      (a b : scalarRelativeFormDomain g (U : Set M)),
      scalarH1ToL2 g a = scalarOpenL2Isometry g U w →
      Integrable (fun x => g.inner x (scalarGlobalGradient g a x) (scalarGlobalGradient g b x))
        (riemannianVolumeMeasure I M g) ∧
      Integrable (fun x => scalarWeakLaplacianOperator (g.restrictOpen U) w x *
        scalarH1ToL2 (g.restrictOpen U) ((scalarOpenH1Equiv g U).symm b) x)
        (riemannianVolumeMeasure I U (g.restrictOpen U)) ∧
      (∫ x, g.inner x (scalarGlobalGradient g a x) (scalarGlobalGradient g b x)
        ∂riemannianVolumeMeasure I M g) =
      ∫ x, scalarWeakLaplacianOperator (g.restrictOpen U) w x *
        scalarH1ToL2 (g.restrictOpen U) ((scalarOpenH1Equiv g U).symm b) x
        ∂riemannianVolumeMeasure I U (g.restrictOpen U) := by
  let : SigmaCompactSpace U := openSigma (I := I) U
  intro w a b ha
  refine ⟨(scalarMinimalEnergy_eq_integral_globalGradient g a b).1,
    (Lp.memLp _).integrable_mul (Lp.memLp _), ?_⟩
  rw [← (scalarMinimalEnergy_eq_integral_globalGradient g a b).2,
    scalarOpenWeakLaplacianOperator_energy g U w a b ha, L2.inner_def]
  apply integral_congr_ae
  filter_upwards with x
  exact real_inner_comm _ _

/-- The named relative H¹ solution is the canonical extension of the named intrinsic solution. -/
theorem scalarRelativeVariationalSolution_open :
    letI : SigmaCompactSpace U := openSigma (I := I) U
    ∀ (r : ℝ) (hr : 0 < r) (f : Lp ℝ 2 (riemannianVolumeMeasure I U (g.restrictOpen U))),
      scalarRelativeVariationalSolution g (U : Set M) r hr (scalarOpenL2Isometry g U f) =
        scalarOpenH1Equiv g U (scalarVariationalSolution (g.restrictOpen U) r hr f) := by
  let : SigmaCompactSpace U := openSigma (I := I) U
  intro r hr f
  symm
  apply (scalarRelativeVariationalSolution_eq_iff g (U : Set M) r hr _ _).mpr
  intro b
  obtain ⟨c, rfl⟩ := (scalarOpenH1Equiv g U).surjective b
  have he : scalarMinimalEnergy g
      (scalarOpenH1Equiv g U (scalarVariationalSolution (g.restrictOpen U) r hr f))
      (scalarOpenH1Equiv g U c) =
      scalarMinimalEnergy (g.restrictOpen U)
        (scalarVariationalSolution (g.restrictOpen U) r hr f) c :=
    scalarOpenH1Isometry_energy g U _ c
  rw [he, scalarOpenH1Equiv_scalar, scalarOpenH1Equiv_scalar,
    (scalarOpenL2Isometry g U).inner_map_map, (scalarOpenL2Isometry g U).inner_map_map]
  exact scalarVariationalSolution_spec (g.restrictOpen U) r hr f c

/-- The actual relative and intrinsic scalar resolvents commute with zero extension. -/
theorem scalarRelativeResolvent_open :
    letI : SigmaCompactSpace U := openSigma (I := I) U
    ∀ (r : ℝ) (hr : 0 < r) (f : Lp ℝ 2 (riemannianVolumeMeasure I U (g.restrictOpen U))),
      scalarRelativeResolvent g (U : Set M) r hr (scalarOpenL2Isometry g U f) =
        scalarOpenL2Isometry g U (scalarResolvent (g.restrictOpen U) r hr f) := by
  let : SigmaCompactSpace U := openSigma (I := I) U
  intro r hr f
  change scalarH1ToL2 g
    (scalarRelativeVariationalSolution g (U : Set M) r hr (scalarOpenL2Isometry g U f)) = _
  rw [scalarRelativeVariationalSolution_open, scalarOpenH1Equiv_scalar]
  rfl

/-- The faithful original closed-image resolvent has the same intrinsic realization. -/
theorem scalarRelativeImageResolvent_open :
    letI : SigmaCompactSpace U := openSigma (I := I) U
    ∀ (r : ℝ) (hr : 0 < r) (f : Lp ℝ 2 (riemannianVolumeMeasure I U (g.restrictOpen U)))
      (hf : scalarOpenL2Isometry g U f ∈ scalarRelativeL2Domain g (U : Set M)),
      (scalarRelativeImageResolvent g (U : Set M) r hr ⟨scalarOpenL2Isometry g U f, hf⟩ :
        Lp ℝ 2 (riemannianVolumeMeasure I M g)) =
        scalarOpenL2Isometry g U (scalarResolvent (g.restrictOpen U) r hr f) := by
  let : SigmaCompactSpace U := openSigma (I := I) U
  intro r hr f hf
  exact scalarRelativeResolvent_open g U r hr f

/-- The native operator left inverse is preserved by the actual relative resolvent. -/
theorem scalarRelativeResolvent_openOperator_inverse :
    letI : SigmaCompactSpace U := openSigma (I := I) U
    ∀ (r : ℝ) (hr : 0 < r) (w : (scalarWeakLaplacianOperator (g.restrictOpen U)).domain),
      scalarRelativeResolvent g (U : Set M) r hr (scalarOpenL2Isometry g U
        (scalarWeakLaplacianOperator (g.restrictOpen U) w + r •
          (w : Lp ℝ 2 (riemannianVolumeMeasure I U (g.restrictOpen U))))) =
        scalarOpenL2Isometry g U w := by
  let : SigmaCompactSpace U := openSigma (I := I) U
  intro r hr w
  rw [scalarRelativeResolvent_open, scalarResolvent_operator_inverse]

/-- The named relative H¹ producer recovers the actual native preimage of an operator input. -/
theorem scalarRelativeVariationalSolution_openOperator :
    letI : SigmaCompactSpace U := openSigma (I := I) U
    ∀ (r : ℝ) (hr : 0 < r) (w : (scalarWeakLaplacianOperator (g.restrictOpen U)).domain)
      (a : TensorH1Compl (g.restrictOpen U) 0 0),
      scalarH1ToL2 (g.restrictOpen U) a =
        (w : Lp ℝ 2 (riemannianVolumeMeasure I U (g.restrictOpen U))) →
      scalarRelativeVariationalSolution g (U : Set M) r hr (scalarOpenL2Isometry g U
        (scalarWeakLaplacianOperator (g.restrictOpen U) w + r •
          (w : Lp ℝ 2 (riemannianVolumeMeasure I U (g.restrictOpen U))))) =
        scalarOpenH1Equiv g U a := by
  let : SigmaCompactSpace U := openSigma (I := I) U
  intro r hr w a ha
  rw [scalarRelativeVariationalSolution_open, scalarVariationalSolution_operator _ r hr w a ha]

end DifferentialGeometry.Analysis.Parabolic.TensorSpectral
