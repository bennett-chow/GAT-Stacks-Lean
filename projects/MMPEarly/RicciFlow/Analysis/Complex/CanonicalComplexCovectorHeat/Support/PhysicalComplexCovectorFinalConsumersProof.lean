/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow
-/
import RicciFlow.Analysis.Complex.CanonicalComplexCovectorHeat.Support.PhysicalComplexCovectorFinalOriginal
import RicciFlow.Analysis.Complex.CanonicalComplexCovectorHeat.Support.PhysicalComplexCovectorFinalConsumerStatement
import RicciFlow.Analysis.Complex.CanonicalComplexCovectorHeat.Support.CanonicalMinimalHodgeJConsumersProof

/-! The complete six genuine model family on the one public physical quotient and graph. -/
noncomputable section
open Bundle Filter Manifold MeasureTheory Set DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Riemannian.Forms
open DifferentialGeometry.Geometry.Riemannian.Forms.Minimal
open scoped Manifold ContDiff Topology InnerProductSpace RealInnerProductSpace
namespace DifferentialGeometry.ComplexDifferential.PhysicalComplexCovectorModels
open PhysicalComplexCovectorOriginal PhysicalComplexCovectorProof
attribute [local instance] normedAddCommGroupTangentSpace normedSpaceTangentSpace
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
  [T2Space M] [SigmaCompactSpace M]
/-- The real manifold structure inherited from the original complex atlas. -/
local instance modelRealManifold : IsManifold 𝓘(ℝ, E) ∞ M := ComplexManifold.realIsManifold
variable (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (hg : CanonicalCovectorJOriginal.IsKahler g)
  [NormedAddCommGroup (PhysicalL2 g)] [InnerProductSpace ℂ (PhysicalL2 g)]
  (F : PhysicalMap g) (B : CoreMaps g)
  (C : CanonicalMinimalHodgeJOriginal.Core (E := E) (M := M) →ₗ[ℝ]
    CanonicalMinimalHodgeJOriginal.Core (E := E) (M := M))
  (H : graphDomain B ≃ₗᵢ[ℝ] graphDomain B)
  [InnerProductSpace ℂ (complexGraphDomain B)]
  (K : graphDomain B ≃L[ℝ] complexGraphDomain B)
  (P : complexGraphDomain B →L[ℂ] PhysicalL2 g)

/-- The complex energy of a physical compact core is exactly twice its real integral. -/
theorem core_energy_factor
    (hD : CanonicalMinimalHodgeJOriginal.PhysicalData B)
    (hA : CanonicalMinimalHodgeJOriginal.ActionContract g hg B C H)
    (hG : GraphLaws g F B C H K P)
    (a : CanonicalMinimalHodgeJOriginal.Core (E := E) (M := M)) :
    complexGraphEnergy B (K (coreInclusion B a)) (K (coreInclusion B a)) =
      2 * (coreEnergy g a.val a.val : ℂ) := by
  have he := hG.2.2.2.2.2.2.2.1 (coreInclusion B a) (coreInclusion B a)
  let D := graphInputs g hg B C H hD hA
  have hs := D.self (coreInclusion B a)
  have hc := D.core_energy a a
  exact he.trans (congrArg (fun z : ℂ => 2 * z) (hs.trans (congrArg Complex.ofReal hc)))

omit [NormedAddCommGroup (PhysicalL2 g)] [InnerProductSpace ℂ (PhysicalL2 g)]
  [InnerProductSpace ℂ (complexGraphDomain B)] in
/-- Positivity of physical derivative energy forces nonzero actual mass. -/
theorem core_mass_ne_zero (hD : CanonicalMinimalHodgeJOriginal.PhysicalData B)
    (a : CanonicalMinimalHodgeJOriginal.Core (E := E) (M := M))
    (he : 0 < coreEnergy g a.val a.val) : oneL2 B a ≠ 0 := by
  intro hz
  have hu : coreInclusion B a = 0 := by
    apply hD.2.2.1.2.2.1
    change oneL2 B a = 0
    exact hz
  have hc := hD.2.2.1.2.2.2.2.2.2.2.2.2.2.1 a a
  rw [hu] at hc
  have hzero : energy B (0 : graphDomain B) 0 = 0 := by
    exact (energy B (0 : graphDomain B)).map_zero
  exact he.ne' (hc.symm.trans hzero)

/-- Extract the actual paired compact core from the full graph laws. -/
theorem core_pair_witness (hG : GraphLaws g F B C H K P)
    (a : CanonicalMinimalHodgeJOriginal.Core (E := E) (M := M)) :
    ∃ b : ComplexCore (E := E) (M := M), b.val = (a, -(C a)) ∧
      K (coreInclusion B a) = complexCoreInclusion B b :=
  hG.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 a

/-- Extract the actual raw representative of a compact complex pair. -/
theorem core_raw_witness (hG : GraphLaws g F B C H K P)
    (b : ComplexCore (E := E) (M := M)) :
    ∃ q : RawL2 g, (∀ x, q.section x = complexCoreSection b x) ∧
      P (complexCoreInclusion B b) = rawClass g q := by
  obtain ⟨q, hq, hclass, _⟩ := hG.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 b
  exact ⟨q, hq, hclass⟩

/-- The graph mass of a paired compact core is its SAME native physical realization. -/
theorem core_mass_witness (hG : GraphLaws g F B C H K P)
    (a : CanonicalMinimalHodgeJOriginal.Core (E := E) (M := M)) :
    P (K (coreInclusion B a)) = F (oneL2 B a) :=
  hG.2.2.2.2.2.2.2.2.2.2.2.1 (coreInclusion B a)

/-- The actual compact pair carries the actual lifted raw representative and SAME mass map. -/
theorem core_complex_witness
    (hG : GraphLaws g F B C H K P)
    (a : CanonicalMinimalHodgeJOriginal.Core (E := E) (M := M)) :
    ∃ (b : ComplexCore (E := E) (M := M)) (q : RawL2 g),
      b.val = (a, -(C a)) ∧
      (∀ x, q.section x = complexCoreSection b x) ∧
      (∀ x, q.section x = liftReal x (asCovector a.val x)) ∧
      K (coreInclusion B a) = complexCoreInclusion B b ∧
      P (K (coreInclusion B a)) = F (oneL2 B a) ∧
      F (oneL2 B a) = rawClass g q := by
  obtain ⟨b, hb, hk⟩ := core_pair_witness g F B C H K P hG a
  obtain ⟨q, hq, hclass⟩ := core_raw_witness g F B C H K P hG b
  have hp := core_mass_witness g F B C H K P hG a
  refine ⟨b, q, hb, hq, ?_, hk, hp, ?_⟩
  · intro x
    exact (hq x).trans ((complexCoreSection_lift b x).trans (by rw [hb]))
  · exact hp.symm.trans ((congrArg P hk).trans hclass)
end DifferentialGeometry.ComplexDifferential.PhysicalComplexCovectorModels

end


noncomputable section
open Bundle Filter Manifold MeasureTheory Set DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Riemannian.Forms
open DifferentialGeometry.Geometry.Riemannian.Forms.Minimal
open scoped Manifold ContDiff Topology InnerProductSpace
namespace DifferentialGeometry.ComplexDifferential.PhysicalComplexCovectorModels
open PhysicalComplexCovectorOriginal PhysicalComplexCovectorProof
attribute [local instance] normedAddCommGroupTangentSpace normedSpaceTangentSpace
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
  [T2Space M] [SigmaCompactSpace M]
/-- The real manifold structure inherited from the original complex atlas. -/
local instance modelDataRealManifold : IsManifold 𝓘(ℝ, E) ∞ M :=
  ComplexManifold.realIsManifold

/-- The full actual realization and one actual graph, with all laws kept together. -/
def ModelRealization (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (hg : CanonicalCovectorJOriginal.IsKahler g) : Prop :=
  ∃ qN : NormedAddCommGroup (PhysicalL2 g),
  letI := qN
  ∃ qI : InnerProductSpace ℂ (PhysicalL2 g),
  letI := qI
  ∃ (A : CanonicalCovectorJOriginal.RawL2 g → RawL2 g)
    (R : RawL2 g → CanonicalCovectorJOriginal.RawL2 g)
    (Q : CanonicalCovectorJOriginal.PhysicalL2 g ≃ PhysicalL2 g) (F : PhysicalMap g),
    withGraphWitnesses g fun B C H gI =>
      letI := gI
      fun K P => withGraphLaws g hg A R Q F B C H K P True

/-- Produce the same full graph data once before any concrete model specialization. -/
theorem modelRealization (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (hg : CanonicalCovectorJOriginal.IsKahler g) : ModelRealization g hg := by
  obtain ⟨hFiber, qN, qI, A, R, Q, F, hR⟩ := nativeContract g hg
  let := qN
  let := qI
  obtain ⟨B, C, H, hD, hA⟩ := hR.2.2.2
  obtain ⟨gI, K, P, hG⟩ := hR.2.2.1 B C H hD hA
  let := gI
  exact ⟨qN, qI, A, R, Q, F, B, C, H, gI, K, P,
    hFiber, hR, hD, hA, hG, trivial⟩

/-- Positive derivative energy gives nonzero class mass with the actual factor two. -/
theorem positive_class_mass (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (hg : CanonicalCovectorJOriginal.IsKahler g)
    [NormedAddCommGroup (PhysicalL2 g)] [InnerProductSpace ℂ (PhysicalL2 g)]
    (Q : CanonicalCovectorJOriginal.PhysicalL2 g ≃ PhysicalL2 g) (F : PhysicalMap g)
    (B : CoreMaps g) (hD : CanonicalMinimalHodgeJOriginal.PhysicalData B)
    (hF : L2Laws g hg Q F)
    (a : CanonicalMinimalHodgeJOriginal.Core (E := E) (M := M)) (q : RawL2 g)
    (hc : F (oneL2 B a) = rawClass g q) (he : 0 < coreEnergy g a.val a.val) :
    ‖rawClass g q‖ ^ 2 = 2 * ‖oneL2 B a‖ ^ 2 ∧ 0 < ‖rawClass g q‖ ^ 2 := by
  have hn := (massInputs g hg Q F hF).norm_sq (oneL2 B a)
  have hnorm := (congrArg (fun x => ‖x‖ ^ 2) hc.symm).trans hn
  refine ⟨hnorm, ?_⟩
  rw [hnorm]
  exact mul_pos (by norm_num)
    (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr (core_mass_ne_zero g B hD a he)))

/-- The real part preserves the literal positive factor-two normalization. -/
theorem positive_factor_real (z : ℂ) (r : ℝ) (hz : z = 2 * (r : ℂ)) (hr : 0 < r) :
    z.re = 2 * r ∧ 0 < z.re := by
  subst z
  constructor
  · simp
  · simpa using mul_pos (show (0 : ℝ) < 2 by norm_num) hr

/-- Real part of the literal complex core energy retains its positive factor two. -/
theorem positive_core_energy (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (hg : CanonicalCovectorJOriginal.IsKahler g)
    [NormedAddCommGroup (PhysicalL2 g)] [InnerProductSpace ℂ (PhysicalL2 g)]
    (F : PhysicalMap g)
    (B : CoreMaps g)
    (C : CanonicalMinimalHodgeJOriginal.Core (E := E) (M := M) →ₗ[ℝ]
      CanonicalMinimalHodgeJOriginal.Core (E := E) (M := M))
    (H : graphDomain B ≃ₗᵢ[ℝ] graphDomain B)
    [InnerProductSpace ℂ (complexGraphDomain B)]
    (K : graphDomain B ≃L[ℝ] complexGraphDomain B)
    (P : complexGraphDomain B →L[ℂ] PhysicalL2 g)
    (hD : CanonicalMinimalHodgeJOriginal.PhysicalData B)
    (hA : CanonicalMinimalHodgeJOriginal.ActionContract g hg B C H)
    (hG : GraphLaws g F B C H K P)
    (a : CanonicalMinimalHodgeJOriginal.Core (E := E) (M := M))
    (he : 0 < coreEnergy g a.val a.val) :
    (complexGraphEnergy B (K (coreInclusion B a)) (K (coreInclusion B a))).re =
      2 * coreEnergy g a.val a.val ∧
    0 < (complexGraphEnergy B (K (coreInclusion B a)) (K (coreInclusion B a))).re := by
  have hc := core_energy_factor g hg F B C H K P hD hA hG a
  exact positive_factor_real _ _ hc he

/-- Positive real core energy yields the actual nonzero complex class and graph energy. -/
theorem positive_core_witness (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (hg : CanonicalCovectorJOriginal.IsKahler g)
    [NormedAddCommGroup (PhysicalL2 g)] [InnerProductSpace ℂ (PhysicalL2 g)]
    (Q : CanonicalCovectorJOriginal.PhysicalL2 g ≃ PhysicalL2 g) (F : PhysicalMap g)
    (B : CoreMaps g)
    (C : CanonicalMinimalHodgeJOriginal.Core (E := E) (M := M) →ₗ[ℝ]
      CanonicalMinimalHodgeJOriginal.Core (E := E) (M := M))
    (H : graphDomain B ≃ₗᵢ[ℝ] graphDomain B)
    [InnerProductSpace ℂ (complexGraphDomain B)]
    (K : graphDomain B ≃L[ℝ] complexGraphDomain B)
    (P : complexGraphDomain B →L[ℂ] PhysicalL2 g)
    (hD : CanonicalMinimalHodgeJOriginal.PhysicalData B)
    (hA : CanonicalMinimalHodgeJOriginal.ActionContract g hg B C H)
    (hG : GraphLaws g F B C H K P) (hF : L2Laws g hg Q F)
    (a : CanonicalMinimalHodgeJOriginal.Core (E := E) (M := M))
    (henergy : 0 < coreEnergy g a.val a.val) :
    ∃ (b : ComplexCore (E := E) (M := M)) (q : RawL2 g),
      b.val = (a, -(C a)) ∧
      (∀ x, q.section x = complexCoreSection b x) ∧
      (∀ x, q.section x = liftReal x (asCovector a.val x)) ∧
      K (coreInclusion B a) = complexCoreInclusion B b ∧
      P (K (coreInclusion B a)) = F (oneL2 B a) ∧
      F (oneL2 B a) = rawClass g q ∧
      ‖rawClass g q‖ ^ 2 = 2 * ‖oneL2 B a‖ ^ 2 ∧ 0 < ‖rawClass g q‖ ^ 2 ∧
      (complexGraphEnergy B (K (coreInclusion B a)) (K (coreInclusion B a))).re =
        2 * coreEnergy g a.val a.val ∧
      0 < (complexGraphEnergy B (K (coreInclusion B a)) (K (coreInclusion B a))).re := by
  have hw := core_complex_witness g F B C H K P hG a
  let b := hw.choose
  let q := hw.choose_spec.choose
  have hs := hw.choose_spec.choose_spec
  have hm := positive_class_mass g hg Q F B hD hF a q hs.2.2.2.2.2 henergy
  have he := positive_core_energy g hg F B C H K P hD hA hG a henergy
  exact ⟨b, q, hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1, hs.2.2.2.2.1,
    hs.2.2.2.2.2, hm.1, hm.2, he.1, he.2⟩
end DifferentialGeometry.ComplexDifferential.PhysicalComplexCovectorModels

end


noncomputable section
open Bundle Filter Manifold MeasureTheory Set DifferentialGeometry
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Riemannian.Forms
open scoped Manifold ContDiff Topology InnerProductSpace
namespace DifferentialGeometry.ComplexDifferential.PhysicalComplexCovectorDisk
open PhysicalComplexCovectorOriginal PhysicalComplexCovectorProof
open private plane_real_inner from RicciFlow.Analysis.Complex.CurvedHolomorphicMapEnergy
attribute [local instance] normedAddCommGroupTangentSpace normedSpaceTangentSpace

/-- The first real coordinate covector has unit physical mass on the Euclidean plane. -/
theorem re_pair (z : ℂ) :
    CanonicalCovectorJOriginal.pair (euclideanMetric (E := ℂ)) z
      Complex.reCLM Complex.reCLM = 1 := by
  let g := euclideanMetric (E := ℂ)
  have hf : Complex.reCLM = g.inner z (1 : ℂ) := by
    ext v
    change v.re = inner ℝ (1 : ℂ) v
    simp only [plane_real_inner, Complex.one_re, Complex.one_im, one_mul, zero_mul, add_zero]
  rw [hf, CanonicalCovectorJConsumers.pair_flat]
  change inner ℝ (1 : ℂ) 1 = 1
  norm_num

/-- The real indicator covector has the literal unit-disk indicator mass. -/
theorem real_disk_pair (z : ℂ) :
    CanonicalCovectorJOriginal.pair (euclideanMetric (E := ℂ)) z
      (if ‖z‖ ≤ (1 : ℝ) then Complex.reCLM else 0)
      (if ‖z‖ ≤ (1 : ℝ) then Complex.reCLM else 0) =
      if ‖z‖ ≤ (1 : ℝ) then 1 else 0 := by
  by_cases hz : ‖z‖ ≤ (1 : ℝ)
  · erw [ite_eq_left hz]
    simpa only [ite_eq_left hz] using re_pair z
  · erw [ite_eq_right hz]
    rw [ite_eq_right hz]
    rfl

/-- The ordinary disk indicator is the literal norm cutoff, as a whole function. -/
theorem closedBall_indicator (c : ℝ) :
    (Metric.closedBall (0 : ℂ) 1).indicator (fun _ : ℂ => c) =
      fun z : ℂ => if ‖z‖ ≤ (1 : ℝ) then c else 0 := by
  classical
  funext z
  rw [Set.indicator_apply, Metric.mem_closedBall, dist_zero_right]

/-- A real raw covector with an actual jump along the unit circle. -/
def realDisk : CanonicalCovectorJOriginal.RawL2 (euclideanMetric (E := ℂ)) where
  «section» z := if ‖z‖ ≤ (1 : ℝ) then Complex.reCLM else 0
  measurable := by
    classical
    let : MeasurableSpace (TotalSpace (ℂ →L[ℝ] ℝ)
      (CanonicalCovectorJOriginal.Covector (E := ℂ) (M := ℂ))) := borel _
    let : BorelSpace (TotalSpace (ℂ →L[ℝ] ℝ)
      (CanonicalCovectorJOriginal.Covector (E := ℂ) (M := ℂ))) := ⟨rfl⟩
    have hs : MeasurableSet {z : ℂ | ‖z‖ ≤ (1 : ℝ)} :=
      (isClosed_le continuous_norm continuous_const).measurableSet
    have h₁ := (CanonicalCovectorJConsumers.smooth_const_covector Complex.reCLM).continuous
    have h₀ := (CanonicalCovectorJConsumers.smooth_const_covector (0 : ℂ →L[ℝ] ℝ)).continuous
    have hh : AEMeasurable
        ({z : ℂ | ‖z‖ ≤ (1 : ℝ)}.piecewise
          (fun z => TotalSpace.mk'
            (E := CanonicalCovectorJOriginal.Covector (E := ℂ) (M := ℂ))
            (ℂ →L[ℝ] ℝ) z Complex.reCLM)
          (fun z => TotalSpace.mk'
            (E := CanonicalCovectorJOriginal.Covector (E := ℂ) (M := ℂ))
            (ℂ →L[ℝ] ℝ) z (0 : ℂ →L[ℝ] ℝ)))
        (CanonicalCovectorJOriginal.volume (euclideanMetric (E := ℂ))) :=
      (h₁.measurable.piecewise hs h₀.measurable).aemeasurable
    have he : (fun z => TotalSpace.mk'
            (E := CanonicalCovectorJOriginal.Covector (E := ℂ) (M := ℂ))
            (ℂ →L[ℝ] ℝ) z
        (if ‖z‖ ≤ (1 : ℝ) then Complex.reCLM else 0)) =
        {z : ℂ | ‖z‖ ≤ (1 : ℝ)}.piecewise
          (fun z => TotalSpace.mk'
            (E := CanonicalCovectorJOriginal.Covector (E := ℂ) (M := ℂ))
            (ℂ →L[ℝ] ℝ) z Complex.reCLM)
          (fun z => TotalSpace.mk'
            (E := CanonicalCovectorJOriginal.Covector (E := ℂ) (M := ℂ))
            (ℂ →L[ℝ] ℝ) z (0 : ℂ →L[ℝ] ℝ)) := by
      funext z
      by_cases hz : ‖z‖ ≤ (1 : ℝ)
      · erw [ite_eq_left hz]
        simp only [Set.piecewise, Set.mem_ofPred_eq, ite_eq_left hz]
      · erw [ite_eq_right hz]
        simp only [Set.piecewise, Set.mem_ofPred_eq, ite_eq_right hz]
        rfl
    exact he.symm ▸ hh
  finite_mass := by
    simp only [real_disk_pair]
    change Integrable (fun z : ℂ => if ‖z‖ ≤ (1 : ℝ) then (1 : ℝ) else 0)
      (riemannianVolumeMeasure 𝓘(ℝ, ℂ) ℂ (euclideanMetric (E := ℂ)))
    rw [riemannianVolumeMeasure_euclideanMetric]
    have h := (integrableOn_const (μ := (volume : Measure ℂ)) (C := (1 : ℝ))
      (isCompact_closedBall (0 : ℂ) 1).measure_ne_top).integrable_indicator measurableSet_closedBall
    rw [closedBall_indicator] at h
    exact h

/-- The complex representative is the actual canonical lift of this measurable real section. -/
def disk : RawL2 (euclideanMetric (E := ℂ)) :=
  rawLift _ CanonicalKahlerPotential.euclideanPlane_isKahler.1 realDisk

/-- Its physical section is the literal discontinuous complex-valued covector. -/
theorem disk_section (z : ℂ) : disk.section z =
    if ‖z‖ ≤ (1 : ℝ) then liftReal z Complex.reCLM else 0 := by
  change liftReal z (if ‖z‖ ≤ (1 : ℝ) then Complex.reCLM else 0) = _
  by_cases hz : ‖z‖ ≤ (1 : ℝ)
  · erw [ite_eq_left hz]
    rw [ite_eq_left hz]
  · erw [ite_eq_right hz]
    rw [ite_eq_right hz]
    ext v
    simp [liftReal]

/-- The physical complex density is exactly twice the indicator, without renormalization. -/
theorem disk_pair (z : ℂ) :
    (complexPair (euclideanMetric (E := ℂ)) z (disk.section z) (disk.section z)).re =
      if ‖z‖ ≤ (1 : ℝ) then 2 else 0 := by
  change (complexPair _ z (liftReal z (realDisk.section z))
    (liftReal z (realDisk.section z))).re = _
  rw [complexPair_liftReal_re _ CanonicalKahlerPotential.euclideanPlane_isKahler.1]
  change 2 * CanonicalCovectorJOriginal.pair _ z
    (if ‖z‖ ≤ (1 : ℝ) then Complex.reCLM else 0)
    (if ‖z‖ ≤ (1 : ℝ) then Complex.reCLM else 0) = _
  rw [real_disk_pair]
  split_ifs <;> norm_num

/-- The full physical mass is finite and strictly positive, not an a.e.-zero spike. -/
theorem disk_integral_pos : 0 < (∫ z,
    (complexPair (euclideanMetric (E := ℂ)) z (disk.section z) (disk.section z)).re
      ∂CanonicalCovectorJOriginal.volume (euclideanMetric (E := ℂ))) := by
  simp only [disk_pair]
  change 0 < ∫ z : ℂ, (if ‖z‖ ≤ (1 : ℝ) then (2 : ℝ) else 0)
    ∂riemannianVolumeMeasure 𝓘(ℝ, ℂ) ℂ (euclideanMetric (E := ℂ))
  rw [riemannianVolumeMeasure_euclideanMetric]
  have he := integral_indicator_const (μ := (volume : Measure ℂ)) (2 : ℝ)
    (s := Metric.closedBall (0 : ℂ) 1) measurableSet_closedBall
  have hp : 0 < (volume : Measure ℂ).real (Metric.closedBall (0 : ℂ) 1) :=
    ENNReal.toReal_pos (Metric.measure_closedBall_pos (volume : Measure ℂ) (0 : ℂ) zero_lt_one).ne'
      (isCompact_closedBall (0 : ℂ) 1).measure_ne_top
  have hi : (∫ z : ℂ, if ‖z‖ ≤ (1 : ℝ) then (2 : ℝ) else 0) =
      (volume : Measure ℂ).real (Metric.closedBall (0 : ℂ) 1) * 2 := by
    rw [closedBall_indicator] at he
    simpa only [smul_eq_mul] using he
  rw [hi]
  positivity

/-- Evaluation at the first coordinate detects the genuine boundary discontinuity. -/
theorem disk_not_continuous : ¬ Continuous (fun z : ℂ => disk.section z (1 : ℂ)) := by
  intro hc
  let z : ℕ → ℂ := fun n => ((1 + 1 / ((n : ℝ) + 1) : ℝ) : ℂ)
  have hz : Tendsto z atTop (𝓝 (1 : ℂ)) := by
    have h : Tendsto (fun n : ℕ => 1 + 1 / ((n : ℝ) + 1)) atTop (𝓝 (1 : ℝ)) := by
      simpa only [add_zero] using tendsto_const_nhds.add
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    exact Complex.continuous_ofReal.continuousAt.tendsto.comp h
  have hv (n : ℕ) : disk.section (z n) (1 : ℂ) = 0 := by
    rw [disk_section, ite_eq_right]
    · rfl
    · change ¬ ‖((1 + 1 / ((n : ℝ) + 1) : ℝ) : ℂ)‖ ≤ 1
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
      have h : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      linarith
  have h0 : disk.section (1 : ℂ) (1 : ℂ) = 1 := by
    rw [disk_section, ite_eq_left (by norm_num)]
    change ((1 : ℂ).re : ℂ) - Complex.I *
      ((show ℂ from ComplexManifold.canonicalRealTangentJ (1 : ℂ) (1 : ℂ)).re : ℂ) = 1
    rw [CanonicalMinimalHodgeJConsumers.modelJ_one]
    norm_num
  have hh := (hc.continuousAt.tendsto.comp hz).congr' (Filter.Eventually.of_forall hv)
  have hh' : Tendsto (fun _ : ℕ => (0 : ℂ)) atTop (𝓝 (1 : ℂ)) := h0 ▸ hh
  exact zero_ne_one (tendsto_nhds_unique tendsto_const_nhds hh')
end DifferentialGeometry.ComplexDifferential.PhysicalComplexCovectorDisk

end


noncomputable section
open Bundle Filter Manifold MeasureTheory Set DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Riemannian.Forms
open DifferentialGeometry.Geometry.Riemannian.Forms.Minimal
open scoped Manifold ContDiff Topology InnerProductSpace
namespace DifferentialGeometry.ComplexDifferential.PhysicalComplexCovectorModels
open PhysicalComplexCovectorOriginal PhysicalComplexCovectorProof
attribute [local instance] normedAddCommGroupTangentSpace normedSpaceTangentSpace

/-- The actual lifted first-coordinate covector on the first real basis vector. -/
theorem lift_re_one (z : ℂ) (t : ℝ) :
    liftReal z (t • Complex.reCLM) (1 : ℂ) = (t : ℂ) := by
  change ((t * (1 : ℂ).re : ℝ) : ℂ) - Complex.I *
    ((t * (show ℂ from ComplexManifold.canonicalRealTangentJ z (1 : ℂ)).re : ℝ) : ℂ) = _
  rw [CanonicalMinimalHodgeJConsumers.modelJ_one]
  norm_num

/-- The actual lifted first-coordinate covector on the second real basis vector. -/
theorem lift_re_I (z : ℂ) (t : ℝ) :
    liftReal z (t • Complex.reCLM) Complex.I = (t : ℂ) * Complex.I := by
  change ((t * Complex.I.re : ℝ) : ℂ) - Complex.I *
    ((t * (show ℂ from ComplexManifold.canonicalRealTangentJ z Complex.I).re : ℝ) : ℂ) = _
  rw [CanonicalMinimalHodgeJConsumers.modelJ_I]
  simp only [Complex.I_re, Complex.neg_re, Complex.one_re, mul_zero, mul_neg,
    mul_one, Complex.ofReal_zero, Complex.ofReal_neg, mul_neg, zero_sub, neg_neg]
  exact mul_comm _ _

/-- The two literal values follow from the unweighted first-coordinate germ. -/
theorem flat_lift_values (a : ℂ → (ℂ →L[ℝ] ℝ))
    (ha : ∀ z : ℂ, ‖z‖ < 1 / 2 → a z = z.re • Complex.reCLM) :
    liftReal (1 / 4 : ℂ) (a (1 / 4)) (1 : ℂ) = 1 / 4 ∧
    liftReal (1 / 4 : ℂ) (a (1 / 4)) Complex.I = Complex.I / 4 := by
  rw [ha (1 / 4) (by norm_num), lift_re_one, lift_re_I]
  norm_num
  ring

/-- Actual lifted raw values and physical density depend only on the core germ. -/
theorem flat_raw_values (g : SmoothRiemannianMetric 𝓘(ℝ, ℂ) ℂ)
    (hg : CanonicalKahler.Hermitian g)
    (α : CanonicalMinimalHodgeJOriginal.Core (E := ℂ) (M := ℂ)) (q : RawL2 g)
    (hq : ∀ z, q.section z = liftReal z (asCovector α.val z))
    (hnear : ∀ z : ℂ, ‖z‖ < (1 / 2 : ℝ) → asCovector α.val z = z.re • Complex.reCLM) :
    q.section (1 / 4 : ℂ) (1 : ℂ) = 1 / 4 ∧
    q.section (1 / 4 : ℂ) Complex.I = Complex.I / 4 ∧
    ∀ z, (complexPair g z (q.section z) (q.section z)).re =
      2 * covectorPair g z (asCovector α.val z) (asCovector α.val z) := by
  have hv := flat_lift_values (asCovector α.val) hnear
  have hqone := congrArg (fun a : ℂ →L[ℝ] ℂ => a (1 : ℂ)) (hq (1 / 4))
  have hqI := congrArg (fun a : ℂ →L[ℝ] ℂ => a Complex.I) (hq (1 / 4))
  refine ⟨hqone.trans hv.1, hqI.trans hv.2, ?_⟩
  intro z
  exact (congrArg (fun a : ℂ →L[ℝ] ℂ => (complexPair g z a a).re) (hq z)).trans
    (complexPair_liftReal_re g hg z (asCovector α.val z))

/-- Positive compact physical energy produces all literal flat model witnesses. -/
def FlatTailType : Prop :=
  ∀ (g : SmoothRiemannianMetric 𝓘(ℝ, ℂ) ℂ)
    (hg : CanonicalCovectorJOriginal.IsKahler g)
    [NormedAddCommGroup (PhysicalL2 g)] [InnerProductSpace ℂ (PhysicalL2 g)]
    (Q : CanonicalCovectorJOriginal.PhysicalL2 g ≃ PhysicalL2 g) (F : PhysicalMap g)
    (B : CoreMaps g)
    (C : CanonicalMinimalHodgeJOriginal.Core (E := ℂ) (M := ℂ) →ₗ[ℝ]
      CanonicalMinimalHodgeJOriginal.Core (E := ℂ) (M := ℂ))
    (H : graphDomain B ≃ₗᵢ[ℝ] graphDomain B)
    [InnerProductSpace ℂ (complexGraphDomain B)]
    (K : graphDomain B ≃L[ℝ] complexGraphDomain B)
    (P : complexGraphDomain B →L[ℂ] PhysicalL2 g)
    (_hD : CanonicalMinimalHodgeJOriginal.PhysicalData B)
    (_hA : CanonicalMinimalHodgeJOriginal.ActionContract g hg B C H)
    (_hG : GraphLaws g F B C H K P) (_hF : L2Laws g hg Q F)
    (α : CanonicalMinimalHodgeJOriginal.Core (E := ℂ) (M := ℂ))
    (_hnear : ∀ z : ℂ, ‖z‖ < (1 / 2 : ℝ) → asCovector α.val z = z.re • Complex.reCLM)
    (_hsup : closure {z : ℂ | α.val z ≠ 0} ⊆ Metric.closedBall (0 : ℂ) 1)
    (_hd : deltaOne g α.val 0 = -1) (_he : 0 < coreEnergy g α.val α.val),
    ∃ (b : ComplexCore (E := ℂ) (M := ℂ)) (q : RawL2 g),
      FlatCompactConsumerTail g B C K P F α b q

open Lean Elab Term in
/-- Build ordinary conjunction constructors from already elaborated proofs.
The result is a kernel-checked proof term, with no new axiom or resource option. -/
elab "assemble_and%[" hs:term,* "]" : term => do
  let terms := hs.getElems
  unless terms.size > 0 do throwError "expected at least one proof"
  let mut proof ← elabTerm terms[terms.size - 1]! none
  let mut type ← Meta.inferType proof
  for i in (List.range (terms.size - 1)).reverse do
    let h ← elabTerm terms[i]! none
    let t ← Meta.inferType h
    proof := mkAppN (mkConst ``And.intro) #[t, type, h, proof]
    type := mkApp2 (mkConst ``And) t type
  return proof

open Lean Elab Term in
/-- Instantiate the exact expected existential predicates with already produced witnesses.
Only ordinary Exists.intro applications are returned and checked by the kernel. -/
elab "assemble_exists%[" ws:term,* "]" " using " h:term : term <= expectedType => do
  let mut target := expectedType
  let mut frames : Array (List Level × Expr × Expr × Expr) := #[]
  for w in ws.getElems do
    target ← Meta.whnf target
    let .const name levels := target.getAppFn | throwError "expected an existential"
    unless name == ``Exists do throwError "expected an existential"
    let args := target.getAppArgs
    unless args.size == 2 do throwError "expected two existential arguments"
    let value ← elabTerm w none
    frames := frames.push (levels, args[0]!, args[1]!, value)
    target := args[1]!.beta #[value]
  let mut proof ← elabTerm h none
  for (levels, domain, predicate, value) in frames.reverse do
    proof := mkAppN (mkConst ``Exists.intro levels) #[domain, predicate, value, proof]
  return proof

open Lean Elab Term in
/-- Apply the proved generic positive-core theorem with the exact native graph context.
The prefix is taken literally from the supplied GraphLaws type, then checked by the kernel. -/
elab "positive_core_from_graph%[" xs:term,* "]" : term => do
  let args ← xs.getElems.mapM (fun t => elabTerm t none)
  unless args.size == 18 do throwError "expected the complete eighteen explicit arguments"
  let ty ← Meta.inferType args[14]!
  let .const name levels := ty.getAppFn | throwError "expected native graph laws"
  unless name == ``PhysicalComplexCovectorOriginal.GraphLaws do
    throwError "expected original GraphLaws"
  let mut contextArgs : Array Expr := #[]
  let mut found := false
  for a in ty.getAppArgs do
    if a == args[0]! then
      found := true
      break
    contextArgs := contextArgs.push a
  unless found do throwError "metric parameter absent from native graph type"
  return mkAppN (mkConst ``positive_core_witness levels) (contextArgs ++ args)

/-- Produce all flat model witnesses under the literal transparent function type. -/
theorem flat_tail : FlatTailType := by
  intro g hg qN qI Q F B C H gI K P hD hA hG hF α hnear hsupport hdelta henergy
  have hw := positive_core_from_graph%[g, hg, qN, qI, Q, F, B, C, H, gI, K, P,
    hD, hA, hG, hF, α, henergy]
  let b := hw.choose
  let q := hw.choose_spec.choose
  have hs := hw.choose_spec.choose_spec
  have hb := hs.1
  have hq := hs.2.1
  have hqLift := hs.2.2.1
  have hK := hs.2.2.2.1
  have hP := hs.2.2.2.2.1
  have hclass := hs.2.2.2.2.2.1
  have hnorm := hs.2.2.2.2.2.2.1
  have hpos := hs.2.2.2.2.2.2.2.1
  have her := hs.2.2.2.2.2.2.2.2.1
  have hepos := hs.2.2.2.2.2.2.2.2.2
  have hv := flat_raw_values g hg.1 α q hqLift hnear
  have ht := assemble_and%[hnear, hsupport, hdelta, henergy, hb, hq, hK, hP, hclass,
    hv.1, hv.2.1, hv.2.2, hnorm, hpos, her, hepos]
  exact assemble_exists%[b, q] using ht

end DifferentialGeometry.ComplexDifferential.PhysicalComplexCovectorModels

end


noncomputable section
open Bundle Filter Manifold MeasureTheory Set DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Riemannian.Forms
open DifferentialGeometry.Geometry.Riemannian.Forms.Minimal
open scoped Manifold ContDiff Topology InnerProductSpace
namespace DifferentialGeometry.ComplexDifferential.PhysicalComplexCovectorModels
open PhysicalComplexCovectorOriginal PhysicalComplexCovectorProof
attribute [local instance] normedAddCommGroupTangentSpace normedSpaceTangentSpace

open Lean Elab Term in
/-- Specialize the checked generic producer to the literal original Kähler context.
Any remaining topological class arguments are inferred, and the kernel checks the application. -/
elab "model_realization_from_kahler% " g:term " and " hg:term : term => do
  let metric ← elabTerm g none
  let kahler ← elabTerm hg none
  let kt ← Meta.inferType kahler
  let .const name levels := kt.getAppFn | throwError "expected the original Kähler predicate"
  unless name == ``CanonicalCovectorJOriginal.IsKahler do
    throwError "expected original IsKahler"
  let ka := kt.getAppArgs
  unless ka.back! == metric do throwError "expected the same metric"
  let ki ← getConstInfo name
  let mut kty := ki.type.instantiateLevelParams ki.levelParams levels
  let mut named : Array (Name × Expr) := #[]
  let mut classes : Array (Expr × Expr) := #[]
  for a in ka do
    let .forallE n domain body bi := kty | throwError "invalid Kähler argument context"
    named := named.push (n, a)
    if bi == .instImplicit then classes := classes.push (domain, a)
    kty := body.instantiate1 a
  let info ← getConstInfo ``modelRealization
  let mut f := Lean.mkConst ``modelRealization levels
  let mut ty := info.type.instantiateLevelParams info.levelParams levels
  while true do
    let .forallE n domain body bi := ty | throwError "missing metric argument"
    if n == `g then break
    let mut selected : Option Expr := none
    if bi == .instImplicit then
      for (t, a) in classes do
        if ← Meta.isDefEq domain t then
          selected := some a
          break
      if selected.isNone then selected := some (← Meta.synthInstance domain)
    else
      for (m, a) in named do
        if n == m then
          selected := some a
          break
    let some arg := selected | throwError "missing original context argument {n}"
    f := mkApp f arg
    ty := body.instantiate1 arg
  return mkAppN f #[metric, kahler]

open Lean Elab Term in
/-- Apply the complete already proved flat-tail function with explicit native arguments. -/
elab "flat_tail_explicit%[" xs:term,* "]" : term => do
  let args ← xs.getElems.mapM (fun t => elabTerm t none)
  return mkAppN (Lean.mkConst ``flat_tail) args

/-- Assemble the same quotient and graph around a supplied genuine flat core. -/
theorem flatAtConsumer (g : SmoothRiemannianMetric 𝓘(ℝ, ℂ) ℂ)
    (hg : CanonicalCovectorJOriginal.IsKahler g)
    (α : CanonicalMinimalHodgeJOriginal.Core (E := ℂ) (M := ℂ))
    (hnear : ∀ z : ℂ, ‖z‖ < (1 / 2 : ℝ) → asCovector α.val z = z.re • Complex.reCLM)
    (hsup : closure {z : ℂ | α.val z ≠ 0} ⊆ Metric.closedBall (0 : ℂ) 1)
    (hd : deltaOne g α.val 0 = -1) (he : 0 < coreEnergy g α.val α.val) :
    FlatCompactConsumerAt g := by
  have hm := model_realization_from_kahler% g and hg
  let qN := hm.choose
  let := qN
  have hm1 := hm.choose_spec
  let qI := hm1.choose
  let := qI
  have hm2 := hm1.choose_spec
  let A := hm2.choose
  have hm3 := hm2.choose_spec
  let R := hm3.choose
  have hm4 := hm3.choose_spec
  let Q := hm4.choose
  have hm5 := hm4.choose_spec
  let F := hm5.choose
  have hm6 := hm5.choose_spec
  let B := hm6.choose
  have hm7 := hm6.choose_spec
  let C := hm7.choose
  have hm8 := hm7.choose_spec
  let H := hm8.choose
  have hm9 := hm8.choose_spec
  let gI := hm9.choose
  let := gI
  have hm10 := hm9.choose_spec
  let K := hm10.choose
  have hm11 := hm10.choose_spec
  let P := hm11.choose
  have hm12 := hm11.choose_spec
  have hFiber := hm12.1
  have hR := hm12.2.1
  have hD := hm12.2.2.1
  have hA := hm12.2.2.2.1
  have hG := hm12.2.2.2.2.1
  have hx := flat_tail_explicit%[g, hg, qN, qI, Q, F, B, C, H, gI, K, P,
    hD, hA, hG, hR.2.1, α, hnear, hsup, hd, he]
  let b := hx.choose
  let q := hx.choose_spec.choose
  have ht := hx.choose_spec.choose_spec
  have hw := assemble_and%[hFiber, hR, hD, hA, hG, ht]
  exact assemble_exists%[hg, qN, qI, A, R, Q, F, B, C, H, gI, K, P, α, b, q] using hw

/-- The full flat consumer uses the actual nonconstant compact physical model. -/
theorem flatCompactConsumer : FlatCompactConsumer := by
  obtain ⟨hg, B, C, H, α, hD, hA, hnear, hsup, hd, _, he, _, _, _⟩ :=
    CanonicalMinimalHodgeJConsumers.flatCompactConsumer
  exact flatAtConsumer _ hg α hnear hsup hd he
end DifferentialGeometry.ComplexDifferential.PhysicalComplexCovectorModels

end


noncomputable section
open Bundle Filter Manifold MeasureTheory Set DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Riemannian.Forms
open DifferentialGeometry.Geometry.Riemannian.Forms.Minimal
open scoped Manifold ContDiff Topology InnerProductSpace
namespace DifferentialGeometry.ComplexDifferential.PhysicalComplexCovectorModels
open PhysicalComplexCovectorOriginal PhysicalComplexCovectorProof
attribute [local instance] normedAddCommGroupTangentSpace normedSpaceTangentSpace

/-- A genuine curved core is realized in the SAME produced physical quotient and graph. -/
theorem curvedAtConsumer (g : SmoothRiemannianMetric 𝓘(ℝ, ℂ × ℂ) (ℂ × ℂ))
    (hg : CanonicalCovectorJOriginal.IsKahler g)
    (α : CanonicalMinimalHodgeJOriginal.Core (E := ℂ × ℂ) (M := ℂ × ℂ))
    (hnear : ∀ z : ℂ × ℂ, ‖z‖ < (1 / 2 : ℝ) → asCovector α.val z =
      (1 + z.1.re) • Complex.reCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℂ) +
      Complex.reCLM.comp (ContinuousLinearMap.snd ℝ ℂ ℂ))
    (hsup : closure {z : ℂ × ℂ | α.val z ≠ 0} ⊆ Metric.closedBall (0 : ℂ × ℂ) 1)
    (hmass : let a := Complex.reCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℂ) +
      Complex.reCLM.comp (ContinuousLinearMap.snd ℝ ℂ ℂ)
      CanonicalCovectorJOriginal.pair g (0 : ℂ × ℂ) a a = 5 / 4)
    (hricci : let a := Complex.reCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℂ) +
      Complex.reCLM.comp (ContinuousLinearMap.snd ℝ ℂ ℂ)
      CanonicalCovectorJOriginal.ricciPair g (0 : ℂ × ℂ) a a = 1 / 4)
    (hnonscalar : ¬ (∃ c : ℝ, ∀ v : ℂ × ℂ, ricciSharp g (0 : ℂ × ℂ) v = c • v))
    (hdelta : deltaOne g α.val 0 = -(1 / 4 : ℝ))
    (henergy : 0 < coreEnergy g α.val α.val) : CurvedProductConsumerAt g := by
  let a : (ℂ × ℂ) →L[ℝ] ℝ :=
    Complex.reCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℂ) +
    Complex.reCLM.comp (ContinuousLinearMap.snd ℝ ℂ ℂ)
  have hm := model_realization_from_kahler% g and hg
  let qN := hm.choose
  let := qN
  have hm1 := hm.choose_spec
  let qI := hm1.choose
  let := qI
  have hm2 := hm1.choose_spec
  let A := hm2.choose
  have hm3 := hm2.choose_spec
  let R := hm3.choose
  have hm4 := hm3.choose_spec
  let Q := hm4.choose
  have hm5 := hm4.choose_spec
  let F := hm5.choose
  have hm6 := hm5.choose_spec
  let B := hm6.choose
  have hm7 := hm6.choose_spec
  let C := hm7.choose
  have hm8 := hm7.choose_spec
  let H := hm8.choose
  have hm9 := hm8.choose_spec
  let gI := hm9.choose
  let := gI
  have hm10 := hm9.choose_spec
  let K := hm10.choose
  have hm11 := hm10.choose_spec
  let P := hm11.choose
  have hm12 := hm11.choose_spec
  have hFiber := hm12.1
  have hR := hm12.2.1
  have hD := hm12.2.2.1
  have hA := hm12.2.2.2.1
  have hG : GraphLaws g F B C H K P := hm12.2.2.2.2.1
  have hpos := positive_core_from_graph%[g, hg, qN, qI, Q, F, B, C, H, gI, K, P,
    hD, hA, hG, hR.2.1, α, henergy]
  let b := hpos.choose
  let q := hpos.choose_spec.choose
  have hs := hpos.choose_spec.choose_spec
  have hb := hs.1
  have hq := hs.2.1
  have hqLift := hs.2.2.1
  have hK := hs.2.2.2.1
  have hP := hs.2.2.2.2.1
  have hclass := hs.2.2.2.2.2.1
  have her := hs.2.2.2.2.2.2.2.2.1
  have hepos := hs.2.2.2.2.2.2.2.2.2
  have hzero : asCovector α.val (0 : ℂ × ℂ) = a := by
    rw [hnear 0 (by norm_num)]
    change (1 + (0 : ℂ).re) • _ + _ = _
    norm_num [a]
    rfl
  have hcp : (complexPair g 0 (q.section 0) (q.section 0)).re = 5 / 2 := by
    erw [hqLift, hzero, complexPair_liftReal_re g hg.1, hmass]
    norm_num
  have hw := assemble_and%[hFiber, hR, hD, hA, hG, hnear, hsup, hmass, hricci,
    hnonscalar, hdelta, henergy, hb, hq, hK, hP, hclass, hcp, her, hepos]
  exact assemble_exists%[hg, qN, qI, A, R, Q, F, B, C, H, gI, K, P, α, b, q] using hw

/-- The actual round-times-flat model supplies every geometric input above. -/
theorem curvedProductConsumer : CurvedProductConsumer := by
  obtain ⟨hg, B, C, H, α, hD, hA, hnear, hsup, hmass, hricci, hnonscalar,
    hdelta, _, henergy, _, _⟩ := CanonicalMinimalHodgeJConsumers.curvedProductConsumer
  exact curvedAtConsumer _ hg α hnear hsup hmass hricci hnonscalar hdelta henergy
end DifferentialGeometry.ComplexDifferential.PhysicalComplexCovectorModels

end


noncomputable section
open Bundle Filter Manifold MeasureTheory Set DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Riemannian.Forms
open DifferentialGeometry.Geometry.Riemannian.Forms.Minimal
open scoped Manifold ContDiff Topology InnerProductSpace
namespace DifferentialGeometry.ComplexDifferential.PhysicalComplexCovectorModels
open PhysicalComplexCovectorOriginal PhysicalComplexCovectorProof
attribute [local instance] normedAddCommGroupTangentSpace normedSpaceTangentSpace
section General
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
  [T2Space M] [SigmaCompactSpace M]
/-- The real manifold structure inherited from the original complex atlas. -/
local instance degenerateRealManifold : IsManifold 𝓘(ℝ, E) ∞ M := ComplexManifold.realIsManifold

/-- The actual quotient equivalence preserves the singleton property. -/
theorem complex_quotient_subsingleton (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (hg : CanonicalKahler.Hermitian g)
    (hq : Subsingleton (CanonicalCovectorJOriginal.PhysicalL2 g)) :
    Subsingleton (PhysicalL2 g) := by
  let := hq
  exact ⟨fun x y => (physicalQuotientEquiv g hg).symm.injective (Subsingleton.elim _ _)⟩

/-- A zero actual real minimal graph forces its literal complex closure to be zero. -/
theorem complex_graph_zero (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (hg : CanonicalCovectorJOriginal.IsKahler g) (B : CoreMaps g)
    (hD : CanonicalMinimalHodgeJOriginal.PhysicalData B)
    (hz : ∀ u : graphDomain B, u = 0) (w : complexGraphDomain B) : w = 0 := by
  obtain ⟨C, H, hA⟩ := (CanonicalMinimalHodgeJProof.nativeContract g hg).1 B hD
  let D := graphInputs g hg B C H hD hA
  obtain ⟨u, hu⟩ := (graphInputs_domain g hg B C H D w.val).mp w.property
  apply Subtype.ext
  change w.val = 0
  rw [hu, hz u, H.map_zero]
  simp only [Submodule.coe_zero, neg_zero]
  rfl
end General

/-- The same inhabited complex rank-zero model has its actual zero quotient and graph. -/
theorem zeroDimensionConsumer : ZeroDimensionConsumer := by
  obtain ⟨hne, hg, _, _, hgraph, _, hq⟩ := CanonicalMinimalHodgeJConsumers.zeroDimensionConsumer
  refine ⟨hne, hg, nativeContract _ hg, complex_quotient_subsingleton _ hg.1 hq, ?_⟩
  intro B hD w
  exact complex_graph_zero _ hg B hD (hgraph B hD) w

/-- Empty has the same positive-dimensional model and original empty topology. -/
theorem emptyConsumer : EmptyConsumer := by
  let : TopologicalSpace Empty := ⊥
  let : ChartedSpace ℂ Empty := ChartedSpace.empty ℂ Empty
  let : IsManifold 𝓘(ℂ, ℂ) ∞ Empty := inferInstance
  let : IsManifold 𝓘(ℝ, ℂ) ∞ Empty := ComplexManifold.realIsManifold
  obtain ⟨he, g, hg, _, _, hgraph, _, hq⟩ := CanonicalMinimalHodgeJConsumers.emptyConsumer
  refine ⟨he, g, hg, nativeContract g hg, complex_quotient_subsingleton g hg.1 hq, ?_⟩
  intro B hD w
  exact complex_graph_zero g hg B hD (hgraph B hD) w
end DifferentialGeometry.ComplexDifferential.PhysicalComplexCovectorModels

end


noncomputable section
open Bundle Filter Manifold MeasureTheory Set DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Riemannian.Forms
open DifferentialGeometry.Geometry.Riemannian.Forms.Minimal
open scoped Manifold ContDiff Topology InnerProductSpace
namespace DifferentialGeometry.ComplexDifferential.PhysicalComplexCovectorModels
open PhysicalComplexCovectorOriginal PhysicalComplexCovectorProof
attribute [local instance] normedAddCommGroupTangentSpace normedSpaceTangentSpace

section General
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℂ, E) ∞ M] [T2Space M] [SigmaCompactSpace M]
/-- The real manifold structure inherited from the original complex atlas. -/
local instance nonsmoothRealManifold : IsManifold 𝓘(ℝ, E) ∞ M :=
  ComplexManifold.realIsManifold
/-- The Borel measurable structure of the original manifold topology. -/
local instance nonsmoothMeasurable : MeasurableSpace M := borel M
/-- The actual raw physical integral is the squared norm of its quotient class. -/
theorem raw_norm_integral (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    [NormedAddCommGroup (PhysicalL2 g)] [InnerProductSpace ℂ (PhysicalL2 g)]
    (q : RawL2 g)
    (hi : Integrable (fun x => complexPair g x (q.section x) (q.section x))
      (CanonicalCovectorJOriginal.volume g))
    (he : ⟪rawClass g q, rawClass g q⟫_ℂ =
      ∫ x, complexPair g x (q.section x) (q.section x)
        ∂CanonicalCovectorJOriginal.volume g) :
    ‖rawClass g q‖ ^ 2 = ∫ x, (complexPair g x (q.section x) (q.section x)).re
      ∂CanonicalCovectorJOriginal.volume g :=
  (norm_sq_eq_re_inner (𝕜 := ℂ) (rawClass g q)).trans
    ((congrArg Complex.re he).trans (integral_re hi).symm)

/-- Positive actual raw mass produces its nonzero quotient class and native preimage. -/
theorem raw_positive_mass (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (hg : CanonicalCovectorJOriginal.IsKahler g)
    [NormedAddCommGroup (PhysicalL2 g)] [InnerProductSpace ℂ (PhysicalL2 g)]
    (Q : CanonicalCovectorJOriginal.PhysicalL2 g ≃ PhysicalL2 g) (F : PhysicalMap g)
    (hL : L2Laws g hg Q F) (q : RawL2 g)
    (hp : 0 < ∫ x, (complexPair g x (q.section x) (q.section x)).re
      ∂CanonicalCovectorJOriginal.volume g) :
    ‖rawClass g q‖ ^ 2 = (∫ x, (complexPair g x (q.section x) (q.section x)).re
      ∂CanonicalCovectorJOriginal.volume g) ∧
    0 < ‖rawClass g q‖ ^ 2 ∧ rawClass g q ≠ 0 ∧
    ∃ u : CovectorL2 g, F u = rawClass g q ∧ u ≠ 0 := by
  obtain ⟨hi, he⟩ := hL.2.1 q q
  have hn := raw_norm_integral g q hi he
  have hnormpos : 0 < ‖rawClass g q‖ ^ 2 := hn.symm ▸ hp
  have hne : rawClass g q ≠ 0 := by
    intro hz
    rw [hz, norm_zero, zero_pow (by decide)] at hnormpos
    exact (lt_irrefl 0) hnormpos
  obtain ⟨u, hu⟩ := (massInputs g hg Q F hL).bijective.2 (rawClass g q)
  have hune : u ≠ 0 := by
    intro hzero
    apply hne
    exact hu.symm.trans ((congrArg F hzero).trans F.map_zero)
  exact ⟨hn, hnormpos, hne, u, hu, hune⟩

end General

open Lean Elab Term in
/-- Apply the actual mass theorem using the literal native L² context. -/
elab "raw_mass_explicit%[" xs:term,* "]" : term => do
  let args ← xs.getElems.mapM (fun t => elabTerm t none)
  unless args.size == 9 do throwError "incomplete actual mass argument list"
  let ty ← Meta.inferType args[6]!
  let .const name levels := ty.getAppFn | throwError "expected original L² laws"
  unless name == ``PhysicalComplexCovectorOriginal.L2Laws do
    throwError "expected original L2Laws"
  let mut contextArgs : Array Expr := #[]
  let mut found := false
  for a in ty.getAppArgs do
    if a == args[0]! then
      found := true
      break
    contextArgs := contextArgs.push a
  unless found do throwError "metric parameter absent from L² type"
  return mkAppN (mkConst ``raw_positive_mass levels) (contextArgs ++ args)

/-- The literal original nonsmooth model family with its metric parameter left explicit. -/
def NonsmoothAt (g : SmoothRiemannianMetric 𝓘(ℝ, ℂ) ℂ) : Prop :=
  ∃ hg : CanonicalCovectorJOriginal.IsKahler g,
  ∃ qN : NormedAddCommGroup (PhysicalL2 g),
  letI := qN
  ∃ qI : InnerProductSpace ℂ (PhysicalL2 g),
  letI := qI
  ∃ (A : CanonicalCovectorJOriginal.RawL2 g → RawL2 g)
    (R : RawL2 g → CanonicalCovectorJOriginal.RawL2 g)
    (Q : CanonicalCovectorJOriginal.PhysicalL2 g ≃ PhysicalL2 g)
    (F : PhysicalMap g),
  ∃ q : RawL2 g,
    FiberContract g ∧ RealizationLaws g hg A R Q F ∧
    (∀ z : ℂ, q.section z =
      if ‖z‖ ≤ (1 : ℝ) then liftReal z Complex.reCLM else 0) ∧
    ¬ Continuous (fun z : ℂ => q.section z (1 : ℂ)) ∧
    (∀ z : ℂ, (complexPair g z (q.section z) (q.section z)).re =
      if ‖z‖ ≤ (1 : ℝ) then 2 else 0) ∧
    0 < (∫ z, (complexPair g z (q.section z) (q.section z)).re
      ∂CanonicalCovectorJOriginal.volume g) ∧
    ‖rawClass g q‖ ^ 2 = (∫ z, (complexPair g z (q.section z) (q.section z)).re
      ∂CanonicalCovectorJOriginal.volume g) ∧
    0 < ‖rawClass g q‖ ^ 2 ∧ rawClass g q ≠ 0 ∧
    ∃ u : CovectorL2 g, F u = rawClass g q ∧ u ≠ 0

/-- Its specialization is exactly the original complete consumer, including all maps. -/
theorem nonsmoothAt_whole_identity : NonsmoothAt (euclideanMetric (E := ℂ)) =
    NonsmoothFiniteMassConsumer := rfl

/-- The actual positive physical mass gives a nonzero class and native preimage. -/
theorem nonsmoothAt (g : SmoothRiemannianMetric 𝓘(ℝ, ℂ) ℂ)
    (hg : CanonicalCovectorJOriginal.IsKahler g) (q : RawL2 g)
    (hsection : ∀ z : ℂ, q.section z =
      if ‖z‖ ≤ (1 : ℝ) then liftReal z Complex.reCLM else 0)
    (hjump : ¬ Continuous (fun z : ℂ => q.section z (1 : ℂ)))
    (hpair : ∀ z : ℂ, (complexPair g z (q.section z) (q.section z)).re =
      if ‖z‖ ≤ (1 : ℝ) then 2 else 0)
    (hp : 0 < (∫ z, (complexPair g z (q.section z) (q.section z)).re
      ∂CanonicalCovectorJOriginal.volume g)) : NonsmoothAt g := by
  have hm := model_realization_from_kahler% g and hg
  let qN := hm.choose
  let := qN
  have hm1 := hm.choose_spec
  let qI := hm1.choose
  let := qI
  have hm2 := hm1.choose_spec
  let A := hm2.choose
  have hm3 := hm2.choose_spec
  let R := hm3.choose
  have hm4 := hm3.choose_spec
  let Q := hm4.choose
  have hm5 := hm4.choose_spec
  let F := hm5.choose
  have hm6 := hm5.choose_spec
  let B := hm6.choose
  have hm7 := hm6.choose_spec
  let C := hm7.choose
  have hm8 := hm7.choose_spec
  let H := hm8.choose
  have hm9 := hm8.choose_spec
  let gI := hm9.choose
  let := gI
  have hm10 := hm9.choose_spec
  let K := hm10.choose
  have hm11 := hm10.choose_spec
  let P := hm11.choose
  have hm12 := hm11.choose_spec
  have hFiber := hm12.1
  have hR := hm12.2.1
  have hD := hm12.2.2.1
  have hA := hm12.2.2.2.1
  have hG := hm12.2.2.2.2.1
  have hL : L2Laws g hg Q F := hR.2.1
  have hmass := raw_mass_explicit%[g, hg, qN, qI, Q, F, hL, q, hp]
  have hn := hmass.1
  have hnormpos := hmass.2.1
  have hne := hmass.2.2.1
  have hu' := hmass.2.2.2
  have ht := assemble_and%[hFiber, hR, hsection,
    hjump, hpair,
    hp, hn, hnormpos, hne, hu']
  exact assemble_exists%[hg, qN, qI, A, R, Q, F, q] using ht

/-- The actual discontinuous disk covector supplies every geometric and measure input. -/
theorem nonsmoothFiniteMassConsumer : NonsmoothFiniteMassConsumer := by
  exact nonsmoothAt _ CanonicalKahlerPotential.euclideanPlane_isKahler
    PhysicalComplexCovectorDisk.disk PhysicalComplexCovectorDisk.disk_section
    PhysicalComplexCovectorDisk.disk_not_continuous PhysicalComplexCovectorDisk.disk_pair
    PhysicalComplexCovectorDisk.disk_integral_pos
end DifferentialGeometry.ComplexDifferential.PhysicalComplexCovectorModels

end


noncomputable section
open Bundle Filter Manifold MeasureTheory Set DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Riemannian.Forms
open DifferentialGeometry.Geometry.Riemannian.Forms.Minimal
open scoped Manifold ContDiff Topology InnerProductSpace RealInnerProductSpace
namespace DifferentialGeometry.ComplexDifferential.PhysicalComplexCovectorModels
open PhysicalComplexCovectorOriginal PhysicalComplexCovectorProof
attribute [local instance] normedAddCommGroupTangentSpace normedSpaceTangentSpace
/-- A real-linear intertwiner carries negative half of J to negative i over two. -/
theorem half_J_image {V W : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup W] [Module ℝ W] [Module ℂ W]
    (K : V →ₗ[ℝ] W) (H : V → V)
    (hJ : ∀ u, K (H u) = Complex.I • K u)
    (hr : ∀ (t : ℝ) (w : W), (t : ℂ) • w = t • w) (u : V) :
    K ((-(1 / 2) : ℝ) • H u) = (-(Complex.I / 2)) • K u := by
  rw [K.map_smul, hJ, ← hr, smul_smul]
  congr 1
  push_cast
  ring

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
  [T2Space M] [SigmaCompactSpace M]
/-- The real manifold structure inherited from the original complex atlas. -/
local instance normalizationRealManifold : IsManifold 𝓘(ℝ, E) ∞ M := ComplexManifold.realIsManifold
variable (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (hg : CanonicalCovectorJOriginal.IsKahler g)
  [NormedAddCommGroup (PhysicalL2 g)] [InnerProductSpace ℂ (PhysicalL2 g)]
  (F : PhysicalMap g) (B : CoreMaps g)
  (C : CanonicalMinimalHodgeJOriginal.Core (E := E) (M := M) →ₗ[ℝ]
    CanonicalMinimalHodgeJOriginal.Core (E := E) (M := M))
  (H : graphDomain B ≃ₗᵢ[ℝ] graphDomain B)
  [InnerProductSpace ℂ (complexGraphDomain B)]
  (K : graphDomain B ≃L[ℝ] complexGraphDomain B)
  (P : complexGraphDomain B →L[ℂ] PhysicalL2 g)

/-- The actual compact rotation intertwines its negative half with complex scalar multiplication. -/
theorem core_half_graph_image (hA : CanonicalMinimalHodgeJOriginal.ActionContract g hg B C H)
    (hG : GraphLaws g F B C H K P)
    (a : CanonicalMinimalHodgeJOriginal.Core (E := E) (M := M)) :
    K (coreInclusion B ((-(1 / 2) : ℝ) • C a)) =
      (-(Complex.I / 2) : ℂ) • K (coreInclusion B a) := by
  have hc := (coreInclusion B).map_smul (-(1 / 2) : ℝ) (C a)
  have hr := congrArg (fun u : graphDomain B => (-(1 / 2) : ℝ) • u) (hA.2.1.1 a).symm
  have hk := congrArg K (hc.trans hr)
  have hh := half_J_image K.toLinearEquiv.toLinearMap H.toLinearEquiv.toFun
    hG.2.2.2.2.2.2.1 hG.2.2.2.1 (coreInclusion B a)
  exact hk.trans hh

/-- The literal complex graph energy scales by a quarter for negative half J. -/
theorem core_half_complex_energy
    (hA : CanonicalMinimalHodgeJOriginal.ActionContract g hg B C H)
    (hG : GraphLaws g F B C H K P)
    (a : CanonicalMinimalHodgeJOriginal.Core (E := E) (M := M)) :
    complexGraphEnergy B (K (coreInclusion B ((-(1 / 2) : ℝ) • C a)))
        (K (coreInclusion B ((-(1 / 2) : ℝ) • C a))) =
      (1 / 4 : ℂ) * complexGraphEnergy B (K (coreInclusion B a)) (K (coreInclusion B a)) := by
  have hk := core_half_graph_image g hg F B C H K P hA hG a
  rw [hk, hG.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hG.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
  have hs : star (-(Complex.I / 2) : ℂ) = Complex.I / 2 := by simp; ring
  rw [hs]
  ring_nf
  simp only [Complex.I_sq]
  ring

end DifferentialGeometry.ComplexDifferential.PhysicalComplexCovectorModels

end


noncomputable section
open Bundle Filter Manifold MeasureTheory Set DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Riemannian.Forms
open DifferentialGeometry.Geometry.Riemannian.Forms.Minimal
open scoped Manifold ContDiff Topology InnerProductSpace
namespace DifferentialGeometry.ComplexDifferential.PhysicalComplexCovectorModels
open PhysicalComplexCovectorOriginal PhysicalComplexCovectorProof
open private plane_real_inner from RicciFlow.Analysis.Complex.CurvedHolomorphicMapEnergy
attribute [local instance] normedAddCommGroupTangentSpace normedSpaceTangentSpace

/-- The same nonzero-Hessian compact scalar has zero first dC coordinate at the test point. -/
theorem compactQuadratic_dc_one :
    asCovector (ComplexManifold.canonicalDC CanonicalMinimalHodgeJConsumers.compactQuadratic)
      (1 / 4 : ℂ) (1 : ℂ) = 0 := by
  change ComplexManifold.canonicalDC CanonicalMinimalHodgeJConsumers.compactQuadratic
    (1 / 4 : ℂ) (fun _ => (1 : ℂ)) = _
  have hv : (fun _ : Fin 1 => (1 : ℂ)) = ![(1 : ℂ)] := by ext i; fin_cases i; rfl
  rw [hv]
  erw [ComplexManifold.canonicalDC_apply]
  rw [CurvedMapEnergy.mvfderiv_congr_germ
    (CanonicalMinimalHodgeJConsumers.compactQuadratic_germ (1 / 4 : ℂ) (by norm_num))]
  erw [CanonicalKahlerPotential.quadraticPotential_mvfderiv, CanonicalKahler.canonicalJ_model]
  norm_num [plane_real_inner]

/-- The geometric lift evaluated on the first real vector. -/
theorem model_lift_one (z : ℂ) (a : ℂ →L[ℝ] ℝ) :
    liftReal z a (1 : ℂ) = (a 1 : ℂ) - Complex.I * (a Complex.I : ℂ) := by
  change (a 1 : ℂ) - Complex.I *
    (a (ComplexManifold.canonicalRealTangentJ z (1 : ℂ)) : ℂ) = _
  rw [CanonicalMinimalHodgeJConsumers.modelJ_one]

/-- The same lift evaluated on the second real vector. -/
theorem model_lift_I (z : ℂ) (a : ℂ →L[ℝ] ℝ) :
    liftReal z a Complex.I = (a Complex.I : ℂ) + Complex.I * (a 1 : ℂ) := by
  change (a Complex.I : ℂ) - Complex.I *
    (a (ComplexManifold.canonicalRealTangentJ z Complex.I) : ℂ) = _
  rw [CanonicalMinimalHodgeJConsumers.modelJ_I, map_neg, Complex.ofReal_neg,
    mul_neg, sub_neg_eq_add]

/-- Concrete lift values separated from the actual quotient and graph dictionaries. -/
theorem model_lift_eighth (a : ℂ →L[ℝ] ℝ) (hI : a Complex.I = 1 / 8) (h1 : a 1 = 0) :
    liftReal (1 / 4 : ℂ) a Complex.I = (1 / 8 : ℂ) ∧
      liftReal (1 / 4 : ℂ) a (1 : ℂ) = -(Complex.I / 8) := by
  constructor
  · rw [model_lift_I, hI, h1]
    norm_num
  · rw [model_lift_one, hI, h1]
    norm_num
    ring

/-- The actual lifted negative half core rotation has the required raw pointwise sign. -/
theorem core_half_lift (g : SmoothRiemannianMetric 𝓘(ℝ, ℂ) ℂ)
    (hg : CanonicalCovectorJOriginal.IsKahler g) (B : CoreMaps g)
    (C : CanonicalMinimalHodgeJOriginal.Core (E := ℂ) (M := ℂ) →ₗ[ℝ]
      CanonicalMinimalHodgeJOriginal.Core (E := ℂ) (M := ℂ))
    (H : graphDomain B ≃ₗᵢ[ℝ] graphDomain B)
    (hA : CanonicalMinimalHodgeJOriginal.ActionContract g hg B C H)
    (α : CanonicalMinimalHodgeJOriginal.Core (E := ℂ) (M := ℂ)) (z : ℂ) :
    liftReal z (asCovector (((-(1 / 2) : ℝ) • C α).val) z) =
      (-(Complex.I / 2)) • liftReal z (asCovector α.val z) := by
  change liftReal z ((-(1 / 2) : ℝ) • asCovector (C α).val z) = _
  rw [liftReal_smul, hA.1.1, liftReal_jstar, smul_smul]
  congr 1
  push_cast
  ring

/-- Pointwise lift rotation uses only the actual two raw representatives and compact action. -/
theorem dc_raw_model_rotation (g : SmoothRiemannianMetric 𝓘(ℝ, ℂ) ℂ)
    (hg : CanonicalCovectorJOriginal.IsKahler g) (B : CoreMaps g)
    (C : CanonicalMinimalHodgeJOriginal.Core (E := ℂ) (M := ℂ) →ₗ[ℝ]
      CanonicalMinimalHodgeJOriginal.Core (E := ℂ) (M := ℂ))
    (H : graphDomain B ≃ₗᵢ[ℝ] graphDomain B)
    (hA : CanonicalMinimalHodgeJOriginal.ActionContract g hg B C H)
    (α : CanonicalMinimalHodgeJOriginal.Core (E := ℂ) (M := ℂ))
    (q q' : RawL2 g)
    (hq : ∀ z, q.section z = liftReal z (asCovector α.val z))
    (hq' : ∀ z, q'.section z =
      liftReal z (asCovector (((-(1 / 2) : ℝ) • C α).val) z)) :
    ∀ z, q'.section z = (-(Complex.I / 2)) • q.section z := by
  intro z
  rw [hq', hq]
  exact core_half_lift g hg B C H hA α z

/-- Literal dC values are determined before any quotient or graph dictionaries. -/
theorem dc_raw_model_values (g : SmoothRiemannianMetric 𝓘(ℝ, ℂ) ℂ)
    (β : CanonicalMinimalHodgeJOriginal.Core (E := ℂ) (M := ℂ))
    (hβ : β.val = ComplexManifold.canonicalDC CanonicalMinimalHodgeJConsumers.compactQuadratic)
    (q' : RawL2 g) (hq' : ∀ z, q'.section z = liftReal z (asCovector β.val z)) :
    q'.section (1 / 4 : ℂ) Complex.I = (1 / 8 : ℂ) ∧
      q'.section (1 / 4 : ℂ) (1 : ℂ) = -(Complex.I / 8) := by
  have hβI : asCovector β.val (1 / 4 : ℂ) Complex.I = 1 / 8 := by
    rw [hβ]
    exact CanonicalMinimalHodgeJConsumers.compactQuadratic_dc
  have hβone : asCovector β.val (1 / 4 : ℂ) (1 : ℂ) = 0 := by
    rw [hβ]
    exact compactQuadratic_dc_one
  have hv := model_lift_eighth (asCovector β.val (1 / 4 : ℂ)) hβI hβone
  constructor
  · rw [hq']
    exact hv.1
  · rw [hq']
    exact hv.2

open Lean Elab Term in
/-- Reuse the exact original graph context in a checked theorem application. -/
elab "core_witness_explicit%[" xs:term,* "]" : term => do
  let args ← xs.getElems.mapM (fun t => elabTerm t none)
  unless args.size == 12 do throwError "incomplete explicit argument list"
  let ty ← Meta.inferType args[10]!
  let .const name levels := ty.getAppFn | throwError "expected native graph laws"
  unless name == ``PhysicalComplexCovectorOriginal.GraphLaws do
    throwError "expected original GraphLaws"
  let mut contextArgs : Array Expr := #[]
  let mut found := false
  for a in ty.getAppArgs do
    if a == args[0]! then
      found := true
      break
    contextArgs := contextArgs.push a
  unless found do throwError "metric parameter absent from native graph type"
  return mkAppN (mkConst ``core_complex_witness levels) (contextArgs ++ args)

open Lean Elab Term in
/-- Reuse the exact original graph context in a checked theorem application. -/
elab "core_energy_explicit%[" xs:term,* "]" : term => do
  let args ← xs.getElems.mapM (fun t => elabTerm t none)
  unless args.size == 15 do throwError "incomplete explicit argument list"
  let ty ← Meta.inferType args[13]!
  let .const name levels := ty.getAppFn | throwError "expected native graph laws"
  unless name == ``PhysicalComplexCovectorOriginal.GraphLaws do
    throwError "expected original GraphLaws"
  let mut contextArgs : Array Expr := #[]
  let mut found := false
  for a in ty.getAppArgs do
    if a == args[0]! then
      found := true
      break
    contextArgs := contextArgs.push a
  unless found do throwError "metric parameter absent from native graph type"
  return mkAppN (mkConst ``core_energy_factor levels) (contextArgs ++ args)

open Lean Elab Term in
/-- Use the exact original graph context in the checked normalization theorem. -/
elab "core_half_graph_explicit%[" xs:term,* "]" : term => do
  let args ← xs.getElems.mapM (fun t => elabTerm t none)
  unless args.size == 14 do throwError "incomplete explicit argument list"
  let ty ← Meta.inferType args[12]!
  let .const name levels := ty.getAppFn | throwError "expected native graph laws"
  unless name == ``PhysicalComplexCovectorOriginal.GraphLaws do
    throwError "expected original GraphLaws"
  let mut contextArgs : Array Expr := #[]
  let mut found := false
  for a in ty.getAppArgs do
    if a == args[0]! then
      found := true
      break
    contextArgs := contextArgs.push a
  unless found do throwError "metric parameter absent from native graph type"
  return mkAppN (mkConst ``core_half_graph_image levels) (contextArgs ++ args)

open Lean Elab Term in
/-- Use the exact original graph context in the checked normalization theorem. -/
elab "core_half_energy_explicit%[" xs:term,* "]" : term => do
  let args ← xs.getElems.mapM (fun t => elabTerm t none)
  unless args.size == 14 do throwError "incomplete explicit argument list"
  let ty ← Meta.inferType args[12]!
  let .const name levels := ty.getAppFn | throwError "expected native graph laws"
  unless name == ``PhysicalComplexCovectorOriginal.GraphLaws do
    throwError "expected original GraphLaws"
  let mut contextArgs : Array Expr := #[]
  let mut found := false
  for a in ty.getAppArgs do
    if a == args[0]! then
      found := true
      break
    contextArgs := contextArgs.push a
  unless found do throwError "metric parameter absent from native graph type"
  return mkAppN (mkConst ``core_half_complex_energy levels) (contextArgs ++ args)

/-- Transfer a scalar identity through the SAME complex-linear mass map. -/
theorem linear_mass_relation (V W : Type*) [TopologicalSpace V] [AddCommMonoid V]
    [Module ℂ V] [TopologicalSpace W] [AddCommMonoid W] [Module ℂ W]
    (P : V →L[ℂ] W) (z : ℂ) (u v : V) (a b : W)
    (hp : P u = a) (hq : P v = b) (h : v = z • u) : b = z • a :=
  hq.symm.trans ((congrArg P h).trans ((P.map_smul z u).trans
    (congrArg (fun w : W => z • w) hp)))

open Lean Elab Term in
/-- Reuse the exact actual map dictionaries and equality witnesses in the checked
linear-mass theorem. No graph or quotient scalar structure is resynthesized. -/
elab "linear_mass_explicit%[" pt:term "," zt:term "," hpt:term "," hqt:term ","
    ht:term "]" : term => do
  let p ← elabTerm pt none
  let z ← elabTerm zt none
  let hp ← elabTerm hpt none
  let hq ← elabTerm hqt none
  let h ← elabTerm ht none
  let ty ← Meta.inferType p
  unless ty.getAppFn.constName? == some ``ContinuousLinearMap do
    throwError "expected actual continuous linear map"
  let a := ty.getAppArgs
  unless a.size == 13 do throwError "unexpected continuous linear map parameter count"
  let tp ← Meta.inferType hp
  let tq ← Meta.inferType hq
  unless tp.getAppFn.constName? == some ``Eq && tq.getAppFn.constName? == some ``Eq do
    throwError "expected exact mass equalities"
  let xp := tp.getAppArgs
  let xq := tq.getAppArgs
  let vLevel ← Meta.getDecLevel a[5]!
  let wLevel ← Meta.getDecLevel a[8]!
  let fn := Lean.mkConst ``linear_mass_relation [vLevel, wLevel]
  return mkAppN fn #[a[5]!, a[8]!, a[6]!, a[7]!, a[11]!, a[9]!, a[10]!, a[12]!,
    p, z, xp[1]!.getAppArgs.back!, xq[1]!.getAppArgs.back!, xp[2]!, xq[2]!, hp, hq, h]

/-- The literal dC consumer tail at arbitrary produced physical dictionaries and graph maps. -/
def DCTailType : Prop :=
  ∀ (g : SmoothRiemannianMetric 𝓘(ℝ, ℂ) ℂ)
    (hg : CanonicalCovectorJOriginal.IsKahler g)
    [NormedAddCommGroup (PhysicalL2 g)] [InnerProductSpace ℂ (PhysicalL2 g)]
    (F : PhysicalMap g) (B : CoreMaps g)
    (C : CanonicalMinimalHodgeJOriginal.Core (E := ℂ) (M := ℂ) →ₗ[ℝ]
      CanonicalMinimalHodgeJOriginal.Core (E := ℂ) (M := ℂ))
    (H : graphDomain B ≃ₗᵢ[ℝ] graphDomain B)
    [InnerProductSpace ℂ (complexGraphDomain B)]
    (K : graphDomain B ≃L[ℝ] complexGraphDomain B)
    (P : complexGraphDomain B →L[ℂ] PhysicalL2 g)
    (_hD : CanonicalMinimalHodgeJOriginal.PhysicalData B)
    (_hA : CanonicalMinimalHodgeJOriginal.ActionContract g hg B C H)
    (_hG : GraphLaws g F B C H K P)
    (_hEnergy : 0 < coreEnergy g CanonicalMinimalHodgeJConsumers.quadraticCore.val
      CanonicalMinimalHodgeJConsumers.quadraticCore.val),
    ∃ (f : C^∞⟮𝓘(ℝ, ℂ), ℂ; ℝ⟯)
      (α β : CanonicalMinimalHodgeJOriginal.Core (E := ℂ) (M := ℂ)) (q q' : RawL2 g),
      DCCompactScalarConsumerTail g B C K P f α β q q'

/-- The literal fixed scalar calculation with its two produced raw representatives. -/
def DCFixedTailType : Prop :=
  ∀ (g : SmoothRiemannianMetric 𝓘(ℝ, ℂ) ℂ)
    (hg : CanonicalCovectorJOriginal.IsKahler g)
    [NormedAddCommGroup (PhysicalL2 g)] [InnerProductSpace ℂ (PhysicalL2 g)]
    (F : PhysicalMap g) (B : CoreMaps g)
    (C : CanonicalMinimalHodgeJOriginal.Core (E := ℂ) (M := ℂ) →ₗ[ℝ]
      CanonicalMinimalHodgeJOriginal.Core (E := ℂ) (M := ℂ))
    (H : graphDomain B ≃ₗᵢ[ℝ] graphDomain B)
    [InnerProductSpace ℂ (complexGraphDomain B)]
    (K : graphDomain B ≃L[ℝ] complexGraphDomain B)
    (P : complexGraphDomain B →L[ℂ] PhysicalL2 g)
    (_hD : CanonicalMinimalHodgeJOriginal.PhysicalData B)
    (_hA : CanonicalMinimalHodgeJOriginal.ActionContract g hg B C H)
    (_hG : GraphLaws g F B C H K P)
    (_hEnergy : 0 < coreEnergy g CanonicalMinimalHodgeJConsumers.quadraticCore.val
      CanonicalMinimalHodgeJConsumers.quadraticCore.val),
    ∀ (q q' : RawL2 g),
      (∀ z, q.section z = liftReal z
        (asCovector CanonicalMinimalHodgeJConsumers.quadraticCore.val z)) →
      (∀ z, q'.section z = liftReal z
        (asCovector (((-(1 / 2) : ℝ) • C CanonicalMinimalHodgeJConsumers.quadraticCore).val) z)) →
      P (K (coreInclusion B CanonicalMinimalHodgeJConsumers.quadraticCore)) = rawClass g q →
      P (K (coreInclusion B ((-(1 / 2) : ℝ) • C CanonicalMinimalHodgeJConsumers.quadraticCore))) =
        rawClass g q' →
      DCCompactScalarConsumerTail g B C K P
        CanonicalMinimalHodgeJConsumers.compactQuadratic
        CanonicalMinimalHodgeJConsumers.quadraticCore
        ((-(1 / 2) : ℝ) • C CanonicalMinimalHodgeJConsumers.quadraticCore) q q'

/-- The actual negative-half J profile supplies the full literal dC tail. -/
theorem dc_fixed_tail : DCFixedTailType := by
  intro g hg qN qI F B C H gI K P hD hA hG hEnergy q q' hq hq' hpα hpβ
  let := qN
  let := qI
  let := gI
  let : Module ℂ (complexGraphDomain B) := gI.toNormedSpace.toModule
  let : Module ℂ (PhysicalL2 g) := qI.toNormedSpace.toModule
  let f := CanonicalMinimalHodgeJConsumers.compactQuadratic
  let α := CanonicalMinimalHodgeJConsumers.quadraticCore
  let β := (-(1 / 2) : ℝ) • C α
  have hβ : β.val = ComplexManifold.canonicalDC f :=
    CanonicalMinimalHodgeJConsumers.dc_core_identity g hg B C H hA f α rfl
  have hpoint := dc_raw_model_rotation g hg B C H hA α q q' hq hq'
  have hKβ := core_half_graph_explicit%[g, hg, qN, qI, F, B, C, H, gI, K, P, hA, hG, α]
  have hclasses := linear_mass_explicit%[P, (-(Complex.I / 2) : ℂ), hpα, hpβ, hKβ]
  have hvalues := dc_raw_model_values g β hβ q' hq'
  have heα := core_energy_explicit%[g, hg, qN, qI, F, B, C, H, gI, K, P, hD, hA, hG, α]
  have hepos := hEnergy
  have hpos := (positive_factor_real _ _ heα hepos).2
  have henergyQuarter := core_half_energy_explicit%[g, hg, qN, qI, F, B, C, H, gI, K, P, hA, hG, α]
  have ht := assemble_and%[
    CanonicalMinimalHodgeJConsumers.compactQuadratic_support,
    CanonicalMinimalHodgeJConsumers.compactQuadratic_norm_near,
    (show α.val = DifferentialForm.exteriorDerivative (DifferentialForm.ofFunctionMap f) from rfl),
    hβ, CanonicalMinimalHodgeJConsumers.core_half_identity (C α), hq, hq', hpoint,
    hpα, hpβ, hclasses, hKβ, hvalues.1, hvalues.2, hepos, hpos, henergyQuarter]
  exact ht
open Lean Elab Term in
/-- Apply the fixed raw-witness calculation using the unchanged original dictionaries. -/
elab "dc_fixed_tail_explicit%[" xs:term,* "]" : term => do
  let args ← xs.getElems.mapM (fun t => elabTerm t none)
  return mkAppN (mkConst ``dc_fixed_tail) args

/-- Produce both raw representatives before the complete fixed scalar calculation. -/
theorem dc_tail : DCTailType := by
  intro g hg qN qI F B C H gI K P hD hA hG hEnergy
  let α := CanonicalMinimalHodgeJConsumers.quadraticCore
  let β := (-(1 / 2) : ℝ) • C α
  have hwα := core_witness_explicit%[g, qN, qI, F, B, C, H, gI, K, P, hG, α]
  have hwβ := core_witness_explicit%[g, qN, qI, F, B, C, H, gI, K, P, hG, β]
  let q := hwα.choose_spec.choose
  let q' := hwβ.choose_spec.choose
  have hsα := hwα.choose_spec.choose_spec
  have hsβ := hwβ.choose_spec.choose_spec
  have hq := hsα.2.2.1
  have hq' := hsβ.2.2.1
  have hpα := hsα.2.2.2.2.1.trans hsα.2.2.2.2.2
  have hpβ := hsβ.2.2.2.2.1.trans hsβ.2.2.2.2.2
  have ht := dc_fixed_tail_explicit%[g, hg, qN, qI, F, B, C, H, gI, K, P,
    hD, hA, hG, hEnergy, q, q', hq, hq', hpα, hpβ]
  exact assemble_exists%[CanonicalMinimalHodgeJConsumers.compactQuadratic, α, β, q, q'] using ht
open Lean Elab Term in
/-- Apply the complete proved dC tail with explicit original dictionaries and maps. -/
elab "dc_tail_explicit%[" xs:term,* "]" : term => do
  let args ← xs.getElems.mapM (fun t => elabTerm t none)
  return mkAppN (Lean.mkConst ``dc_tail) args

/-- Attach the dC witnesses to the same complete physical realization. -/
theorem dcAtConsumer (g : SmoothRiemannianMetric 𝓘(ℝ, ℂ) ℂ)
    (hg : CanonicalCovectorJOriginal.IsKahler g)
    (hEnergy : 0 < coreEnergy g CanonicalMinimalHodgeJConsumers.quadraticCore.val
      CanonicalMinimalHodgeJConsumers.quadraticCore.val) : DCCompactScalarConsumerAt g := by
  have hm := model_realization_from_kahler% g and hg
  let qN := hm.choose
  let := qN
  have hm1 := hm.choose_spec
  let qI := hm1.choose
  let := qI
  have hm2 := hm1.choose_spec
  let A := hm2.choose
  have hm3 := hm2.choose_spec
  let R := hm3.choose
  have hm4 := hm3.choose_spec
  let Q := hm4.choose
  have hm5 := hm4.choose_spec
  let F := hm5.choose
  have hm6 := hm5.choose_spec
  let B := hm6.choose
  have hm7 := hm6.choose_spec
  let C := hm7.choose
  have hm8 := hm7.choose_spec
  let H := hm8.choose
  have hm9 := hm8.choose_spec
  let gI := hm9.choose
  let := gI
  have hm10 := hm9.choose_spec
  let K := hm10.choose
  have hm11 := hm10.choose_spec
  let P := hm11.choose
  have hm12 := hm11.choose_spec
  have hFiber := hm12.1
  have hR := hm12.2.1
  have hD := hm12.2.2.1
  have hA := hm12.2.2.2.1
  have hG : GraphLaws g F B C H K P := hm12.2.2.2.2.1
  have hx := dc_tail_explicit%[g, hg, qN, qI, F, B, C, H, gI, K, P, hD, hA, hG, hEnergy]
  let f := hx.choose
  have h1 := hx.choose_spec
  let α := h1.choose
  have h2 := h1.choose_spec
  let β := h2.choose
  have h3 := h2.choose_spec
  let q := h3.choose
  have h4 := h3.choose_spec
  let q' := h4.choose
  have ht := h4.choose_spec
  have hw := assemble_and%[hFiber, hR, hD, hA, hG, ht]
  exact assemble_exists%[hg, qN, qI, A, R, Q, F, B, C, H, gI, K, P, f, α, β, q, q'] using hw

/-- The same compact Euclidean scalar supplies the strictly positive energy. -/
theorem dcCompactScalarConsumer : DCCompactScalarConsumer :=
  dcAtConsumer _ CanonicalKahlerPotential.euclideanPlane_isKahler
    CanonicalMinimalHodgeJConsumers.quadraticCore_energy_pos
end DifferentialGeometry.ComplexDifferential.PhysicalComplexCovectorModels

end

namespace DifferentialGeometry.ComplexDifferential.PhysicalComplexCovectorModels
universe u v
open PhysicalComplexCovectorOriginal
/-- All six genuine models share the approved physical conventions and actual domains. -/
theorem consumerContract : ConsumerContract :=
  ⟨flatCompactConsumer, curvedProductConsumer, nonsmoothFiniteMassConsumer,
    dcCompactScalarConsumer, zeroDimensionConsumer, emptyConsumer⟩
/-- Entire original geometric and six-model family over the single public construction. -/
theorem fullContract : FullContract.{u,v} :=
  ⟨PhysicalComplexCovectorProof.geometricFamily, consumerContract⟩
end DifferentialGeometry.ComplexDifferential.PhysicalComplexCovectorModels
