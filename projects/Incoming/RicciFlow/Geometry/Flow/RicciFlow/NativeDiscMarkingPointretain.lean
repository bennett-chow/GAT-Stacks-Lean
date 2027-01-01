/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointnormalcurve

/-! # The same marked heat limit on retained Zariski opens -/
noncomputable section
open Set Filter MeasureTheory ContinuousAlternatingMap Manifold Bundle
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.ComplexDifferential.ClosedForm
open DifferentialGeometry.ComplexDifferential.Kahler
open DifferentialGeometry.ComplexDifferential.Semipositive
open DifferentialGeometry.ComplexDifferential.DivisorNormal
open DifferentialGeometry.ComplexDifferential.CoordinateLog
open DifferentialGeometry.ComplexDifferential.CoordinateCrossing
open ComplexManifold ComplexManifold.PotentialCurrent
open ComplexManifold.PotentialCurrent.PositivityStokes
namespace DifferentialGeometry.PDE.RicciFlow

open CategoryTheory AlgebraicGeometry

open DifferentialGeometry.Integral.Measure
attribute [local instance] ComplexManifold.realIsManifold

open FCapacityPotentialRicciFlow FCapacityPotentialRicciFlowProof

open DifferentialGeometry.Geometry.Curvature

open DifferentialGeometry.Geometry.Riemannian UniformSpace

open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open scoped BoundedContinuousFunction

open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry
open DifferentialGeometry.ComplexDifferential.KahlerDirichletHessian

open DifferentialGeometry.Geometry.VectorField

open FCapacityCanonicalApproximation

open HomogeneousLocalization

/-- For each scheme open, take its actual complex inverse image.
Intrinsic distance and physical volume are unchanged for every smooth
metric. The marked limit uses the original proper heat gaps. -/
def nativeDiscPointRetained {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    [FiniteDimensional ℂ F] {Y : Type*} [TopologicalSpace Y] [ChartedSpace F Y]
    [IsManifold 𝓘(ℂ, F) ∞ Y] [T2Space Y] [SigmaCompactSpace Y]
    {X : Scheme.{0}} (m : Y → X) {N : Type*} [TopologicalSpace N] (q : Y → N)
    (h : SmoothRiemannianMetric 𝓘(ℝ, F) Y) (T : ℝ) (G : ℝ → N → N → ℝ) : Prop :=
  ∀ O : X.Opens, ∃ Ω : TopologicalSpace.Opens Y,
    (∀ y, y ∈ Ω ↔ m y ∈ O) ∧
    ∀ [Nonempty Ω] [PreconnectedSpace Ω],
    let : LocallyCompactSpace Y := Manifold.locallyCompact_of_finiteDimensional 𝓘(ℝ, F)
    let : LocallyCompactSpace Ω := Manifold.locallyCompact_of_finiteDimensional 𝓘(ℝ, F)
    letI : SigmaCompactSpace Ω := isSigmaCompact_iff_sigmaCompactSpace.mp
      (Geometry.isSigmaCompact_of_isOpen 𝓘(ℝ, F) Ω.isOpen)
    let i := (Subtype.val : Ω → Y)
    DenseRange i ∧
    (∀ g : SmoothRiemannianMetric 𝓘(ℝ, F) Y,
      letI : MeasurableSpace Y := borel Y
      letI : BorelSpace Y := ⟨rfl⟩
      letI : MeasurableSpace Ω := borel Ω
      letI : BorelSpace Ω := ⟨rfl⟩
      (∀ x y : Ω, riemannianEDistOf (g.restrictOpen Ω) x y = riemannianEDistOf g (i x) (i y)) ∧
      MeasurePreserving i
        (riemannianVolumeMeasure 𝓘(ℝ, F) Ω (g.restrictOpen Ω))
        (riemannianVolumeMeasure 𝓘(ℝ, F) Y g)) ∧
    let : PseudoMetricSpace Ω := (h.restrictOpen Ω).toPseudoMetricSpace
    nativeDiscMarkedLimit (fun y : Ω => (y : UniformSpace.Completion Ω)) (q ∘ i) T G

/-- Retain any nonempty connected Zariski open selected by a scheme
morphism. The output does not require constructing new heat kernels. -/
def nativeDiscMarkingPointretainContract : Prop :=
  ∀ {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    {Y : Type*} [TopologicalSpace Y] [ChartedSpace F Y] [IsManifold 𝓘(ℂ, F) ∞ Y]
    [SigmaCompactSpace Y] [T2Space Y] [PreconnectedSpace Y]
    {X X' : Scheme.{0}} (p : X ⟶ X') (m : Y → X) (ε : ∀ y, X.presheaf.stalk (m y) →+* ℂ)
    [∀ y, IsLocalHom (ε y)] {N : Type*} [TopologicalSpace N] [T2Space N]
    (q : Y → N) (h : SmoothRiemannianMetric 𝓘(ℝ, F) Y) (T : ℝ) (G : ℝ → N → N → ℝ),
    nativeDiscPointSections F m ε → 0 < T →
    (let : LocallyCompactSpace Y := Manifold.locallyCompact_of_finiteDimensional 𝓘(ℝ, F)
     let : PseudoMetricSpace Y := h.toPseudoMetricSpace
     nativeDiscMarkedLimit (fun y : Y => (y : UniformSpace.Completion Y)) q T G) →
    nativeDiscPointRetained (fun y => p (m y)) q h T G

private lemma retain_principal {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {Y : Type*} [TopologicalSpace Y] [ChartedSpace F Y] [IsManifold 𝓘(ℂ, F) ∞ Y]
    {X : Scheme.{0}} (m : Y → X) (ε : ∀ y, X.presheaf.stalk (m y) →+* ℂ)
    [∀ y, IsLocalHom (ε y)] (hs : nativeDiscPointSections F m ε) (O : X.Opens) :
    nativeDiscPrincipalRange F (m ⁻¹' (O : Set X)) := by
  intro p c z hz
  obtain ⟨_, ⟨U, hu, rfl⟩, hm, -⟩ := X.isBasis_affineOpens.exists_subset_of_mem_open
    (mem_univ (m (c.symm z))) isOpen_univ
  let D := c.target ∩ c.symm ⁻¹' (m ⁻¹' (U : Set X))
  have hd : IsOpen D := c.isOpen_inter_preimage_symm (U.isOpen.preimage hs.1.1)
  refine ⟨D, hd.mem_nhds ⟨hz, hm⟩, ?_⟩
  intro x hx hxO
  obtain ⟨a, ha, hax⟩ := hu.exists_basicOpen_le (⟨m (c.symm x), hxO⟩ : O) hx.2
  obtain ⟨E, -, he⟩ := hs.1.2 U (c.symm x) hx.2
  let f := fun y => E y a
  have hit (y : F) (hy : y ∈ D) : f (c.symm y) ≠ 0 ↔ m (c.symm y) ∈ X.basicOpen a := by
    rw [X.mem_basicOpen a _ hy.2, ← isUnit_map_iff (ε (c.symm y)), isUnit_iff_ne_zero]
    rw [← he]
  refine ⟨f ∘ c.symm, (hit x hx).mpr hax, ?_⟩
  intro w hw
  have hf := hs.2 U (c.symm w) hw.2 a f (Eventually.of_forall fun y hy => he y hy a)
  have hc : c ∈ IsManifold.maximalAtlas 𝓘(ℂ, F) ∞ Y := IsManifold.chart_mem_maximalAtlas p
  exact ⟨(contMDiffAt_iff_contDiffAt.mp
    (hf.comp w (contMDiffAt_symm_of_mem_maximalAtlas hc hw.1))).differentiableAt (by simp),
    fun h => ha ((hit w hw).mp h)⟩

private lemma retain_gap {U Y : Type*} [PseudoMetricSpace U] [PseudoMetricSpace Y]
    {N : Type*} [TopologicalSpace N] [T2Space N] (i : U → Y) (hd : DenseRange i)
    (e : Completion U ≃ᵢ Completion Y)
    (he : ∀ x : U, e x = (i x : Completion Y))
    (q : Y → N) (T : ℝ) (G : ℝ → N → N → ℝ) (ht : 0 < T)
    (h : nativeDiscMarkedLimit (fun y : Y => (y : Completion Y)) q T G) :
    nativeDiscMarkedLimit (fun y : U => (y : Completion U)) (q ∘ i) T G := by
  obtain ⟨mark, hm, -, hu, -⟩ := h
  let j := fun x : U => (i x : Completion Y)
  have hj : DenseRange j :=
    Completion.denseRange_coe.comp hd (Completion.continuous_coe Y)
  have hu' : TendstoUniformly (fun s (p : N × N) => G s p.1 p.2)
      (fun p => dist (mark.symm p.1) (mark.symm p.2)) (𝓝[<] T) := hu
  exact native_disc_marking_fullgap j _ _ mark e.symm T (fun s x y => G s (mark x) (mark y))
    G ht hj (fun x => e.symm_apply_eq.mpr (he x).symm) (fun x => hm (i x))
    (by simp) (by simpa using hu')

/-- Local section witnesses give the same deletion theorem at every
clock. Only the terminal completion changes in the marked limit. -/
theorem native_disc_marking_pointretain : nativeDiscMarkingPointretainContract := by
  intro F _ _ _ Y _ _ _ _ _ _ X X' p m ε _ N _ _ q h T G hs ht hG O
  let U := p ⁻¹ᵁ O
  let Ω : TopologicalSpace.Opens Y := ⟨m ⁻¹' (U : Set X), U.isOpen.preimage hs.1.1⟩
  refine ⟨Ω, fun _ => Iff.rfl, ?_⟩
  intro ne pc ly lu
  let : SigmaCompactSpace Ω := isSigmaCompact_iff_sigmaCompactSpace.mp
    (Geometry.isSigmaCompact_of_isOpen 𝓘(ℝ, F) Ω.isOpen)
  let i := (Subtype.val : Ω → Y)
  have hp : nativeDiscPrincipalRange F (range i) := by
    rw [show range i = (Ω : Set Y) from Subtype.range_coe]
    exact retain_principal m ε hs U
  have hr (g : SmoothRiemannianMetric 𝓘(ℝ, F) Y) :=
    native_disc_marking_restore (g.restrictOpen Ω) g i
      (isLocalDiffeomorph_subtype_val Ω) Subtype.val_injective hp (by
        intro x v w
        rw [SmoothRiemannianMetric.restrictOpen_inner, mfderiv_subtype_val_apply,
          mfderiv_subtype_val_apply])
  obtain ⟨-, hd, -, -, e, he, -⟩ := hr h
  refine ⟨hd, fun g => ⟨fun x y => ((hr g).1 x y).symm, (hr g).2.2.2.1⟩, ?_⟩
  let : PseudoMetricSpace Y := h.toPseudoMetricSpace
  let : PseudoMetricSpace Ω := (h.restrictOpen Ω).toPseudoMetricSpace
  exact @retain_gap Ω Y (h.restrictOpen Ω).toPseudoMetricSpace h.toPseudoMetricSpace
    N _ _ i hd e he q T G ht hG

end DifferentialGeometry.PDE.RicciFlow
end
