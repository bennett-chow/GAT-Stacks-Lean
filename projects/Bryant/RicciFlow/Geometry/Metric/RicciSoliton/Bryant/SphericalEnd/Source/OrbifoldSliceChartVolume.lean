/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.OrbifoldNullFiber
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.FirstBlowupChartMetric
import RicciFlow.Geometry.Metric.OpenDistanceEmbedding

/-! # Intrinsic four-dimensional chart volume inside an isolated Riemannian orbifold -/
noncomputable section
open Set Filter Function MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Metric
open DifferentialGeometry.Geometry.Measure DifferentialGeometry.Integral.Measure
open RicciFlow.Analysis.Heat.SmoothKernel RicciFlow.Geometry
open scoped Manifold ContDiff ENNReal Topology
attribute [local instance 2] borelOf borelSpace_borelOf
namespace BryantOrbifold.RiemannianMetric
variable {X : Type*} [TopologicalSpace X] [T3Space X] [SecondCountableTopology X] {A : Atlas X}
  (g : RiemannianMetric A)
private local instance : LocallyCompactSpace A.regularOpen := ChartedSpace.locallyCompactSpace V _

/-- A four-dimensional smooth patch locally realizing the orbifold length distance
has exactly the canonical volume on its image. Isolated isotropy can be discarded
from both measures by their independently proved absence of atoms. -/
theorem volume_image_of_local_length {n : ℕ} (hn : n = 4) {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    [T2Space M] [SigmaCompactSpace M]
    (h : SmoothRiemannianMetric (𝓡 n) M) (j : M → X) (hc : Continuous j) (hi : Injective j)
    (hd : ∀ x, ∃ N ∈ 𝓝 x, ∀ a ∈ N, ∀ b ∈ N,
      g.lengthEDist (j a) (j b) = riemannianEDistOf h a b)
    {D : Set M} (hD : MeasurableSet D) :
    g.volume (j '' D) = riemannianVolumeMeasure (𝓡 n) M h D := by
  subst n
  let : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace V _
  let U : TopologicalSpace.Opens M :=
    ⟨j ⁻¹' (A.regularOpen : Set X),A.regularOpen.isOpen.preimage hc⟩
  let χ (x : U) : A.regularOpen := ⟨j x,x.property⟩
  let : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp (isSigmaCompact_of_isOpen
    model U.isOpen)
  let : MeasurableSpace U := borel _
  let : BorelSpace U := ⟨rfl⟩
  let : MeasurableSpace A.regularOpen := borel _
  let : BorelSpace A.regularOpen := ⟨rfl⟩
  have hχ : Continuous χ := (hc.comp continuous_subtype_val).subtype_mk _
  have hl (x : U) (_ : x ∈ (univ : Set U)) : ∃ N ∈ 𝓝 x, ∀ a ∈ N, ∀ b ∈ N,
      riemannianEDistOf g.regularMetric (χ a) (χ b) =
        riemannianEDistOf (h.restrictOpen U) a b := by
    obtain ⟨O,hO,ho⟩ := g.exists_nhds_regularEDist_eq (χ x)
    obtain ⟨N,hN,hn⟩ := hd x
    obtain ⟨W,hW,hw⟩ := exists_mem_nhds_riemannianEDistOf_restrictOpen_eq h U x
    refine ⟨χ ⁻¹' O ∩ Subtype.val ⁻¹' (N ∩ W),
      inter_mem (hχ.continuousAt.preimage_mem_nhds hO)
        (continuous_subtype_val.continuousAt.preimage_mem_nhds (inter_mem hN hW)),?_⟩
    intro a ha b hb
    exact (ho _ ha.1 _ hb.1).symm.trans ((hn _ ha.2.1 _ hb.2.1).trans (hw a b ha.2.2 hb.2.2).symm)
  have hχD := isLocalDiffeomorph_iff_isLocalDiffeomorphOn_univ.mpr
    (isLocalDiffeomorphOn_of_locally_riemannianEDistOf_eq (h.restrictOpen U) g.regularMetric rfl
      isOpen_univ hl)
  let C : Set U := Subtype.val ⁻¹' D
  have hC : MeasurableSet C := continuous_subtype_val.measurable hD
  have hv := riemannianVolumeMeasure_image_eq_of_injective_local_isometry (h.restrictOpen U)
    g.regularMetric χ hχD (fun x y hxy => Subtype.ext (hi (congrArg Subtype.val hxy)))
    (fun x v w => ((contMDiffOn_and_inner_mfderiv_eq_of_locally_riemannianEDistOf_eq
      (h.restrictOpen U) g.regularMetric hl).2 x (mem_univ x) v w).symm) hC
  have hu := riemannianVolumeMeasure_image_eq_of_injective_local_isometry (h.restrictOpen U) h
    Subtype.val (isLocalDiffeomorph_subtype_val U) Subtype.val_injective
    (fun x v w => by rw [SmoothRiemannianMetric.restrictOpen_inner,
      mfderiv_subtype_val_apply,mfderiv_subtype_val_apply]) hC
  let Sg := {x : X | ¬ A.Regular x}
  have hS : Sg.Countable :=
    (HereditarilyLindelofSpace.isLindelof _).countable_of_isDiscrete A.isDiscrete_singular
  let := BryantBlueprint.riemannianVolume_noAtoms (by decide : 4 ≠ 0) h
  have h₁ : (Subtype.val '' C : Set M) = D \ (j ⁻¹' Sg) := by
    ext x
    constructor
    · rintro ⟨z,hz,rfl⟩
      exact ⟨hz,fun h => h z.property⟩
    · intro hx
      exact ⟨⟨x, Classical.not_not.mp hx.2⟩,hx.1,rfl⟩
  have h₂ : (Subtype.val '' (χ '' C) : Set X) = j '' D \ Sg := by
    ext x
    constructor
    · rintro ⟨_,⟨z,hz,rfl⟩,rfl⟩
      exact ⟨⟨_,hz,rfl⟩,fun h => h z.property⟩
    · rintro ⟨⟨y,hy,rfl⟩,hreg⟩
      let z : U := ⟨y,Classical.not_not.mp hreg⟩
      exact ⟨χ z,⟨z,hy,rfl⟩,rfl⟩
  have hm := g.regular_volume_image (χ '' C)
  rw [h₂,measure_sdiff_null g.volume_singular] at hm
  rw [h₁,measure_sdiff_null ((hS.preimage hi).measure_zero _)] at hu
  exact hm.trans (hv.symm.trans hu)

end BryantOrbifold.RiemannianMetric
