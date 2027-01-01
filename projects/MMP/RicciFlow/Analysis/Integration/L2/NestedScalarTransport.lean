/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Integration.L2.ScalarOpenExtension
import DifferentialGeometry.Geometry.Metric.Convergence.DerivativeNorm.Flat
import DifferentialGeometry.Analysis.Integration.Measure.Pullback

/-! # Native scalar transport between direct and nested open carriers -/
noncomputable section
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open scoped Manifold ContDiff Topology InnerProductSpace
namespace DifferentialGeometry.Integral.L2
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance (U : TopologicalSpace.Opens M) : MeasurableSpace U := borel U
private local instance (U : TopologicalSpace.Opens M) : BorelSpace U := ⟨rfl⟩

private def compEquiv {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    {μ : Measure A} {ν : Measure B} (e : A ≃ B)
    (he : MeasurePreserving e μ ν) (hi : MeasurePreserving e.symm ν μ) :
    Lp ℝ 2 ν ≃ₗᵢ[ℝ] Lp ℝ 2 μ where
  toLinearEquiv :=
    { toLinearMap := Lp.compMeasurePreservingₗ ℝ e he
      invFun := Lp.compMeasurePreserving e.symm hi
      left_inv := by
        intro f
        change Lp.compMeasurePreserving e.symm hi (Lp.compMeasurePreserving e he f) = f
        rw [← Lp.compMeasurePreserving_comp_apply f he hi]
        simpa only [Equiv.self_comp_symm] using Lp.compMeasurePreserving_id_apply f
      right_inv := by
        intro f
        change Lp.compMeasurePreserving e he (Lp.compMeasurePreserving e.symm hi f) = f
        rw [← Lp.compMeasurePreserving_comp_apply f hi he]
        simpa only [Equiv.symm_comp_self] using Lp.compMeasurePreserving_id_apply f }
  norm_map' := fun f => Lp.norm_compMeasurePreserving f he

omit [T2Space M] [SigmaCompactSpace M] in
private theorem raw_not_mem (U : TopologicalSpace.Opens M) (f : U → ℝ)
    {x : M} (hx : x ∉ U) : (Subtype.val : U → M).extend f 0 x = 0 := by
  apply Function.extend_apply'
  rintro ⟨y, rfl⟩
  exact hx y.property

omit [T2Space M] [SigmaCompactSpace M] in
omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M] in
private theorem raw_nested {U V : TopologicalSpace.Opens M} (hVU : V ≤ U)
    (f : nestedOpen (U := U) (V := V) → ℝ) :
    (Subtype.val : V → M).extend (fun x => f (flatNestedDiffeo (I := I) hVU x)) 0 =
      (Subtype.val : U → M).extend
        ((Subtype.val : nestedOpen (U := U) (V := V) → U).extend f 0) 0 := by
  funext x
  by_cases hxV : x ∈ V
  · have hxU := hVU hxV
    rw [show x = (↑(⟨x, hxV⟩ : V) : M) from rfl,
      Subtype.val_injective.extend_apply]
    rw [show (↑(⟨x, hxV⟩ : V) : M) = (↑(⟨x, hxU⟩ : U) : M) from rfl,
      Subtype.val_injective.extend_apply]
    exact (Subtype.val_injective.extend_apply f 0 (flatNestedDiffeo (I := I) hVU
      ⟨x, hxV⟩)).symm
  · rw [raw_not_mem V _ hxV]
    by_cases hxU : x ∈ U
    · rw [show x = (↑(⟨x, hxU⟩ : U) : M) from rfl,
        Subtype.val_injective.extend_apply]
      exact (raw_not_mem (nestedOpen (U := U) (V := V)) f hxV).symm
    · exact (raw_not_mem U _ hxU).symm

def nativeNestedScalarTransportContract
    (g : SmoothRiemannianMetric I M) {U V : TopologicalSpace.Opens M} (hVU : V ≤ U) : Prop :=
    let : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
      (Geometry.isSigmaCompact_of_isOpen I U.isOpen)
    let : SigmaCompactSpace V := isSigmaCompact_iff_sigmaCompactSpace.mp
      (Geometry.isSigmaCompact_of_isOpen I V.isOpen)
    let W := nestedOpen (U := U) (V := V)
    let : SigmaCompactSpace W := isSigmaCompact_iff_sigmaCompactSpace.mp
      (Geometry.isSigmaCompact_of_isOpen I W.isOpen)
    let F := flatNestedDiffeo (I := I) hVU
    let gV := g.restrictOpen V
    let gW := (g.restrictOpen U).restrictOpen W
    let μV := riemannianVolumeMeasure I V gV
    let μW := riemannianVolumeMeasure I W gW
    gV = Diffeomorph.pullbackMetric gW F ∧
    MeasurePreserving F μV μW ∧
    MeasurePreserving F.symm μW μV ∧
    ∃! L : Lp ℝ 2 μW ≃ₗᵢ[ℝ] Lp ℝ 2 μV,
      (∀ f : Lp ℝ 2 μW, L f =ᵐ[μV] (fun x => f (F x))) ∧
      (∀ f : Lp ℝ 2 μV, L.symm f =ᵐ[μW] (fun x => f (F.symm x))) ∧
      (∀ f : Lp ℝ 2 μW,
        scalarOpenL2Isometry g V (L f) =
          scalarOpenL2Isometry g U (scalarOpenL2Isometry (g.restrictOpen U) W f))

/-- The actual direct and nested scalar carriers have a unique composition isometry;
zero extension commutes with this identification. -/
theorem exists_unique_native_nested_scalar_transport
    (g : SmoothRiemannianMetric I M) {U V : TopologicalSpace.Opens M} (hVU : V ≤ U) :
    nativeNestedScalarTransportContract g hVU := by
  let : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
    (Geometry.isSigmaCompact_of_isOpen I U.isOpen)
  let : SigmaCompactSpace V := isSigmaCompact_iff_sigmaCompactSpace.mp
    (Geometry.isSigmaCompact_of_isOpen I V.isOpen)
  let W := nestedOpen (U := U) (V := V)
  let : SigmaCompactSpace W := isSigmaCompact_iff_sigmaCompactSpace.mp
    (Geometry.isSigmaCompact_of_isOpen I W.isOpen)
  let F := flatNestedDiffeo (I := I) hVU
  let gV := g.restrictOpen V
  let gW := (g.restrictOpen U).restrictOpen W
  let μV := riemannianVolumeMeasure I V gV
  let μW := riemannianVolumeMeasure I W gW
  have hg : gV = Diffeomorph.pullbackMetric gW F :=
    restrictSubset_pull hVU (g.restrictOpen U)
  have hμ : μV = Measure.map F.symm μW := by
    change riemannianVolumeMeasure I V gV = _
    rw [hg]
    exact riemannianVolumeMeasure_pullback gW F
  have hi : MeasurePreserving F.symm μW μV :=
    ⟨F.symm.continuous.measurable, hμ.symm⟩
  have he : MeasurePreserving F μV μW := by
    refine ⟨F.continuous.measurable, ?_⟩
    rw [hμ, Measure.map_map F.continuous.measurable F.symm.continuous.measurable]
    have hcomp : (F : V → W) ∘ (F.symm : W → V) = id :=
      funext fun x => F.apply_symm_apply x
    rw [hcomp, Measure.map_id]
  let L := compEquiv F.toEquiv he hi
  have hL (f : Lp ℝ 2 μW) : L f =ᵐ[μV] fun x => f (F x) :=
    Lp.coeFn_compMeasurePreserving f he
  have hLi (f : Lp ℝ 2 μV) : L.symm f =ᵐ[μW] fun x => f (F.symm x) :=
    Lp.coeFn_compMeasurePreserving f hi
  refine ⟨hg, he, hi, L, ⟨hL, hLi, ?_⟩, ?_⟩
  · intro f
    apply Lp.ext
    have h₁ := scalarOpenL2Isometry_coe_of_ae g V (L f) _ (hL f)
    have h₂ := scalarOpenL2Isometry_coe_of_ae g U
      (scalarOpenL2Isometry (g.restrictOpen U) W f) _
      (scalarOpenL2Isometry_coe (g.restrictOpen U) W f)
    exact h₁.trans ((Filter.EventuallyEq.of_eq (raw_nested (I := I) hVU f)).trans h₂.symm)
  · intro L' hL'
    ext f
    exact (hL'.1 f).trans (hL f).symm

end DifferentialGeometry.Integral.L2
