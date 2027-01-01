import RicciFlow.CheegerNaber2015.FourManifold.BodyTypes.CollaredCuts.Diffeomorph

/-! Smooth interior maps supplied by the compact, marked, regular body diffeomorphisms. -/
noncomputable section
open Set Filter Metric Manifold Function TopologicalSpace
open scoped Topology ContDiff Manifold
namespace DifferentialGeometry.FourManifold
open DifferentialGeometry.Geometry HarmonicRadius Metric.SplitCone
open DifferentialGeometry.Topology.Morse
local notation "V" => EuclideanSpace ℝ (Fin 4)
local notation "I" => bodyMorseCoordinates 4
local notation "Half" => morseModelWithCornersHalfSpace 3
variable {M N : Type} [TopologicalSpace M] [ChartedSpace V M] [IsManifold (𝓡 4) ∞ M]
  [TopologicalSpace N] [ChartedSpace V N] [IsManifold (𝓡 4) ∞ N]

/-- The ambient open negative sublevel, carrying the original manifold smooth structure. -/
def bodyInterior (f : M → ℝ) (hf : ContMDiff I 𝓘(ℝ) ∞ f) : Opens M :=
  ⟨{x | f x < 0},isOpen_lt hf.continuous continuous_const⟩

/-- A genuine smooth diffeomorphism of compact bodies preserving their zero faces restricts
to an ambient smooth diffeomorphism on the original open interiors. Both maps retain their
pointwise original values. -/
theorem exists_body_interior_diffeomorph {f : M → ℝ} {f' : N → ℝ}
    (hf : ContMDiff I 𝓘(ℝ) ∞ f) (hf' : ContMDiff I 𝓘(ℝ) ∞ f')
    (hr : ∀ z, f z = 0 → ¬ IsCriticalPointAt I f z)
    (hr' : ∀ z, f' z = 0 → ¬ IsCriticalPointAt I f' z) :
    letI := manifoldSublevelChartedSpace I f 0 hf hr
    letI := manifoldSublevelChartedSpace I f' 0 hf' hr'
    ∀ d : SublevelSpace f 0 ≃ₘ⟮Half, Half⟯ SublevelSpace f' 0,
    (∀ z, f' (d z).val = 0 ↔ f z.val = 0) →
    ∃ e : bodyInterior f hf ≃ₘ⟮𝓡 4, 𝓡 4⟯ bodyInterior f' hf',
      (∀ x, (e x).val = (d ⟨x.val,show f x.val ≤ 0 from x.property.le⟩).val) ∧
      ∀ y, (e.symm y).val = (d.symm ⟨y.val,show f' y.val ≤ 0 from y.property.le⟩).val := by
  let := manifoldSublevelChartedSpace I f 0 hf hr
  let := manifoldSublevelChartedSpace I f' 0 hf' hr'
  intro d hd
  let U := bodyInterior f hf
  let W := bodyInterior f' hf'
  let a (x : U) : SublevelSpace f 0 := ⟨x.val,show f x.val ≤ 0 from x.property.le⟩
  let b (y : W) : SublevelSpace f' 0 := ⟨y.val,show f' y.val ≤ 0 from y.property.le⟩
  have ha : ContMDiff I Half ∞ a := contMDiff_sublevelCorestrict I f 0 hf hr
    (Subtype.val : U → M) contMDiff_subtype_val (fun x => (a x).property)
  have hb : ContMDiff I Half ∞ b := contMDiff_sublevelCorestrict I f' 0 hf' hr'
    (Subtype.val : W → N) contMDiff_subtype_val (fun y => (b y).property)
  have hA (x : U) : f' (d (a x)).val < 0 :=
    (d (a x)).property.lt_of_ne (fun h => (show f x.val < 0 from x.property).ne ((hd _).mp h))
  have hB (y : W) : f (d.symm (b y)).val < 0 := by
    refine (d.symm (b y)).property.lt_of_ne (fun h => ?_)
    have hh := (hd (d.symm (b y))).mpr h
    rw [d.apply_symm_apply] at hh
    exact (show f' y.val < 0 from y.property).ne hh
  let A (x : U) : W := ⟨(d (a x)).val,hA x⟩
  let B (y : W) : U := ⟨(d.symm (b y)).val,hB y⟩
  have hAs : ContMDiff I I ∞ A := (ContMDiff.subtypeVal_comp_iff W A).mp
    ((contMDiff_manifoldSublevelInclusion I f' 0 hf' hr').comp (d.contMDiff.comp ha))
  have hBs : ContMDiff I I ∞ B := (ContMDiff.subtypeVal_comp_iff U B).mp
    ((contMDiff_manifoldSublevelInclusion I f 0 hf hr).comp (d.symm.contMDiff.comp hb))
  let e : U ≃ₘ⟮I, I⟯ W := {
    toFun := A
    invFun := B
    left_inv := fun x => Subtype.ext
      (congrArg (fun z : SublevelSpace f 0 => z.val) (d.symm_apply_apply (a x)))
    right_inv := fun y => Subtype.ext
      (congrArg (fun z : SublevelSpace f' 0 => z.val) (d.apply_symm_apply (b y)))
    contMDiff_toFun := hAs
    contMDiff_invFun := hBs }
  let L := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 4 => ℝ)
  let eU := ContinuousLinearEquiv.toTransContinuousLinearEquiv (n := ∞) (𝓡 4) U L
  let eW := ContinuousLinearEquiv.toTransContinuousLinearEquiv (n := ∞) (𝓡 4) W L
  exact ⟨(eU.trans e).trans eW.symm,fun _ => rfl,fun _ => rfl⟩

end DifferentialGeometry.FourManifold
