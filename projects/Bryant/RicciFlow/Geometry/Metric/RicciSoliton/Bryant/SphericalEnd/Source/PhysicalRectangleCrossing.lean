/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.ClosedCurveRectangle
import RicciFlow.Analysis.Manifold.Coarea.RegularLevel
import RicciFlow.Analysis.Manifold.ScalarSard
import DifferentialGeometry.Topology.Manifold.SmallDiffeomorph

/-! # Rectangle crossings on almost every fiber of a compact four-manifold -/
noncomputable section
open Set Manifold MeasureTheory Function DifferentialGeometry Filter
open scoped Manifold ContDiff Topology
open DifferentialGeometry.Topology.Morse DifferentialGeometry.Topology.Manifold
namespace BryantBlueprint.SphericalEnd

/-- Almost every transverse projection value gives a compact smooth curve.
For almost every left position on that curve, uniqueness of the sublevel
preimage and absence on the right force a preimage on the top edge. -/
private theorem ae_rectangle_crossing_small_four_manifold
    {H : Type*} {M : Type} [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    (I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 4)) H) [I.Boundaryless]
    [IsManifold I ∞ M] [T2Space M] [CompactSpace M]
    (Z : M → EuclideanSpace ℝ (Fin 3)) (w h : M → ℝ)
    (hZ : ContMDiff I 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ Z)
    (hw : ContMDiff I 𝓘(ℝ, ℝ) ∞ w) (hh : Continuous h) :
    ∀ᵐ z : EuclideanSpace ℝ (Fin 3), ∀ᵐ l : ℝ, ∀ r a : ℝ, l < r →
      (∃! p, Z p = z ∧ w p = l ∧ h p ≤ a) →
      (∀ q, Z q = z → w q = r → a < h q) →
      ∃ q, Z q = z ∧ w q ∈ Icc l r ∧ h q = a := by
  classical
  have hreg := measure_eq_zero_iff_ae_notMem.mp (hZ.sard_of_isCompact isCompact_univ volume)
  filter_upwards [hreg] with z hz
  have hs (x : M) (hx : Z x = z) : IsSubmersionAtOfComplement (MorseModel 1)
      I 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ Z x := by
    have hsur : Surjective (mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) Z x) := by
      by_contra h'
      exact hz ⟨x, ⟨mem_univ _, h'⟩, hx⟩
    apply (isSubmersionAtOfComplement_of_surjective_mfderiv Z hZ x hsur).trans_F
    exact ContinuousLinearEquiv.ofFinrankEq (by simp [MorseModel])
  let C := {x : M // Z x = z}
  let J := 𝓘(ℝ, MorseModel 1)
  let : CompactSpace C := isCompact_iff_compactSpace.mp
    ((isClosed_eq hZ.continuous continuous_const).isCompact)
  let : ChartedSpace (MorseModel 1) C := submersionFiberChartedSpace Z z hs
  let : IsManifold J ∞ C := submersionFiberIsManifold Z z hs
  have hval : ContMDiff J I ∞ (Subtype.val : C → M) := contMDiff_submersionFiberInclusion Z z hs
  have hW : ContMDiff J 𝓘(ℝ, ℝ) ∞ (fun x : C => w x.val) := hw.comp hval
  have hlreg := measure_eq_zero_iff_ae_notMem.mp
    (RicciFlow.Analysis.Manifold.compact_null_critical_values hW isCompact_univ).2
  filter_upwards [hlreg] with l hl
  intro r a hlr hp hr
  obtain ⟨p, ⟨hpz, hpw, hph⟩, huniq⟩ := hp
  let b : C := ⟨p, hpz⟩
  have hb : ¬ IsCriticalPointAt J (fun q : C => w q.val) b := by
    intro hc
    exact hl ⟨b, ⟨mem_univ _, hc⟩, hpw⟩
  obtain ⟨q, hqw, hqh⟩ := exists_top_of_unique_left_crossing J (fun q : C => w q.val)
    (fun q : C => h q.val) hW (hh.comp continuous_subtype_val) hlr b hpw hph hb
    (fun q hqw hqh => Subtype.ext (huniq q.val ⟨q.2, hqw, hqh⟩))
    (fun q hqr => hr q.val q.2 hqr)
  exact ⟨q.val, q.2, hqw, hqh⟩

/-- The rectangle-crossing assertion applies to the actual compact four-manifold in
any universe. A smooth identification with a small model is used only to apply
the integral Euler characteristic of the regular compact one-dimensional fibers. -/
theorem ae_rectangle_crossing_four_manifold
    {H M : Type*} [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    (I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 4)) H) [I.Boundaryless]
    [IsManifold I ∞ M] [T2Space M] [CompactSpace M]
    (Z : M → EuclideanSpace ℝ (Fin 3)) (w h : M → ℝ)
    (hZ : ContMDiff I 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ Z)
    (hw : ContMDiff I 𝓘(ℝ, ℝ) ∞ w) (hh : Continuous h) :
    ∀ᵐ z : EuclideanSpace ℝ (Fin 3), ∀ᵐ l : ℝ, ∀ r a : ℝ, l < r →
      (∃! p, Z p = z ∧ w p = l ∧ h p ≤ a) →
      (∀ q, Z q = z → w q = r → a < h q) →
      ∃ q, Z q = z ∧ w q ∈ Icc l r ∧ h q = a := by
  let E := EuclideanSpace ℝ (Fin 4)
  obtain ⟨N, _, _, _, ⟨d⟩⟩ := DifferentialGeometry.Manifold.exists_small_diffeomorph
    (M := M) (I := I) (ContinuousLinearEquiv.refl ℝ E)
  let : CompactSpace N := d.toHomeomorph.symm.compactSpace
  let : T2Space N := d.toHomeomorph.isEmbedding.t2Space
  have hd := ae_rectangle_crossing_small_four_manifold 𝓘(ℝ, E) (Z ∘ d) (w ∘ d) (h ∘ d)
    (hZ.comp d.contMDiff) (hw.comp d.contMDiff) (hh.comp d.continuous)
  filter_upwards [hd] with z hz
  filter_upwards [hz] with l hl
  intro r a hlr hp hr
  obtain ⟨p, hp, hun⟩ := hp
  have hsmall : ∃! q : N, (Z ∘ d) q = z ∧ (w ∘ d) q = l ∧ (h ∘ d) q ≤ a := by
    refine ⟨d.symm p, by simpa only [comp_apply, d.apply_symm_apply] using hp, ?_⟩
    exact fun q hq => d.injective ((hun (d q) hq).trans (d.apply_symm_apply p).symm)
  obtain ⟨q, hq⟩ := hl r a hlr hsmall (fun q => hr (d q))
  exact ⟨d q, hq⟩

end BryantBlueprint.SphericalEnd
