/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.ClosedCurveParity
import DifferentialGeometry.Topology.Morse.Affine
import DifferentialGeometry.Topology.Morse.Naturality
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-! # A forced rectangle crossing on a closed physical fiber -/
noncomputable section
open Set Manifold Filter Topology DifferentialGeometry
open scoped Manifold ContDiff Topology
open DifferentialGeometry.Topology.Morse
namespace BryantBlueprint.SphericalEnd

/-- A transverse crossing on the left of a rectangle forces a point on its
top if it is the only left crossing below that height and the right side is
empty. Only continuity of the height is required. -/
theorem exists_top_of_unique_left_crossing {H M : Type} [TopologicalSpace H]
    [TopologicalSpace M] [ChartedSpace H M] (I : ModelWithCorners ℝ (MorseModel 1) H)
    [I.Boundaryless] [IsManifold I ∞ M] [T2Space M] [CompactSpace M]
    (w h : M → ℝ) (hw : ContMDiff I 𝓘(ℝ, ℝ) ∞ w) (hh : Continuous h)
    {l r a : ℝ} (hlr : l < r) (p : M) (hwp : w p = l) (hhp : h p ≤ a)
    (hregular : ¬ IsCriticalPointAt I w p)
    (hunique : ∀ q, w q = l → h q ≤ a → q = p)
    (hright : ∀ q, w q = r → a < h q) :
    ∃ q, w q ∈ Icc l r ∧ h q = a := by
  classical
  by_contra! hnone
  let K := (w ⁻¹' Icc l r) ∩ h ⁻¹' Iic a
  let U := (w ⁻¹' Iio r) ∩ h ⁻¹' Iio a
  have hK : IsClosed K := (isClosed_Icc.preimage hw.continuous).inter (isClosed_Iic.preimage hh)
  have hU : IsOpen U := (isOpen_Iio.preimage hw.continuous).inter (isOpen_Iio.preimage hh)
  have hKU : K ⊆ U := by
    rintro q ⟨hq, hq'⟩
    exact ⟨lt_of_le_of_ne hq.2 (fun hr => (hright q hr).not_ge hq'),
      lt_of_le_of_ne hq' (hnone q hq)⟩
  obtain ⟨χ, hχ, hcut, h01⟩ := exists_contMDiffMap_one_nhds_of_subset_interior I (n := ⊤) hK
    (hU.interior_eq.symm ▸ hKU)
  let G (q : M) := χ q * (l-w q) + (1-χ q)
  have hG : ContMDiff I 𝓘(ℝ, ℝ) ∞ G :=
    (χ.contMDiff.mul (contMDiff_const.sub hw)).add (contMDiff_const.sub χ.contMDiff)
  have hpK : p ∈ K := ⟨by change w p ∈ Icc l r; rw [hwp]; exact left_mem_Icc.mpr hlr.le, hhp⟩
  have hz : G p = 0 := by simp [G, hχ.self_of_nhdsSet _ hpK, hwp]
  have hsingle (q : M) (hq : G q = 0) : q = p := by
    have hqU : q ∈ U := by
      by_contra hq'
      simp [G,hcut q hq'] at hq
    have hwr : w q < r := hqU.1
    have hha : h q < a := hqU.2
    have hwl : l ≤ w q := by
      by_contra! hwl
      have hp : 0 < l-w q := sub_pos.mpr hwl
      have hn := (h01 q)
      by_cases hzero : χ q = 0
      · simp [G,hzero] at hq
      · have hh' := mul_pos (lt_of_le_of_ne hn.1 (Ne.symm hzero)) hp
        dsimp [G] at hq
        linarith [hn.2]
    have hKq : q ∈ K := ⟨⟨hwl, hwr.le⟩, hha.le⟩
    have heq : l-w q = 0 := by simpa [G,hχ.self_of_nhdsSet _ hKq] using hq
    exact hunique q (sub_eq_zero.mp heq).symm hha.le
  have hrG (q : M) (hq : G q = 0) : ¬ IsCriticalPointAt I G q := by
    rw [hsingle q hq]
    have hlocal : G =ᶠ[𝓝 p] (fun x => l-w x) := by
      filter_upwards [nhds_le_nhdsSet hpK hχ] with z hz
      simp [G,hz]
    intro hcrit
    have hc := (isCriticalPointAt_congr_of_eventuallyEq (I := I) hlocal).mp hcrit
    exact hregular ((DifferentialGeometry.Morse.isCriticalPointAt_const_sub_iff
      (hw.mdifferentiableAt (by simp)) l).mp hc)
  have heven := even_natCard_regular_curve_level I G 0 hG hrG
  let : Unique (LevelSetSpace G 0) := ⟨⟨⟨p,hz⟩⟩, fun x => Subtype.ext (hsingle _ x.2)⟩
  simp at heven
end BryantBlueprint.SphericalEnd
