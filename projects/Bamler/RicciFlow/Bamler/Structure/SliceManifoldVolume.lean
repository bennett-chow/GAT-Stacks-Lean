/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.CurvatureRadiusCompactnessLocalVolume
import RicciFlow.Bamler.MetricFlow.SliceMetric

/-! # Ordinary volume on a regular slice is bounded by open chart-packing content -/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Topology
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open RicciFlow.Geometry
open scoped Manifold ContDiff ENNReal
universe u
namespace Bamler.MetricFlow.SliceManifold

/-- Open subsets of the actual slice manifold have ordinary volume bounded by slice content. -/
theorem volume_preimage_le_sliceVolume_of_isOpen
    {I : Set ℝ} {F : MetricFlow.{u} I}
    (hI : I.OrdConnected) (hIn : I.Nontrivial)
    (hc : ∀ φ ψ : F.RegularChart,
      φ.toRegularPartChart.Compatible ψ.toRegularPartChart)
    {t : ℝ} {n : ℕ} {S : Set F.regularPart}
    (hS : IsOpen ((val : SliceManifold F t n → F.regularPart) ⁻¹' S)) :
    let : SigmaCompactSpace (SliceManifold F t n) := sigmaCompactSpace hI hIn
    riemannianVolumeMeasure (𝓡 n) (SliceManifold F t n) (metric F t n)
      ((val : SliceManifold F t n → F.regularPart) ⁻¹' S) ≤
      (F.regularPartSpacetime hI hIn hc).sliceVolume t S := by
  intro hSigma
  classical
  let c : SliceManifold F t n → F.SpaceTime := fun z => z.val.val
  let U : Set (SliceManifold F t n) := val ⁻¹' S
  have hinj : Function.Injective c := fun _ _ h => val_injective (Subtype.ext h)
  have hchart : ∀ z ∈ U, ∃ φ : F.RegularChart, φ.dim = n ∧
      ∃ W : Set (SliceManifold F t n), IsOpen W ∧ z ∈ W ∧ W ⊆ U ∧
      ∃ χ : SliceManifold F t n → φ.Carrier,
        ContMDiffOn (𝓡 n) (𝓡 φ.dim) ∞ χ W ∧ ∃ ht : t ∈ φ.times,
          ∀ z' ∈ W, c z' = φ.toSpaceTime (χ z', ⟨t, ht⟩) ∧
            ∀ v w : TangentSpace (𝓡 n) z', (φ.metric t).inner (χ z')
              (mfderiv (𝓡 n) (𝓡 φ.dim) χ z' v) (mfderiv (𝓡 n) (𝓡 φ.dim) χ z' w) =
                (metric F t n).inner z' v w := by
    intro z hz
    obtain ⟨φ, ⟨ht, hn⟩, a, ha⟩ := exists_eq_toSliceManifold z
    let : Nonempty φ.Carrier := ⟨a⟩
    let Φ := φ.sliceManifoldPartialDiffeomorph ht hn
    have hzΦ : z ∈ Φ.target := by
      rw [φ.sliceManifoldPartialDiffeomorph_target ht hn]
      exact ⟨a, ha⟩
    refine ⟨φ, hn, Φ.target ∩ U, Φ.open_target.inter hS, ⟨hzΦ, hz⟩,
      inter_subset_right, Φ.symm, Φ.symm.contMDiffOn.mono inter_subset_left, ht.1, ?_⟩
    intro z' hz'
    have heq : φ.toSliceManifold ht hn (Φ.symm z') = z' := Φ.right_inv' hz'.1
    refine ⟨(congrArg c heq).symm, ?_⟩
    intro v w
    have hlocal : (id : SliceManifold F t n → SliceManifold F t n) =ᶠ[𝓝 z']
        φ.toSliceManifold ht hn ∘ Φ.symm := by
      filter_upwards [Φ.open_target.mem_nhds hz'.1] with y hy
      exact (Φ.right_inv' hy).symm
    have hm := φ.inner_sliceMetric_mfderiv_of_eventuallyEq ht hn hlocal
      (Φ.symm.mdifferentiableAt (by simp) hz'.1) v w
    simpa only [mfderiv_id, ContinuousLinearMap.id_apply, id_eq] using hm.symm
  have hv := volume_le_regularPartSpacetime_sliceVolume_of_chartwise_isometry
    hI hIn hc (metric F t n) hS hinj.injOn (fun z _ => z.val.property) hchart
  refine hv.trans ((F.regularPartSpacetime hI hIn hc).sliceVolume_mono ?_)
  rintro z ⟨y, hy, he⟩
  exact (Subtype.ext he : y.val = z) ▸ hy

end Bamler.MetricFlow.SliceManifold
