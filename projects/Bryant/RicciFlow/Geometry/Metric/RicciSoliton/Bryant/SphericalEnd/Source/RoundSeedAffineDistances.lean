/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.PinnedRegularFrame

/-! # One affine squared-distance formula on each chart of a round seed -/
noncomputable section
open Set Filter MeasureTheory Topology Manifold Bamler Bamler.MetricFlow Bamler.MetricFlowPair
open DifferentialGeometry DifferentialGeometry.Geometry.Metric
open scoped Topology ENNReal Manifold ContDiff
universe u
namespace BryantBlueprint
open SphericalEnd
private abbrev Cyl := (𝓡 3).prod 𝓘(ℝ, ℝ)
variable {Q V : MetricFlowPair.{u} (Iic (0 : ℝ))}

/-- Angular and axial squared displacements in synchronous cylinder coordinates. -/
def roundAffineSquare (t : ℝ) (x y : RoundCylinder) : ℝ :=
  (-4 * t) * (sphereAngle x.1 y.1)^2 + (x.2 - y.2)^2

theorem roundAffineSquare_eq_length_sq (t : Iio (0 : ℝ)) (x y : RoundCylinder) :
    roundAffineSquare t x y = (roundCylinderLength t x y)^2 := by
  rw [roundCylinderLength_sq, mul_pow]
  have ht : 0 ≤ -4 * (t : ℝ) := by linarith only [show (t : ℝ) < 0 from t.2]
  simp only [roundAffineSquare, sliceRadius, Real.sq_sqrt ht]

/-- One fixed coordinate map controls true pair distances on a regular time
slab. At marked times the equality holds on entire components; at every time
it holds on an actual neighborhood of each carrier point. -/
theorem regularChart_exists_affine_distances (hround : HasRoundThreeCylinderSlices Q)
    (e : Q.AEIsometry V) (φ : V.flow.RegularChart) {a b : ℝ} (hab : a < b) (hb : b ≤ 0)
    (hI : Icc a b ⊆ φ.times) :
    ∃ χ : φ.Carrier → RoundCylinder, Function.Injective χ ∧
      IsLocalDiffeomorph (𝓡 φ.dim) Cyl ∞ χ ∧
      (∀ s (hs : s ∈ Ioo a b) (_ : RoundSliceMarking V s) (p : φ.Carrier),
        ∀ x ∈ connectedComponent p, ∀ y ∈ connectedComponent p,
          let f := φ.slice ⟨s, hI (Ioo_subset_Icc_self hs)⟩
          dist (f x) (f y)^2 = roundAffineSquare s (χ x) (χ y)) ∧
      ∀ s (hs : s ∈ Ioo a b) (p : φ.Carrier), ∃ U ∈ 𝓝 p, ∀ x ∈ U, ∀ y ∈ U,
        let f := φ.slice ⟨s, hI (Ioo_subset_Icc_self hs)⟩
        dist (f x) (f y)^2 = roundAffineSquare s (χ x) (χ y) := by
  obtain ⟨S, _, _, hfull, hmark⟩ := exists_measurable_round_marked_times hround e
  have hvol : volume (Ioo a b) ≠ 0 := by simp [Real.volume_Ioo, hab]
  have hcommon : (Ioo a b ∩ S).Nonempty := by
    by_contra! hempty
    apply hvol
    apply measure_mono_null _ hfull
    intro s hs
    exact ⟨hs.2.trans_le hb, fun hs' => (eq_empty_iff_forall_notMem.mp hempty) s ⟨hs, hs'⟩⟩
  obtain ⟨T, hT, hS⟩ := hcommon
  obtain ⟨θ⟩ := hmark T hS
  let χ := θ.equiv ∘ φ.slice ⟨T, hI (Ioo_subset_Icc_self hT)⟩
  obtain ⟨hχ, hmetric⟩ := regularChart_synchronous_cylinder_metric hround e φ hb hI hT
    θ.equiv θ.metric
  have hi : Function.Injective χ := θ.equiv.injective.comp (φ.injective_slice _)
  refine ⟨χ, hi, hχ, ?_, ?_⟩
  · intro s hs η p x hx y hy f
    obtain ⟨A, hA⟩ := regularChart_exists_roundMotion hround e φ p hb hI hT hs θ η
    rw [← η.length_eq_distance, ← hA x hx, ← hA y hy, A.length_map,
      ← roundAffineSquare_eq_length_sq]
    rfl
  · intro s hs p
    let t : Iio (0 : ℝ) := ⟨s, hs.2.trans_le hb⟩
    let r : φ.times := ⟨s, hI (Ioo_subset_Icc_self hs)⟩
    obtain ⟨U, hU, hu⟩ := φ.localIsometry r p
    obtain ⟨N, hN, hn⟩ := exists_nhds_pair_distance_of_localPullMetric (cylinderSliceMetric t) χ
      hχ hi p
    have hG : localPullMetric (cylinderSliceMetric t) χ hχ = φ.metric s := by
      ext y v w
      rw [localPullMetric_inner]
      exact (hmetric s hs y v w).symm
    refine ⟨U ∩ N, inter_mem hU hN, ?_⟩
    intro x hx y hy f
    rw [show roundAffineSquare s (χ x) (χ y) = _ from roundAffineSquare_eq_length_sq t _ _]
    apply congrArg (fun r : ℝ => r^2)
    change dist (φ.slice r x) (φ.slice r y) = _
    rw [dist_edist, roundCylinderLength]
    apply congrArg ENNReal.toReal
    exact (hu x hx.1 y hy.1).trans (hG ▸ hn x hx.2 y hy.2)

end BryantBlueprint
