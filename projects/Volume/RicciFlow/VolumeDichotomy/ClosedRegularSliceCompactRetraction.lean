/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedRegularSliceNearestFoot
import RicciFlow.VolumeDichotomy.ClosedRegularSliceCompactEmbedding

/-! # A common nearest-point retraction at a compact part of a regular slice

All coordinate neighborhoods use a single nearest-point selection on a
larger compact subset of the embedded manifold. It fixes that subset and
is smooth at the image of each of its interior points.
-/

noncomputable section
open Set Filter Function Topology Manifold
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy

/-- A single choice of nearest point is smooth at the embedded image of
every interior point, even when different normal coordinates are used there. -/
theorem closedRegularSlice_nearest_foot_near_compact_interior {d n : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin d)) M] [IsManifold (𝓡 d) ∞ M]
    (e : M → EuclideanSpace ℝ (Fin n)) (smooth : ContMDiff (𝓡 d) (𝓡 n) ∞ e)
    (emb : IsEmbedding e) (imm : ∀ p, Injective (mfderiv (𝓡 d) (𝓡 n) e p))
    (L : Set M) (hc : IsCompact L) (hne : L.Nonempty) :
    ∃ q : EuclideanSpace ℝ (Fin n) → M,
      (∀ z, q z ∈ L ∧ ∀ p ∈ L, dist (e (q z)) z ≤ dist (e p) z) ∧
      (∀ p ∈ L, q (e p) = p) ∧ ∀ p ∈ interior L, ∃ V : Set (EuclideanSpace ℝ (Fin n)),
        IsOpen V ∧ e p ∈ V ∧ ContMDiffOn (𝓡 n) (𝓡 d) ∞ q V := by
  obtain ⟨q, minimizes, fix⟩ := closedRegularSlice_exists_nearest_selection e emb L hc hne
  refine ⟨q, minimizes, fun p hp => (fix p hp).1, ?_⟩
  intro p hp
  let I := 𝓡 d
  let χ := extChartAt I p
  let w := e ∘ χ.symm
  have back : χ.symm (χ p) = p := extChartAt_to_inv p
  obtain ⟨fixed, cont⟩ := fix p (interior_subset hp)
  have hq : Tendsto q (𝓝 (e p)) (𝓝 p) := by
    simpa only [fixed] using cont.tendsto
  have invSmooth : ContMDiffAt I I ∞ χ.symm (χ p) :=
    (contMDiffWithinAt_extChartAt_symm_target_self (I := I) p).contMDiffAt
      (extChartAt_target_mem_nhds p)
  change ContMDiffAt (𝓡 d) (𝓡 d) ∞ χ.symm (χ p) at invSmooth
  have dχ := mfderiv_extChartAt_comp_mfderivWithin_extChartAt_symm
    (I := I) (χ.map_source (mem_extChartAt_source p))
  rw [ModelWithCorners.range_eq_univ I, mfderivWithin_univ] at dχ
  have injInv : Injective (mfderiv (𝓡 d) (𝓡 d) χ.symm (χ p)) := by
    intro a b hab
    have eq := congrArg (fun A => A a = A b) dχ
    exact Eq.mp eq (congrArg (mfderiv (𝓡 d) (𝓡 d) χ (χ.symm (χ p))) hab)
  have injMD : Injective (mfderiv (𝓡 d) (𝓡 n) w (χ p)) := by
    rw [show w = e ∘ χ.symm from rfl, mfderiv_comp (χ p)
      (smooth.contMDiffAt.mdifferentiableAt (by decide)) (invSmooth.mdifferentiableAt (by decide))]
    exact (imm _).comp injInv
  have inj : Injective (fderiv ℝ w (χ p)) := by
    rw [mfderiv_eq_fderiv] at injMD
    intro a b hab
    apply (NormedSpace.fromTangentSpace (𝕜 := ℝ) (χ p)).symm.injective
    apply injMD
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.apply_symm_apply, hab]
  have arg : Tendsto (χ ∘ q) (𝓝 (e p)) (𝓝 (χ p)) :=
    (continuousAt_extChartAt p).tendsto.comp hq
  have wbase : w (χ p) = e p := congrArg e back
  have localMin : ∀ᶠ z in 𝓝 (e p), IsLocalMin (fun y => ‖w y - z‖ ^ 2) (χ (q z)) := by
    filter_upwards [hq.eventually (isOpen_interior.mem_nhds hp), hq.eventually
      (extChartAt_source_mem_nhds (I := I) p)] with z inside chart
    have eχ : χ.symm (χ (q z)) = q z := χ.left_inv chart
    have maps := (continuousAt_extChartAt_symm' chart).tendsto.eventually
      (eχ.symm ▸ (isOpen_interior.mem_nhds inside))
    filter_upwards [maps] with y hy
    change ‖e (χ.symm (χ (q z))) - z‖ ^ 2 ≤ ‖e (χ.symm y) - z‖ ^ 2
    rw [eχ, ← dist_eq_norm, ← dist_eq_norm]
    exact pow_le_pow_left₀ dist_nonneg ((minimizes z).2 _ (interior_subset hy)) 2
  let qχ := χ ∘ q
  have hw : ∀ᶠ y in 𝓝 (χ p), ContDiffAt ℝ ∞ w y := by
    filter_upwards [extChartAt_target_mem_nhds (I := I) p] with y hy
    have h := (contMDiffWithinAt_extChartAt_symm_target (I := I) (n := ∞) p hy).contMDiffAt
      ((isOpen_extChartAt_target p).mem_nhds hy)
    exact contMDiffAt_iff_contDiffAt.mp (smooth.contMDiffAt.comp y h)
  have qfix : qχ (w (χ p)) = χ p := by simp only [wbase, qχ, Function.comp_apply, fixed]
  have qc : ContinuousAt qχ (w (χ p)) := by
    rw [wbase]
    change Tendsto qχ (𝓝 (e p)) (𝓝 (χ (q (e p))))
    rw [fixed]
    exact arg
  obtain ⟨V, hV, hv, hs⟩ := closedRegularSlice_nearest_selection_smooth_on_neighborhood w (χ p)
    hw inj qχ qfix qc (wbase.symm ▸ localMin)
  rw [wbase] at hv
  obtain ⟨Z, inside, hZ, hz⟩ := eventually_nhds_iff.mp
    (hq.eventually (extChartAt_source_mem_nhds (I := I) p))
  refine ⟨V ∩ Z, hV.inter hZ, ⟨hv, hz⟩, ?_⟩
  have coord : ContMDiffOn (𝓡 n) (𝓡 d) ∞ qχ (V ∩ Z) :=
    (contMDiffOn_iff_contDiffOn.mpr hs).mono inter_subset_left
  have map : MapsTo qχ (V ∩ Z) χ.target :=
    fun z h => χ.map_source (inside z h.2)
  exact ((contMDiffOn_extChartAt_symm (I := I) p).comp coord map).congr
    (fun z h => (χ.left_inv (inside z h.2)).symm)

end RicciFlow.VolumeDichotomy
