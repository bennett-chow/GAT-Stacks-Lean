/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Fields.CutoffDefect
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Fields.PuncturedGreen

/-! # Removal of a bounded isolated singularity of the steady drift equation -/

noncomputable section
open Set Filter Metric Manifold MeasureTheory Bundle
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.Integral.Measure
open scoped ContDiff Topology Manifold
open BryantBlueprint
namespace BryantOrbifold.Chart
variable {X : Type*} [TopologicalSpace X] (c : Chart X)
private local instance : MeasurableSpace c.Domain := borel c.Domain
private local instance : BorelSpace c.Domain := ⟨rfl⟩
private local instance : LocallyCompactSpace c.Domain := ChartedSpace.locallyCompactSpace V _
private local instance : Nonempty c.Domain := ⟨c.origin⟩
local notation "volChart" => riemannianVolumeMeasure model c.Domain
local notation "Vec" => Cₛ^∞⟮model; V, (TangentSpace model : c.Domain → Type _)⟯
local notation "Test" => dirichletTestFields (univ : Set c.Domain)

/-- A bounded compactly supported classical solution off the chart center,
with compact smooth data vanishing near the center, has a smooth classical
extension on the whole chart. -/
theorem removable_compact_solution (g : SmoothRiemannianMetric model c.Domain)
    (f : C^∞⟮model, c.Domain; ℝ⟯) (hs : PositiveSolitonChart g f)
    (U : (z : c.Domain) → TangentSpace model z) (Q : Test)
    (hQ : ∀ᶠ z in 𝓝 c.origin, Q.val z = 0) {K : ℝ} (hU : ∀ z, √(g.inner z (U z) (U z)) ≤ K)
    {S : Set c.Domain} (hS : IsCompact S) (hUS : ∀ z ∉ S, U z = 0)
    (hloc : ∀ z ≠ c.origin, ∃ Y : Vec, (∀ᶠ w in 𝓝 z, U w = Y w) ∧
      weightedVectorLaplacian g (-f) Y z = Q.val z) :
    ∃ Z : Vec, (∀ z, weightedVectorLaplacian g (-f) Z z = Q.val z) ∧
      ∀ z ≠ c.origin, Z z = U z := by
  have hrep (z : c.Domain) (hz : z ≠ c.origin) := (hloc z hz).imp fun _ h => h.1
  have I (Y : Vec) (hY : HasCompactSupport Y) : Integrable (fun z =>
      Real.exp (f z) * g.inner z (U z) (weightedVectorLaplacian g (-f) Y z)) (volChart g) := by
    let P : Test := ⟨Y, tsupport Y, hY, subset_univ _, fun _ hx =>
      image_eq_zero_of_notMem_tsupport hx⟩
    let T := dirichletTestLaplacian g (-f) P
    have hi := c.punctured_pairing_integrable g f U hrep hU T.val
      (dirichletTestFields_hasCompactSupport T)
    convert hi using 1
    funext z
    rw [← weightedVectorLaplacianSection_apply]
    rfl
  obtain ⟨Z, hZ, hmatch⟩ := hs.smooth_from_compact_transposition Q U hS hUS (fun W hW => by
    let B := fun r => smoothSmul (c.radialCutoff r) (c.radialCutoff r).contMDiff W
    let A := fun r => W + (-1 : ℝ) • B r
    let J := fun (Y : Vec) z =>
      Real.exp (f z) * g.inner z (U z) (weightedVectorLaplacian g (-f) Y z)
    let T := ∫ z, Real.exp (f z) * g.inner z (Q.val z) (W z) ∂volChart g
    have hav (r : ℝ) (z : c.Domain) : A r z = W z - c.radialCutoff r z • W z := by
      change W z + (-1 : ℝ) • (c.radialCutoff r z • W z) = _
      rw [neg_one_smul, sub_eq_add_neg]
    have hB (r : ℝ) : HasCompactSupport (B r) := by
      apply HasCompactSupport.of_support_subset_isCompact hW
      intro z hz
      by_contra hn
      apply hz
      change c.radialCutoff r z • W z = 0
      rw [show W z = (0 : TangentSpace model z) from image_eq_zero_of_notMem_tsupport hn,
        smul_zero]
    have hA (r : ℝ) : HasCompactSupport (A r) := by
      apply HasCompactSupport.of_support_subset_isCompact hW
      intro z hz
      by_contra hn
      apply hz
      change A r z = (0 : TangentSpace model z)
      rw [hav, show W z = (0 : TangentSpace model z) from
        image_eq_zero_of_notMem_tsupport hn, smul_zero, sub_zero]
    have hQc := c.eventually_small_ball ((continuous_snd.continuousAt (x := ((0 : ℝ), c.origin)))
      |>.preimage_mem_nhds hQ)
    have heq : ∀ᶠ r in 𝓝[>] (0 : ℝ), (∫ z, J W z ∂volChart g) -
        (∫ z, J (B r) z ∂volChart g) = T := by
      filter_upwards [hQc, self_mem_nhdsWithin] with r hrq hr
      change 0 < r at hr
      have ho : c.origin ∉ tsupport (A r) := by
        intro h
        apply mem_closure_iff_frequently.mp h
        have h0 : ‖c.origin.val‖ < r := by simpa [origin] using hr
        filter_upwards [continuous_subtype_val.norm.continuousAt.eventually (Iio_mem_nhds h0)]
          with z hz
        exact fun h => h (by change A r z = (0 : TangentSpace model z)
                             rw [hav, c.radialCutoff_one hr (le_of_lt hz), one_smul, sub_self])
      have hG := c.punctured_vector_green g f U Q.val hloc (A r) (hA r) ho
      rw [← integral_sub (I W hW) (I (B r) (hB r))]
      refine (integral_congr_ae (.of_forall fun z => ?_)).trans
        (hG.trans (integral_congr_ae (.of_forall fun z => ?_)))
      · dsimp only [J, A]
        rw [weightedVectorLaplacian_add_smul]
        simp only [map_add, map_smul, smul_eq_mul]
        ring
      · dsimp only
        rw [hav]
        by_cases hz : ‖z.val‖ ≤ 2 * r
        · rw [hrq z hz]
          simp
        · rw [c.radialCutoff_zero hr (le_of_not_ge hz), zero_smul, sub_zero]
    have hlim := c.tendsto_integral_radialCutoff_drift g f U hU W
    have H := (tendsto_const_nhds (x := ∫ z, J W z ∂volChart g)).sub hlim
    change Tendsto (fun r => (∫ z, J W z ∂volChart g) - ∫ z, J (B r) z ∂volChart g) _
      (𝓝 ((∫ z, J W z ∂volChart g) - 0)) at H
    have he : (fun r => (∫ z, J W z ∂volChart g) - ∫ z, J (B r) z ∂volChart g)
        =ᶠ[𝓝[>] (0 : ℝ)] fun _ => T := heq
    simpa only [sub_zero] using tendsto_nhds_unique H (tendsto_const_nhds.congr' he.symm))
  refine ⟨Z, hZ, fun z hz => ?_⟩
  obtain ⟨Y, hY⟩ := hrep z hz
  exact (hmatch z Y hY).symm

end BryantOrbifold.Chart
