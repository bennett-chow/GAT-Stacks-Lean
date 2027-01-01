/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.PhysicalChartSmoothOverlap
import RicciFlow.Geometry.Metric.Convergence.OrthonormalCoordinates

/-! # Intrinsic local smoothness of every actual physical overlap -/
noncomputable section
open Set Filter MeasureTheory Topology Manifold DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.CheegerGromovCompactness
open Bamler Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence Bamler.MetricFlowPair
open RicciFlow.Geometry.Metric
open scoped Manifold Topology ContDiff
namespace BryantBlueprint.PhysicalSourceSlabs
universe u v
variable {S : ClosedFlowSource.{u}} {F : MetricFlow.{u} (Iic (0 : ℝ))} {μ : F.ConjugateHeatFlow}
  {R : PhysicalTangentSequence S (ofConjugateHeatFlowSupport μ)} (B : PhysicalSourceSlabs R)
  {ρ : ℕ → ℕ} {A J : Set ℝ}
  {C : Correspondence.{u, v} (fun o => (B.subsequencePairs ρ o).flow) A}
  (K L : ConvergenceChart (B.subsequencePairs ρ) C J) [Nonempty L.lim.Carrier]

private theorem exists_orthonormal_coordinates_same_dim {n m : ℕ}
    {N : Type*} [TopologicalSpace N] [ChartedSpace (Euc n) N] [IsManifold (𝓡 n) ∞ N]
    (g : SmoothRiemannianMetric (𝓡 n) N) (p : N) (hm : m = n) :
    ∃ (a : PartialDiffeomorph (𝓡 m) (𝓡 n) (Euc m) N ∞) (x : Euc m), x ∈ a.source ∧ a x = p ∧
      ∀ v w : Euc m, pullbackMetricCoefficients g a x v w = inner ℝ v w := by
  subst m
  exact exists_orthonormal_coordinates g p

/-- At any meeting of two genuine regular tangent charts one may choose
coordinate neighborhoods on which the actual physical inverse overlap converges
to the smooth limiting transition in every spatial derivative. -/
theorem exists_local_smooth_physicalTransition {r : ℕ → ℝ} {t : ℝ}
    (hr : Tendsto r atTop (𝓝 t)) (hK : t ∈ interior K.lim.times)
    (hL : t ∈ interior L.lim.times) {p : K.lim.Carrier} {q : L.lim.Carrier}
    (hpq : K.lim.toSpaceTime (p, ⟨t, interior_subset hK⟩) =
      L.lim.toSpaceTime (q, ⟨t, interior_subset hL⟩)) :
    ∃ (a : PartialDiffeomorph (𝓡 L.lim.dim) (𝓡 K.lim.dim) (Euc L.lim.dim) K.lim.Carrier ∞)
      (b : PartialDiffeomorph (𝓡 L.lim.dim) (𝓡 L.lim.dim) (Euc L.lim.dim) L.lim.Carrier ∞)
      (x y : Euc L.lim.dim) (U : Set (Euc L.lim.dim)) (τ : Euc L.lim.dim → Euc L.lim.dim),
      IsOpen U ∧ x ∈ U ∧ U ⊆ a.source ∧ a x = p ∧ b y = q ∧ τ x = y ∧ MapsTo τ U b.source ∧
      ContDiffOn ℝ ∞ τ U ∧
      (∀ z ∈ U, K.lim.toSpaceTime (a z, ⟨t, interior_subset hK⟩) =
        L.lim.toSpaceTime (b (τ z), ⟨t, interior_subset hL⟩)) ∧
      MapCInfConvergenceOnCompacts U
        (fun n => b.symm ∘ B.physicalTransition K L n (r n) ∘ a) τ ∧
      ∀ᶠ n in atTop, let e := b.symm ∘ B.physicalTransition K L n (r n) ∘ a
        ContDiffOn ℝ ∞ e U ∧ MapsTo e U b.source ∧
        ∀ z ∈ U, B.chartPointAt L n (r n) (b (e z)) = B.chartPointAt K n (r n) (a z) := by
  obtain ⟨hdim, χ, W, hW, hpW, hχp, hχ, hχsm, _⟩ :=
    K.lim.exists_sliceTransition_isometry L.lim (interior_subset hK) (interior_subset hL) hpq
  obtain ⟨a, x, hxa, hax, hframe⟩ := exists_orthonormal_coordinates_same_dim
    (K.lim.metric t) p hdim.symm
  obtain ⟨b, y, hyb, hby, hframe'⟩ := exists_orthonormal_coordinates (L.lim.metric t) q
  have hb₂ := eventually_elliptic_of_orthonormal_coordinates (L.lim.metric t) b hyb hframe'
  have hby₀ : ∀ᶠ z in 𝓝 y, z ∈ b.source := b.open_source.mem_nhds hyb
  obtain ⟨d, hd, hD⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (hby₀.and hb₂)
  let V := Metric.ball y d
  let Z := Metric.closedBall y d
  have hZ : Z ⊆ b.source := fun z hz => (hD hz).1
  have hyV : y ∈ V := Metric.mem_ball_self hd
  have hBV : IsOpen (b '' V) := b.toOpenPartialHomeomorph.isOpen_image_of_subset_source
    Metric.isOpen_ball (Metric.ball_subset_closedBall.trans hZ)
  have hqBV : q ∈ b '' V := ⟨y, hyV, hby⟩
  have haW : a x ∈ W := hax ▸ hpW
  have had : ContMDiffAt (𝓡 L.lim.dim) (𝓡 K.lim.dim) ∞ a x :=
    a.contMDiffOn_toFun.contMDiffAt (a.open_source.mem_nhds hxa)
  have hcd := hχsm.contMDiffOn.contMDiffAt (hW.mem_nhds haW)
  have hcx : χ (a x) = q := hax ▸ hχp
  have hcBV : (χ ∘ a) x ∈ b '' V := by
    change χ (a x) ∈ b '' V
    rwa [hcx]
  have hnb : ∀ᶠ z in 𝓝 x, χ (a z) ∈ b '' V :=
    (hcd.comp x had).continuousAt.preimage_mem_nhds (hBV.mem_nhds hcBV)
  have ha₂ : ∀ᶠ z in 𝓝 x, ∀ v : Euc L.lim.dim,
      3 / 4 * ‖v‖ ^ 2 ≤ pullbackMetricCoefficients (K.lim.metric t) a z v v ∧
        pullbackMetricCoefficients (K.lim.metric t) a z v v ≤ 3 / 2 * ‖v‖ ^ 2 := by
    exact eventually_elliptic_of_orthonormal_coordinates (K.lim.metric t) a hxa hframe
  have hax₀ : ∀ᶠ z in 𝓝 x, z ∈ a.source := a.open_source.mem_nhds hxa
  have haxW : ∀ᶠ z in 𝓝 x, a z ∈ W := had.continuousAt.preimage_mem_nhds (hW.mem_nhds haW)
  obtain ⟨e, he, hE⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    ((hax₀.and ha₂).and (haxW.and hnb))
  let U := Metric.ball x e
  let T := Metric.closedBall x e
  have hT : T ⊆ a.source := fun z hz => (hE hz).1.1
  have hTW : MapsTo a T W := fun z hz => (hE hz).2.1
  let τ := b.symm ∘ χ ∘ a
  have hτ (z : Euc L.lim.dim) (hz : z ∈ T) : τ z ∈ V ∧ b (τ z) = χ (a z) := by
    obtain ⟨w, hw, heq⟩ := (hE hz).2.2
    have hid : b.symm (b w) = w := b.left_inv (hZ (Metric.ball_subset_closedBall hw))
    change b.symm (χ (a z)) ∈ V ∧ b (b.symm (χ (a z))) = χ (a z)
    change b w = χ (a z) at heq
    rw [← heq, hid]
    exact ⟨hw, rfl⟩
  have hlim (z : Euc L.lim.dim) (hz : z ∈ T) :
      K.lim.toSpaceTime (a z, ⟨t, interior_subset hK⟩) =
        L.lim.toSpaceTime (b (τ z), ⟨t, interior_subset hL⟩) := by
    rw [(hτ z hz).2]
    exact hχ _ (hTW hz)
  have hUT : U ⊆ T := Metric.ball_subset_closedBall
  have hUZ (z : Euc L.lim.dim) (hz : z ∈ U) : χ (a z) ∈ b.target := by
    rw [← (hτ z (hUT hz)).2]
    exact b.map_source (hZ (Metric.ball_subset_closedBall (hτ z (hUT hz)).1))
  have hy₀ : τ x = y := by
    change b.symm (χ (a x)) = y
    rw [hcx, ← hby]
    exact b.left_inv hyb
  refine ⟨a, b, x, y, U, τ, Metric.isOpen_ball, Metric.mem_ball_self he, hUT.trans hT, hax, hby,
    hy₀, fun z hz => hZ (Metric.ball_subset_closedBall (hτ z (hUT hz)).1), ?_,
    fun z hz => hlim z (hUT hz), ?_, ?_⟩
  · exact contMDiffOn_iff_contDiffOn.mp (b.contMDiffOn_invFun.comp
      (hχsm.contMDiffOn.comp (a.contMDiffOn_toFun.mono (hUT.trans hT)) (fun z hz => hTW (hUT hz)))
      hUZ)
  · exact B.mapCInf_physicalTransition_in_coordinates K L hr hK hL a b
      Metric.isOpen_ball Metric.isOpen_ball (isCompact_closedBall x e) hUT hT
      (isCompact_closedBall y d) Metric.ball_subset_closedBall hZ τ
      (fun z hz => (hτ z hz).1) hlim (fun z hz => (hE hz).1.2) (fun z hz => (hD hz).2)
  · have hem := B.eventually_coordinate_transition K L hr hK hL a b
      Metric.isOpen_ball Metric.isOpen_ball (isCompact_closedBall x e) hUT hT
      (Metric.ball_subset_closedBall.trans hZ) τ (fun z hz => (hτ z hz).1) hlim
    exact hem.mono fun _ hn => ⟨hn.1, hn.2.1.mono hUT (Metric.ball_subset_closedBall.trans hZ),
      fun z hz => hn.2.2.1 z (hUT hz)⟩

/-- At any meeting of two genuine regular tangent charts one may choose
coordinate neighborhoods on which the actual physical inverse overlap converges
to the smooth limiting transition in every spatial derivative. -/
theorem exists_local_mapCInf_physicalTransition {r : ℕ → ℝ} {t : ℝ}
    (hr : Tendsto r atTop (𝓝 t)) (hK : t ∈ interior K.lim.times)
    (hL : t ∈ interior L.lim.times) {p : K.lim.Carrier} {q : L.lim.Carrier}
    (hpq : K.lim.toSpaceTime (p, ⟨t, interior_subset hK⟩) =
      L.lim.toSpaceTime (q, ⟨t, interior_subset hL⟩)) :
    ∃ (a : PartialDiffeomorph (𝓡 L.lim.dim) (𝓡 K.lim.dim) (Euc L.lim.dim) K.lim.Carrier ∞)
      (b : PartialDiffeomorph (𝓡 L.lim.dim) (𝓡 L.lim.dim) (Euc L.lim.dim) L.lim.Carrier ∞)
      (x y : Euc L.lim.dim) (U : Set (Euc L.lim.dim)) (τ : Euc L.lim.dim → Euc L.lim.dim),
      IsOpen U ∧ x ∈ U ∧ U ⊆ a.source ∧ a x = p ∧ b y = q ∧ τ x = y ∧ MapsTo τ U b.source ∧
      ContDiffOn ℝ ∞ τ U ∧
      (∀ z ∈ U, K.lim.toSpaceTime (a z, ⟨t, interior_subset hK⟩) =
        L.lim.toSpaceTime (b (τ z), ⟨t, interior_subset hL⟩)) ∧
      MapCInfConvergenceOnCompacts U
        (fun n => b.symm ∘ B.physicalTransition K L n (r n) ∘ a) τ := by
  obtain ⟨a, b, x, y, U, τ, hU, hx, hUa, ha, hb, hτ, hm, hd, he, hc, _⟩ :=
    B.exists_local_smooth_physicalTransition K L hr hK hL hpq
  exact ⟨a, b, x, y, U, τ, hU, hx, hUa, ha, hb, hτ, hm, hd, he, hc⟩

end BryantBlueprint.PhysicalSourceSlabs
