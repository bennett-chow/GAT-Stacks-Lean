/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Neck.LevelNeckSweep
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Neck.PositiveInwardSide

/-!
# Coverage by a scale family of steady spherical necks

For a separating collar with an exact potential level at its middle, either
orientation of the potential selects an inward side. The scalar and radial
Ricci pinching there makes that side relatively compact by the weighted
distance comparison. Overlapping spherical necks with controlled curvature
therefore cover the complement of a compact set.
-/

open Bundle Set Filter Metric Manifold Function Topology
open scoped Topology ContDiff Manifold
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Topology.ThreeManifold

noncomputable section
namespace BryantBlueprint.SphericalEnd
local notation "I₄" => 𝓘(ℝ, Euc 4)
variable {M : Type*} [MetricSpace M] [ChartedSpace (Euc 4) M] [IsManifold I₄ ∞ M]
  [SigmaCompactSpace M] [ConnectedSpace M] [LocallyPathConnectedSpace M]
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable [RiemannianBundle (fun x : M ↦ TangentSpace I₄ x)] [IsRiemannianManifold I₄ M]
  [CompleteSpace M] [IsContinuousRiemannianBundle (Euc 4) (fun x : M ↦ TangentSpace I₄ x)]
  [ProperSpace M]

/-- The side with smaller potential close to the middle has compact closure.
The strict radial Ricci inequality is required only on the middle. -/
theorem compact_side_of_pinched_level_collar (g : SmoothRiemannianMetric I₄ M)
    (hg : IsMetricNorm (I := I₄) (M := M) g) (f : C^∞⟮I₄, M; ℝ⟯)
    (hs : gradientRicciSoliton g (-f) 0) {B : ℝ} (hB : 0 ≤ B)
    (hE : ∀ x, hamiltonEnergy g f x = B ^ 2) (hR : ∀ x, 0 ≤ metricScalarAt g x)
    (e : RoundLink × ℝ → M) (he : IsOpenEmbedding e)
    (hsep : ¬ IsConnected (levelNeckCollar e he).complement) {d a : ℝ} (hd : 0 < d)
    (hlevel : ∀ y, f (e (y, 0)) = a)
    (hside : (∀ y t, t ∈ Ioo (-d) 0 → f (e (y, t)) < a) ∨
      (∀ y t, t ∈ Ioo 0 d → f (e (y, t)) < a))
    (hpin : ∀ y, let x := e (y, 0)
      let V := gradFun g f x
      2 * ricciTensor g x V V < metricScalarAt g x * normGradSqFun g f x) :
    IsCompact (closure (levelNeckCollar e he).negativeSide) ∨
      IsCompact (closure (levelNeckCollar e he).positiveSide) := by
  let c := levelNeckCollar e he
  let K := range (fun z => e (z, 0))
  have hK : IsCompact K :=
    isCompact_range (he.continuous.comp (continuous_id.prodMk continuous_const))
  have hne : K.Nonempty := range_nonempty _
  have hp (x : M) (hx : x ∈ K) : 2 * ricciTensor g x (gradFun g f x) (gradFun g f x) <
      metricScalarAt g x * normGradSqFun g f x := by obtain ⟨y, rfl⟩ := hx; exact hpin y
  have hband (y : RoundLink) : openCollarBand e d ∈ 𝓝 (e (y, 0)) :=
    (he.isOpenMap _ (isOpen_univ.prod isOpen_Ioo)).mem_nhds
      ⟨(y, 0), ⟨mem_univ _, neg_lt_zero.mpr hd, hd⟩, rfl⟩
  rcases hside with hl | hr
  · left
    apply isCompact_closure_of_radially_pinched_steady_level g hg f hs hB hE hR hK hne
      c.isOpen_negativeSide (c.frontier_negativeSide_of_disconnected hsep).subset _ hp
    rintro _ ⟨y, rfl⟩
    filter_upwards [hband y] with x hx hneg
    obtain ⟨⟨z,t⟩, hzt, rfl⟩ := hx
    rw [hlevel]
    exact hl z t ⟨hzt.2.1, (c.toFun_mem_negativeSide_iff hsep z t).mp hneg⟩
  · right
    apply isCompact_closure_of_radially_pinched_steady_level g hg f hs hB hE hR hK hne
      c.isOpen_positiveSide (c.frontier_positiveSide_of_disconnected hsep).subset _ hp
    rintro _ ⟨y, rfl⟩
    filter_upwards [hband y] with x hx hpos
    obtain ⟨⟨z,t⟩, hzt, rfl⟩ := hx
    rw [hlevel]
    exact hr z t ⟨(c.toFun_mem_positiveSide_iff hsep z t).mp hpos, hzt.2.2⟩

/-- Cocompact coverage by spherical necks and arbitrarily large relatively
compact potential-level caps. The topology of the two sides is derived from
the whole family, and the compact side from the steady equation. -/
theorem exists_level_caps_of_pinched_steady_necks [NoncompactSpace M]
    {T : Type*} [TopologicalSpace T] [PreconnectedSpace T] (i₀ : T)
    (g : SmoothRiemannianMetric I₄ M) (hg : IsMetricNorm (I := I₄) (M := M) g)
    (f : C^∞⟮I₄, M; ℝ⟯) (hs : gradientRicciSoliton g (-f) 0) {B : ℝ} (hB : 0 ≤ B)
    (hE : ∀ x, hamiltonEnergy g f x = B ^ 2) (hR : ∀ x, 0 < metricScalarAt g x)
    (e : T → RoundLink × ℝ → M) (he : ∀ i, IsOpenEmbedding (e i))
    (b : T → ℝ) (hb : ∀ i, 0 < b i) (z : T → M) (r : T → ℝ)
    (hr : Continuous r) (hp : ∀ i, 0 < r i)
    (hsmall : ∀ i, collarBand (e i) ⊆ ball (z i) (r i))
    (hbig : ∀ i, ball (z i) (6 * r i) ⊆ openCollarBand (e i) (b i))
    (ho : ∀ i, ∀ᶠ j in 𝓝 i, (ball (z i) (r i) ∩ ball (z j) (r j)).Nonempty)
    (hcurv : ∀ ε > 0, ∃ j, ∀ x ∈ collarBand (e j), metricScalarAt g x < ε)
    (hlevels : ∀ i, ∃ a d : ℝ, 0 < d ∧ (∀ y, f (e i (y, 0)) = a) ∧
      ((∀ y t, t ∈ Ioo (-d) 0 → f (e i (y, t)) < a) ∨
        (∀ y t, t ∈ Ioo 0 d → f (e i (y, t)) < a)))
    (hpin : ∀ i y, let x := e i (y, 0)
      let V := gradFun g f x
      2 * ricciTensor g x V V < metricScalarAt g x * normGradSqFun g f x)
    (hsc : ∀ i x, x ∈ openCollarBand (e i) (b i) → metricScalarAt g x < B ^ 2) :
    ∃ K : Set M, IsCompact K ∧ (Kᶜ ⊆ ⋃ i, openCollarBand (e i) (b i)) ∧
      ∀ x : M, ∃ U : Set M, IsOpen U ∧ IsCompact (closure U) ∧ x ∈ U ∧
        ∃ a : ℝ, ∀ y ∈ frontier U, f y = a := by
  apply exists_cover_and_level_caps_of_compact_side i₀ e he _ b hb z r hr hp hsmall hbig ho
    (metricScalarAt g) f (metricScalar_smooth g).continuous hR f.contMDiff.continuous hcurv _
    (C := B ^ 2) _ hsc
  · intro i hsep
    obtain ⟨a, d, hd, hlevel, hside⟩ := hlevels i
    exact compact_side_of_pinched_level_collar g hg f hs hB hE (fun x => (hR x).le)
      (e i) (he i) hsep hd hlevel hside (hpin i)
  · intro i
    obtain ⟨a, _, _, hl, _⟩ := hlevels i
    exact ⟨a, hl⟩
  · intro x hx
    exact scalar_eq_hamiltonConstant_of_localExtr g f hE hx

end BryantBlueprint.SphericalEnd
