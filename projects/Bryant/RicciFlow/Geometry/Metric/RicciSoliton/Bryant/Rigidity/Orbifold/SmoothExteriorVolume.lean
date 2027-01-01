/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.Orbifold.ExteriorCoordinates
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.Orbifold.NormalVolume
import DifferentialGeometry.Analysis.Integration.Measure.PullbackPartial

/-! # The regular exterior has exactly its ordinary Riemannian volume

Each regular centered chart has degree one. The local smooth isometry determined by
the original tensor transports volume to the exterior. Gluing gives equality of the
full Borel measures, hence pullback for arbitrary integrable scalar representatives. -/

set_option autoImplicit false
noncomputable section
open Set Filter Manifold MeasureTheory BryantBlueprint
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology ENNReal

namespace BryantOrbifold

theorem restrict_eq_of_locally_eq {X : Type*} [TopologicalSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {μ ν : Measure X} {U : Set X}
    (hU : MeasurableSet U) (h : ∀ x ∈ U, ∃ W, IsOpen W ∧ x ∈ W ∧
      ∀ s : Set X, MeasurableSet s → s ⊆ W → μ s = ν s) : μ.restrict U = ν.restrict U := by
  apply le_antisymm
  · have hle : μ.restrict U ≤ ν := restrict_le_of_locally_le hU fun x hx => by
      obtain ⟨W, ho, hw, he⟩ := h x hx
      exact ⟨W, ho, hw, fun s hs hsub => (he s hs hsub).le⟩
    simpa only [Measure.restrict_restrict hU, inter_self] using
      Measure.restrict_mono (Subset.refl U) hle
  · have hle : ν.restrict U ≤ μ := restrict_le_of_locally_le hU fun x hx => by
      obtain ⟨W, ho, hw, he⟩ := h x hx
      exact ⟨W, ho, hw, fun s hs hsub => (he s hs hsub).ge⟩
    simpa only [Measure.restrict_restrict hU, inter_self] using
      Measure.restrict_mono (Subset.refl U) hle

namespace SmoothExterior
variable {X : Type*} [TopologicalSpace X] [SecondCountableTopology X] {A : Atlas X}
  {g : RiemannianMetric A} {f : SmoothFunction A}
  {N : Type*} [TopologicalSpace N] [ChartedSpace V N] [IsManifold model ∞ N]
  [T2Space N] [SigmaCompactSpace N] (E : SmoothExterior g f N)
private local instance : MeasurableSpace X := borel X
private local instance : BorelSpace X := ⟨rfl⟩
private local instance : MeasurableSpace N := borel N
private local instance : BorelSpace N := ⟨rfl⟩

/-- On its regular exterior the orbifold Riemannian volume is the actual smooth
Riemannian volume, pushed forward by the specified open parametrization. -/
theorem map_volume {μ : Measure X} (hμ : g.HasVolume μ) :
    Measure.map E.project (riemannianVolumeMeasure (I := model) (M := N) E.metric) =
      μ.restrict E.project.target := by
  let ν := riemannianVolumeMeasure model N E.metric
  have hemb := E.project.isOpenEmbedding E.full_source
  have hme := hemb.continuous.measurable
  have ha : ∀ᵐ x ∂(ν.map E.project), x ∈ E.project.target :=
    (ae_map_iff hme.aemeasurable E.project.open_target.measurableSet).mpr
      (.of_forall fun y => E.project.map_source (E.mem_source y))
  change ν.map E.project = μ.restrict E.project.target
  rw [← Measure.restrict_eq_self_of_ae_mem ha]
  apply restrict_eq_of_locally_eq E.project.open_target.measurableSet
  intro p hp
  let c := A.chart p
  let _ : MeasurableSpace c.Domain := borel c.Domain
  let _ : BorelSpace c.Domain := ⟨rfl⟩
  let z := c.origin
  have hz : c.project z ∈ E.project.target := (A.center p).symm ▸ hp
  let F := E.project.symm ∘ c.project
  obtain ⟨T, hzT, hT⟩ := E.coordinates p z hz
  let U : TopologicalSpace.Opens c.Domain := ⟨T.source ∩ c.project ⁻¹' E.project.target,
    T.open_source.inter (E.project.open_target.preimage c.continuous_project)⟩
  have hπ := A.injective_project_of_regular p (E.regular p hp)
  have : Subsingleton c.group := E.regular p hp
  have hcard : Nat.card c.group = 1 := Nat.card_eq_one_iff_unique.mpr ⟨inferInstance, inferInstance⟩
  have hmap (w : c.Domain) (hw : w ∈ U) : E.project (T w) = c.project w := by
    rw [← hT hw.1]
    exact E.project.right_inv hw.2
  have hmetric (w : c.Domain) (hw : w ∈ U) (a b : TangentSpace model w) :
      (g.lift p).inner w a b = E.metric.inner (T w)
        (mfderiv model model T w a) (mfderiv model model T w b) := by
    have he : F =ᶠ[𝓝 w] T := by
      filter_upwards [T.open_source.mem_nhds hw.1] with y hy
      exact hT hy
    have hd := he.mfderiv_eq (I := model) (I' := model)
    have hh := E.inner p w hw.2 a b
    change _ = E.metric.inner (F w) (mfderiv model model F w a) (mfderiv model model F w b) at hh
    have hd' (v : TangentSpace model w) : mfderiv model model F w v = mfderiv model model T w v :=
      DFunLike.congr_fun hd v
    rwa [hd' a, hd' b, he.self_of_nhds] at hh
  refine ⟨c.project '' (U : Set c.Domain), c.open_project _ U.isOpen, ⟨z, ⟨hzT, hz⟩, A.center p⟩,
    fun S hS hsub => ?_⟩
  let B := c.project ⁻¹' S
  have hB : @MeasurableSet c.Domain (borel _) B := c.continuous_project.measurable hS
  have hBU : B ⊆ U := by
    intro w hw
    obtain ⟨v, hv, heq⟩ := hsub hw
    exact hπ heq ▸ hv
  have hpre : E.project ⁻¹' S = T '' B := by
    ext y
    constructor
    · intro hy
      obtain ⟨v, hv, he⟩ := hsub hy
      refine ⟨v, ?_, hemb.injective ((hmap v hv).trans he)⟩
      change c.project v ∈ S
      rwa [he]
    · rintro ⟨v, hv, rfl⟩
      change E.project (T v) ∈ S
      rwa [hmap v (hBU hv)]
  have hv := setLIntegral_image_partialDiffeomorph T (g.lift p) E.metric U
    (fun w hw => hw.1) hmetric hB hBU (fun _ => (1 : ℝ≥0∞))
  simp only [setLIntegral_one] at hv
  rw [Measure.map_apply hme hS, hpre, hμ p S hS (hsub.trans (image_subset_range _ _))]
  change ν (T '' B) =
    riemannianVolumeMeasure model c.Domain (g.lift p) B / (Nat.card c.group : ℝ≥0∞)
  rwa [hcard, Nat.cast_one, div_one]

/-- Weighted orbifold integrability gives weighted Lebesgue integrability of this scalar
in its normal-flow chart at infinity. -/
theorem integrable_half_exp {μ : Measure X} (hμ : g.HasVolume μ)
    (C : NormalEndChart E.metric E.potential) (u : X → ℝ) {b : ℝ} (hb : 0 < b)
    (hu : Integrable (fun p => Real.exp (b * f p) * |u p|) μ)
    {m : ℕ} {S : ℝ} (hco : ∀ x : V, S < ‖x‖ → ∀ z : V, ‖z‖ ^ 2 ≤ ‖x‖ ^ m * C.gram x z z) :
    ∃ R > C.start, IntegrableOn (fun x : V => Real.exp (b / 2 * ‖x‖) * |u (E.project (C.chart x))|)
      {x | R < ‖x‖} volume := by
  have htransfer := C.integrable_half_exp (u ∘ E.project) hb (m := m) (S := S)
  have hI := fun h => htransfer h hco
  apply NormalEndChart.integrableOn_defaultVolume_of_borel_exists
  apply hI
  have hu' := hu.integrableOn (s := E.project.target)
  rw [IntegrableOn, ← E.map_volume hμ,
    (E.project.isOpenEmbedding E.full_source).measurableEmbedding.integrable_map_iff] at hu'
  change Integrable (fun y : N => Real.exp (b * f (E.project y)) * |u (E.project y)|) _ at hu'
  simp only [E.potential_project] at hu'
  exact hu'

end SmoothExterior
end BryantOrbifold
