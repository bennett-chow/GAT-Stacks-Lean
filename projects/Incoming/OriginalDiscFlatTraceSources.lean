/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscFlatTrace
import OriginalDiscFlatChartSources

/-! # One local comparison before choosing the physical metric -/
noncomputable section
open Set Filter MeasureTheory ContinuousAlternatingMap Manifold Bundle
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.ComplexDifferential.ClosedForm
open DifferentialGeometry.ComplexDifferential.Kahler
open DifferentialGeometry.ComplexDifferential.Semipositive
open DifferentialGeometry.ComplexDifferential.DivisorNormal
open DifferentialGeometry.ComplexDifferential.CoordinateLog
open DifferentialGeometry.ComplexDifferential.CoordinateCrossing
open ComplexManifold ComplexManifold.PotentialCurrent
open ComplexManifold.PotentialCurrent.PositivityStokes
namespace DifferentialGeometry.PDE.RicciFlow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
attribute [local instance] ComplexManifold.realIsManifold
attribute [local instance] DifferentialGeometry.normedAddCommGroupTangentSpace
  DifferentialGeometry.normedSpaceTangentSpace
local notation "II" => 𝓘(ℝ, E)
variable [T2Space M] [SigmaCompactSpace M]
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Geometry.Connection

open DifferentialGeometry.Geometry.Curvature

open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.ComplexDifferential.KahlerDirichletHessian
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.VectorField
open scoped InnerProductSpace ENNReal
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

open DifferentialGeometry.Analysis.Parabolic.TimeSobolev

/-- At any chart point with a nonzero lift choose a single
holomorphic comparison on an open before choosing a metric. -/
def nativeDiscChartTraceContract : Prop :=
  ∀ {β : Type*} [Fintype β] (c : OpenPartialHomeomorph M E) (p : M)
    (Z : E → β → ℂ) (L : M → ℝ),
    c ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ M → p ∈ c.source →
    (∃ i, Z (c p) i ≠ 0) → (∀ᶠ x in 𝓝 (c p), ContDiffAt ℂ ∞ Z x) →
    ContMDiff II 𝓘(ℝ) ∞ L →
    (L ∘ c.symm =ᶠ[𝓝 (c p)] fun y => Real.log (∑ i, ‖Z y i‖ ^ 2)) →
    ∃ (V : TopologicalSpace.Opens M) (hp : p ∈ V) (f : V → EuclideanSpace ℂ β),
      ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, EuclideanSpace ℂ β) ∞ f ∧ f ⟨p, hp⟩ = 0 ∧
      let d := fun y => 1 + ‖f y‖ ^ 2
      let u := Real.log ∘ d
      ContMDiff II 𝓘(ℝ) ∞ u ∧
      ∀ g : SmoothRiemannianMetric II V, CanonicalKahlerPotential.IsKahler g →
        let : InnerProductSpace ℝ (EuclideanSpace ℂ β) := InnerProductSpace.complexToReal
        let e := CurvedMapEnergy.energy g (euclideanMetric (E := EuclideanSpace ℂ β)) f
        let Δ := laplacian (LeviCivita g) g
        let v := L ∘ (Subtype.val : V → M)
        (∀ y, Δ v y = Δ u y ∧ 4 * e y ≤ d y ^ 2 * Δ v y) ∧
        Δ v ⟨p, hp⟩ = 4 * e ⟨p, hp⟩

open private restricted_atlas from OriginalDiscPullbackMetricSources
open private disc_norm_log_smooth from RicciFlow.Geometry.Flow.RicciFlow.NativeDiscFlatTrace

omit [SigmaCompactSpace M] in
/-- Choose the lift and shrink the chart once. Every admissible
metric uses the same local map, with equality at the center. -/
theorem native_disc_chart_trace : nativeDiscChartTraceContract (E := E) (M := M) := by
  intro β _ c p Z L hc hp hn hd hL hZ
  let G := fun y => Real.log (∑ i, ‖Z y i‖ ^ 2)
  obtain ⟨F, hF, hcomp, hcent⟩ := native_disc_flat_contact Z (c p) hn hd
  obtain ⟨O, hO, ho, hcp⟩ := mem_nhds_iff.mp (inter_mem hcomp hZ.eventuallyEq_nhds)
  let V : TopologicalSpace.Opens M := ⟨c.source ∩ c ⁻¹' O, c.isOpen_inter_preimage ho⟩
  have hpV : p ∈ V := ⟨hp, hcp⟩
  have hnV : Nonempty V := ⟨⟨p, hpV⟩⟩
  let C := c.subtypeRestr hnV
  have hc' := restricted_atlas V hnV c hc
  have hs (y : V) : y ∈ C.source := by
    rw [show C.source = Subtype.val ⁻¹' c.source from c.subtypeRestr_source hnV]
    exact y.property.1
  let f := F ∘ C
  have hf : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, EuclideanSpace ℂ β) ∞ f := by
    intro y
    have hd' : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, EuclideanSpace ℂ β) ∞ F (C y) :=
      contMDiffAt_iff_contDiffAt.mpr (hO y.property.2).1.1
    exact hd'.comp y (contMDiffAt_of_mem_maximalAtlas hc' (hs y))
  refine ⟨V, hpV, f, hf, hF, ?_⟩
  intro d u
  refine ⟨disc_norm_log_smooth f hf, ?_⟩
  intro g hg hreal e Δ v
  have hv : ContMDiff II 𝓘(ℝ) ∞ v := hL.comp contMDiff_subtype_val
  have htest (y : V) :
      (Δ v y = Δ u y ∧ 4 * e y ≤ d y ^ 2 * Δ v y) ∧
        (C y = c p → Δ v y = 4 * e y) := by
    let z := C y
    have hz : z ∈ C.target := C.map_source (hs y)
    have hcz : C.symm z = y := C.left_inv (hs y)
    have hmem : z ∈ O := y.property.2
    obtain ⟨⟨hdf, hU, hB⟩, he⟩ := hO hmem
    have hgl : v ∘ C.symm =ᶠ[𝓝 z] G := by
      filter_upwards [C.open_target.mem_nhds hz, he] with q hq h'
      exact (congrArg L (c.subtypeRestr_symm_apply hnV hq)).trans h'
    have hgf : f ∘ C.symm =ᶠ[𝓝 z] F := by
      filter_upwards [C.open_target.mem_nhds hz] with q hq
      exact congrArg F (C.right_inv hq)
    have hgu : u ∘ C.symm =ᶠ[𝓝 z] (fun q => Real.log (1 + ‖F q‖ ^ 2)) :=
      hgf.fun_comp (fun t => Real.log (1 + ‖t‖ ^ 2))
    have hl (w) : nativeDiscLevi (v ∘ C.symm) z w = nativeDiscLevi G z w := by
      unfold nativeDiscLevi
      rw [(hgl.fderiv (𝕜 := ℝ)).fderiv_eq]
    have hU' (w) : nativeDiscLevi (v ∘ C.symm) z w = nativeDiscLevi (u ∘ C.symm) z w := by
      rw [hl, hU w]
      unfold nativeDiscLevi
      rw [(hgu.fderiv (𝕜 := ℝ)).fderiv_eq]
    have hB' (w) : 2 * ‖fderiv ℂ (f ∘ C.symm) z w‖ ^ 2 ≤
        d (C.symm z) ^ 2 * nativeDiscLevi (v ∘ C.symm) z w := by
      rw [hgf.fderiv_eq, hl, hcz]
      exact hB w
    obtain ⟨_, hvu, hle, heq⟩ := native_disc_flat_trace g hg f v C z hf hv hc' hz hU' hB'
    have hex : z = c p → Δ v (C.symm z) = 4 * e (C.symm z) := by
      intro hz'
      apply heq
      intro w
      change nativeDiscLevi (v ∘ C.symm) z w = 2 * ‖fderiv ℂ (f ∘ C.symm) z w‖ ^ 2
      rw [hl, hgf.fderiv_eq, hz']
      exact hcent w
    have ha : (Δ v (C.symm z) = Δ u (C.symm z) ∧
        4 * e (C.symm z) ≤ d (C.symm z) ^ 2 * Δ v (C.symm z)) ∧
        (z = c p → Δ v (C.symm z) = 4 * e (C.symm z)) := ⟨⟨hvu, hle⟩, hex⟩
    rw [hcz] at ha
    exact ha
  exact ⟨fun y => (htest y).1, (htest ⟨p, hpV⟩).2 rfl⟩

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_disc_chart_trace))

end DifferentialGeometry.PDE.RicciFlow
end
