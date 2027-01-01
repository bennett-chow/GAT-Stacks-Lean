/-
Copyright (c) 2027 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu outgoing distance proof.
-/
import ResolutionStepInputs

/-! # The compact step from local squared norms on the resolution -/

noncomputable section

open CategoryTheory AlgebraicGeometry HomogeneousLocalization
open Set Filter MeasureTheory ComplexManifold DifferentialGeometry
open ComplexManifold.PotentialCurrent
open DifferentialGeometry.DifferentialForm (exteriorDerivative wedge)
open DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.ComplexDifferential.MixedTrace
open DifferentialGeometry.Integral.Measure
open scoped ContDiff Manifold Topology

namespace MMPCheck.Projective

attribute [local instance] ComplexManifold.realIsManifold
variable {E G : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [TopologicalSpace G] [ChartedSpace E G] [IsManifold 𝓘(ℂ, E) ∞ G]
    [T2Space G] [CompactSpace G]

private local instance : MeasurableSpace G := borel G
private local instance : BorelSpace G := ⟨rfl⟩
local notation "II" => 𝓘(ℝ, E)
local notation "IC" => 𝓘(ℂ, E)
local notation "vol" => riemannianVolumeMeasure II G

open ComplexManifold.PotentialCurrent.PositivityStokes
open DifferentialGeometry.DifferentialForm (add_wedge wedge_comm differentialWedge pullback)
open DifferentialGeometry.PDE.RicciFlow
open Manifold
open FCapacityReferenceVolumeRicciProof
local notation "Sc" => C^∞⟮II, G; ℝ⟯

open DifferentialGeometry.ComplexDifferential.CoordinateCrossing
open DifferentialGeometry.ComplexDifferential.DivisorNormal
open DifferentialGeometry.ComplexDifferential.CoordinateLog

open Bundle
open FCapacityPotentialRicciFlowProof
open private smooth_extension from RicciFlow.Geometry.Flow.RicciFlow.NativeHermitianTest
open private overlap_ddc from RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointkltmetric
open private forms_glue from RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointforms

omit [CompactSpace G] [FiniteDimensional ℂ E] in
private theorem dense_form_eq {S : Set G} (hd : Dense S) (C D : Form E G 2) (p : G)
    (he : ∀ᶠ y in 𝓝 p, y ∈ S → C y = D y) : C p = D p := by
  have closed := isClosed_eq C.contMDiff.continuous D.contMDiff.continuous
  apply TotalSpace.mk_injective (F := E [⋀^Fin 2]→L[ℝ] ℝ) p
  apply closed.closure_subset
  rw [mem_closure_iff_nhds]
  intro U hu
  obtain ⟨y, ⟨hy, eq⟩, hs⟩ := mem_closure_iff_nhds.mp (hd p) _ (inter_mem hu he)
  exact ⟨y, hy, congrArg (TotalSpace.mk' (E := fun z : G =>
    TangentSpace II z [⋀^Fin 2]→L[ℝ] ℝ) (E [⋀^Fin 2]→L[ℝ] ℝ) y) (eq hs)⟩

omit [CompactSpace G] in
private theorem log_piece {t : Sc} (germs : SectionGerms t) (p : G) :
    ∃ L : Sc, ∀ᶠ y in 𝓝 p, 0 < t y → ∀ v w,
      manifoldDdc J L L.contMDiff y ![v,w] =
        -localDdc (fun z => Real.log (t z)) y v w := by
  obtain ⟨f, H, h⟩ := germs p
  obtain ⟨O, hO, ho, hx⟩ := _root_.mem_nhds_iff.mp h
  obtain ⟨L, hL⟩ := smooth_extension (isCompact_singleton (x := p)) ho
    (singleton_subset_iff.mpr hx) (fun z => -Real.log (H z)) (by
      intro z hz
      have r := hO hz
      exact ((Real.contDiffAt_log.mpr r.2.2.1.ne').contMDiffAt.comp z r.2.1).neg)
  refine ⟨L, ?_⟩
  filter_upwards [h.eventually_nhds, (hL p rfl).eventually_nhds] with y hy hLy
  intro ht v w
  obtain ⟨hf, hH, _, he⟩ := hy.self_of_nhds
  have nf : f y ≠ 0 := by
    intro zero
    simp [he, zero] at ht
  let c := chartAt E y
  have hc := mem_chart_source E y
  have reg : ContDiffAt ℝ ∞ (H ∘ c.symm) (c y) := by
    have h' : ContMDiffAt II 𝓘(ℝ) ∞ H (c.symm (c y)) := by rwa [c.left_inv hc]
    exact (h'.comp _ (contMDiffAt_symm_of_mem_maximalAtlas
      (IsManifold.chart_mem_maximalAtlas (I := II) (n := ∞) y) (c.map_source hc))).contDiffAt
  have eq := overlap_ddc y H t f hf nf (hy.mono fun _ hz => hz.2.2.1) reg
    (hy.mono fun _ hz => hz.2.2.2.trans (mul_comm ..)) v w
  change ⇑L =ᶠ[𝓝 y] (fun z => -Real.log (H z)) at hLy
  rw [manifoldDdc_eq_localDdc, localDdc_congr hLy, localDdc_neg, eq]

omit [CompactSpace G] in
/-- On each trivialization take the negative log of the positive metric
factor. Its complex Hessian agrees with the negative log Hessian of the
squared norm where the section is nonzero. Density fixes the value at
every zero before gluing. -/
theorem section_realization (t : Sc) : SectionRealization t := by
  intro germs dense
  choose L hL using log_piece germs
  let B := fun p => manifoldDdc J (L p) (L p).contMDiff
  have matchAt (C : Form E G 2) (y : G)
      (h : ∀ v w, C y ![v,w] = -localDdc (fun z => Real.log (t z)) y v w)
      (hy : 0 < t y) : C y = B y y := by
    ext a
    have ha : ![a 0, a 1] = a := by funext i; fin_cases i <;> rfl
    simpa only [ha] using (h (a 0) (a 1)).trans
      ((hL y).self_of_nhds hy (a 0) (a 1)).symm
  have compat (p : G) : ∀ᶠ y in 𝓝 p, B y y = B p y := by
    filter_upwards [(hL p).eventually_nhds] with y hp
    apply dense_form_eq dense
    filter_upwards [hL y, hp] with z hy hz
    intro ht
    exact (matchAt (B y) z (hy ht) ht).trans (matchAt (B p) z (hz ht) ht).symm
  obtain ⟨C, closed, val⟩ := forms_glue L B (fun _ => rfl) compat
  have eq (y : G) (hy : 0 < t y) : ∀ v w,
      C y ![v,w] = -localDdc (fun z => Real.log (t z)) y v w := by
    rw [val]
    exact (hL y).self_of_nhds hy
  refine ⟨C, ⟨⟨closed, ?_, ?_⟩, eq⟩, ?_⟩
  · intro y
    obtain ⟨f, H, h⟩ := germs y
    obtain ⟨_, _, pos, e⟩ := h.self_of_nhds
    rw [e]
    exact mul_nonneg pos.le (sq_nonneg _)
  · intro y hy v
    rw [eq y hy, neg_neg]
  · intro D hD
    apply ContMDiffSection.ext
    intro p
    apply dense_form_eq dense
    exact Eventually.of_forall fun y hy => (matchAt D y (hD.2 y hy) hy).trans (val y).symm

end MMPCheck.Projective
end
