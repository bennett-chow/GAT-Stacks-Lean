/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeSublevelPatch

/-! # Two-way localization at a regular level -/
noncomputable section
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.VectorField
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Analysis.Sobolev DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open scoped Manifold ContDiff Topology InnerProductSpace NNReal
namespace DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.ComplexDifferential.KahlerDirichletHessian
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
variable [T2Space M] [SigmaCompactSpace M]
private local instance : IsManifold 𝓘(ℝ, E) ∞ M := ComplexManifold.realIsManifold
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

private local instance (U : TopologicalSpace.Opens M) : MeasurableSpace U := borel U
private local instance (U : TopologicalSpace.Opens M) : BorelSpace U := ⟨rfl⟩

open Classical in
/-- Transport via the partial inverse, extended by zero outside the chart. -/
def nativePatchExtension {A B : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] {H G : Type*}
    [TopologicalSpace H] [TopologicalSpace G] {I : ModelWithCorners ℝ A H}
    {J : ModelWithCorners ℝ B G} {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z]
    [ChartedSpace H Y] [ChartedSpace G Z] (Φ : PartialDiffeomorph I J Y Z ∞)
    (f : Y → ℝ) : Z → ℝ :=
  Φ.target.indicator (f ∘ Φ.symm)

variable {ρ : C^∞⟮𝓘(ℝ, E), M; ℝ⟯} {l : ℝ} {x : M}

/-- The actual trace and a common sequence in inward coordinates. Norms
are still measured on the physical manifold. -/
def nativePatchCoordinateTrace (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (P : NativeSublevelPatch ρ l x) (u : M → ℝ) : Prop :=
  let Φ := P.coord
  let L := Φ '' P.K
  let H := {z : ℝ × EuclideanSpace ℝ (Fin P.n) | 0 < z.1}
  let F := nativePatchExtension Φ u
  let μ := (riemannianVolumeMeasure 𝓘(ℝ, E) M g).restrict (domain ρ l)
  let T := fun (v : M → ℝ) y => v y ^ 2 + normGradSqFun g v y
  nativeSublevelPatchTrace g ρ l P.K u ∧ IsCompact L ∧ L ⊆ Φ.target ∧
    tsupport F ⊆ L ∧ ContDiffOn ℝ ∞ F H ∧ (∀ z ∉ H, F z = 0) ∧
    nativePatchExtension Φ.symm F = u ∧
    ∃ v : ℕ → C^∞⟮𝓘(ℝ, E), M; ℝ⟯,
      (∀ j, tsupport (v j : M → ℝ) ⊆ P.K ∩ {y | ρ y < l}) ∧
      (∀ j, let w := nativePatchExtension Φ (v j)
            ContDiff ℝ ∞ w ∧ tsupport w ⊆ L ∩ H ∧ nativePatchExtension Φ.symm w = v j) ∧
      (∀ j, Integrable (T (fun y => u y - v j y)) μ) ∧
      Tendsto (fun j => ∫ y, T (fun z => u z - v j z) y ∂μ) atTop (𝓝 0)

/-- Both directions use the very same chart. Return trials may meet the
boundary and have arbitrary normal derivative there. -/
def nativePatchTransportContract (P : NativeSublevelPatch ρ l x) : Prop :=
  (∀ (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (u : M → ℝ),
    nativeSublevelPatchTrace g ρ l P.K u → nativePatchCoordinateTrace g P u) ∧
  ∀ w : ℝ × EuclideanSpace ℝ (Fin P.n) → ℝ, ContDiff ℝ ∞ w →
    HasCompactSupport w → tsupport w ⊆ P.coord.target → (∀ z, z.1 = 0 → w z = 0) →
    let v := nativePatchExtension P.coord.symm w
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ v ∧ HasCompactSupport v ∧ tsupport v ⊆ P.coord.source ∧
      (∀ y, ρ y = l → v y = 0) ∧ nativePatchExtension P.coord v = w

section Transport

variable {A B : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] {H G : Type*}
    [TopologicalSpace H] [TopologicalSpace G] {I : ModelWithCorners ℝ A H}
    {J : ModelWithCorners ℝ B G} {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z]
    [ChartedSpace H Y] [ChartedSpace G Z] (Φ : PartialDiffeomorph I J Y Z ∞)
    (f : Y → ℝ)

private lemma extend_at {z : Z} (hz : z ∈ Φ.target) :
    nativePatchExtension Φ f z = f (Φ.symm z) :=
  indicator_of_mem hz _

private lemma extend_off {z : Z} (hz : z ∉ Φ.target) :
    nativePatchExtension Φ f z = 0 :=
  indicator_of_notMem hz _

private lemma extend_inverse (hs : tsupport f ⊆ Φ.source) :
    nativePatchExtension Φ.symm (nativePatchExtension Φ f) = f := by
  funext y
  by_cases hy : y ∈ Φ.source
  · exact (extend_at Φ.symm _ hy).trans ((extend_at Φ f (Φ.map_source hy)).trans
      (congrArg f (Φ.left_inv hy)))
  exact (extend_off Φ.symm _ hy).trans
    (image_eq_zero_of_notMem_tsupport (fun h => hy (hs h))).symm

private lemma extend_support [T2Space Z] (hc : HasCompactSupport f)
    (hs : tsupport f ⊆ Φ.source) :
    tsupport (nativePatchExtension Φ f) ⊆ Φ '' tsupport f := by
  have hk : IsCompact (Φ '' tsupport f) :=
    hc.isCompact.image_of_continuousOn (Φ.contMDiffOn.continuousOn.mono hs)
  apply closure_minimal _ hk.isClosed
  intro z hz
  have ht : z ∈ Φ.target := by
    by_contra h
    exact hz (extend_off Φ f h)
  refine ⟨Φ.symm z, subset_tsupport _ ?_, Φ.right_inv ht⟩
  exact fun h => hz ((extend_at Φ f ht).trans h)

private lemma extend_smooth_at [T2Space Z] (hc : HasCompactSupport f)
    (hs : tsupport f ⊆ Φ.source) (z : Z)
    (hf : z ∈ Φ.target → ContMDiffAt I 𝓘(ℝ) ∞ f (Φ.symm z)) :
    ContMDiffAt J 𝓘(ℝ) ∞ (nativePatchExtension Φ f) z := by
  by_cases hz : z ∈ Φ.target
  · have hn := Φ.open_target.mem_nhds hz
    exact ((hf hz).comp z (Φ.symm.contMDiffOn.contMDiffAt hn)).congr_of_eventuallyEq
      (eventuallyEq_of_mem hn (fun _ h => extend_at Φ f h))
  have hn : z ∉ tsupport (nativePatchExtension Φ f) := by
    intro h
    obtain ⟨y, hy, rfl⟩ := extend_support Φ f hc hs h
    exact hz (Φ.map_source (hs hy))
  exact contMDiffAt_const.congr_of_eventuallyEq (notMem_tsupport_iff_eventuallyEq.mp hn)

end Transport

omit [SigmaCompactSpace M] [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) ∞ M] [T2Space M] in
private lemma height_inverse (P : NativeSublevelPatch ρ l x)
    {z : ℝ × EuclideanSpace ℝ (Fin P.n)} (hz : z ∈ P.coord.target) :
    0 < z.1 ↔ ρ (P.coord.symm z) < l := by
  have h := P.height _ (P.coord.map_target hz)
  rw [P.coord.right_inv hz] at h
  rw [h, sub_pos]
  rfl

private lemma coord_trace (P : NativeSublevelPatch ρ l x)
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (u : M → ℝ)
    (h : nativeSublevelPatchTrace g ρ l P.K u) : nativePatchCoordinateTrace g P u := by
  have hs := h.2.1
  have hc : HasCompactSupport u := P.compact_K.of_isClosed_subset (isClosed_tsupport u) hs
  have hi := hs.trans P.inside
  refine ⟨h, P.compact_K.image_of_continuousOn
    (P.coord.contMDiffOn.continuousOn.mono P.inside), ?_,
    (extend_support P.coord u hc hi).trans (image_mono hs), ?_, ?_,
    extend_inverse P.coord u hi, ?_⟩
  · rintro _ ⟨y, hy, rfl⟩
    exact P.coord.map_source (P.inside hy)
  · intro z hz
    apply ContDiffAt.contDiffWithinAt
    rw [← contMDiffAt_iff_contDiffAt, modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
    exact extend_smooth_at P.coord u hc hi z (fun ht => h.1.1 _ ((height_inverse P ht).mp hz))
  · intro z hz
    by_cases ht : z ∈ P.coord.target
    · exact (extend_at P.coord u ht).trans
        (h.1.2.1 _ (fun hy => hz ((height_inverse P ht).mpr hy)))
    exact extend_off P.coord u ht
  obtain ⟨v, hv, hvint, hvlim⟩ := h.2.2
  refine ⟨v, hv, ?_, hvint, hvlim⟩
  intro j w
  have hK := (hv j).trans inter_subset_left
  have hc' : HasCompactSupport (v j : M → ℝ) :=
    P.compact_K.of_isClosed_subset (isClosed_tsupport _) hK
  have hi' := hK.trans P.inside
  refine ⟨?_, ?_, extend_inverse P.coord (v j) hi'⟩
  · rw [contDiff_iff_contDiffAt]
    intro z
    rw [← contMDiffAt_iff_contDiffAt, modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
    exact extend_smooth_at P.coord (v j) hc' hi' z (fun _ => (v j).contMDiff _)
  · intro z hz
    obtain ⟨y, hy, rfl⟩ := extend_support P.coord (v j) hc' hi' hz
    refine ⟨mem_image_of_mem _ (hK hy), ?_⟩
    change 0 < (P.coord y).1
    rw [P.height y (hi' hy), sub_pos]
    exact (hv j hy).2

/-- Move the same strong trace sequence to one side of the flat level.
The inverse direction permits smooth tests with nonzero normal derivative. -/
theorem native_patch_transport (P : NativeSublevelPatch ρ l x) :
    nativePatchTransportContract P := by
  refine ⟨coord_trace P, ?_⟩
  intro w hw hc hs hz v
  have ht := extend_support P.coord.symm w hc hs
  have hk := hc.isCompact.image_of_continuousOn
    (P.coord.symm.contMDiffOn.continuousOn.mono hs)
  refine ⟨?_, hk.of_isClosed_subset (isClosed_tsupport v) ht, ?_, ?_,
    extend_inverse P.coord.symm w hs⟩
  · intro y
    apply extend_smooth_at P.coord.symm w hc hs y
    intro _
    have h := hw.contDiffAt (x := P.coord y)
    rw [← contMDiffAt_iff_contDiffAt, modelWithCornersSelf_prod, ← chartedSpaceSelf_prod] at h
    exact h
  · intro y hy
    obtain ⟨z, hzs, rfl⟩ := ht hy
    exact P.coord.map_target (hs hzs)
  · intro y hy
    by_cases h : y ∈ P.coord.source
    · exact (extend_at P.coord.symm w h).trans (hz (P.coord y) (by
        rw [P.height y h, hy, sub_self]))
    exact extend_off P.coord.symm w h

end DifferentialGeometry.PDE.RicciFlow
end
