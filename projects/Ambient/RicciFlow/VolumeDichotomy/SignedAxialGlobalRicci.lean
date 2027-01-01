/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.SignedAxialGlobalScalar
import RicciFlow.VolumeDichotomy.SignedAxialGlobalCutoff

/-! # The invariant axial Ricci scalar near a compact line support -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Bundle Filter Set DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open scoped Manifold ContDiff Topology BigOperators
namespace RicciFlow.VolumeDichotomy
variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M]

/-- The actual smooth axial Ricci scalar of a local smooth field. -/
def axialRicciScalar (g : SmoothRiemannianMetric I M)
    (n : SmoothTangentField (I := I) (M := M)) : C^∞⟮I, M; ℝ⟯ := by
  refine ⟨fun x => ricciTensor g x (n x) (n x), ?_⟩
  intro x
  have hh := tensor0SField_eval_smooth_slots_contMDiffAt (metricRicci g) ![n,n] x
  have heq (y : M) : metricRicci g y (fun a => (![n,n] a) y) =
      ricciTensor g y (n y) (n y) := by
    have hv : (fun a => (![n,n] a) y) = vec2 (n y) (n y) := by
      funext a; fin_cases a <;> rfl
    simpa only [metricRicci_apply,hv] using
      metricRicciAt_apply_eq_ricciTensor g y (n y) (n y)
  simpa only [heq] using hh

/-- The Ricci value of an unoriented unit-line atlas has a genuine smooth
global extension near each compact subset of the rank-one region. -/
theorem exists_axial_global_ricci_near_compact [SigmaCompactSpace M]
    {ι : Type*} (g : SmoothRiemannianMetric I M)
    {K Ω : Set M} (hK : IsCompact K) (hΩ : IsOpen Ω) (hKΩ : K ⊆ Ω)
    (U : ι → Set M) (hU : ∀ i, IsOpen (U i))
    (hcover : ∀ x ∈ Ω, ∃ i, x ∈ U i)
    (n : ι → SmoothTangentField (I := I) (M := M))
    (hcompat : ∀ i j x, x ∈ U i → x ∈ U j →
      bianchiLineTensor g (n i) x = bianchiLineTensor g (n j) x)
    (hunit : ∀ i x, x ∈ U i → g.inner x (n i x) (n i x) = 1) :
    ∃ r : C^∞⟮I, M; ℝ⟯, ∀ i x, x ∈ K → x ∈ U i →
      ∀ᶠ y in 𝓝 x, r y = ricciTensor g y (n i y) (n i y) := by
  let _ : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional I
  obtain ⟨V,hVo,hKV,hVΩ⟩ := hK.exists_isOpen_closure_subset (hΩ.mem_nhdsSet.mpr hKΩ)
  obtain ⟨χ,hχone,hχzero,_⟩ := exists_contMDiffMap_one_nhds_of_subset_interior I
    hK.isClosed (hKV.trans hVo.subset_interior_closure) (n := (⊤ : ℕ∞))
  let W : Option ι → Set M := fun i => i.elim (closure V)ᶜ U
  let s : Option ι → C^∞⟮I, M; ℝ⟯ :=
    fun i => i.elim 0 (fun j => χ * χ * axialRicciScalar g (n j))
  have hW : ∀ i, IsOpen (W i) := by
    intro i; cases i with
    | none => exact isClosed_closure.isOpen_compl
    | some i => exact hU i
  have hc : ∀ x, ∃ i, x ∈ W i := by
    intro x
    by_cases hx : x ∈ closure V
    · obtain ⟨i,hi⟩ := hcover x (hVΩ hx)
      exact ⟨some i,hi⟩
    · exact ⟨none,hx⟩
  have hp : ∀ i j x, x ∈ W i → x ∈ W j → s i x = s j x := by
    intro i j x hi hj
    cases i with
    | none =>
      cases j with
      | none => rfl
      | some j => simp [s,hχzero x hi]
    | some i =>
      cases j with
      | none => simp [s,hχzero x hj]
      | some j =>
        have he := axial_ricci_eq_of_line_tensor_eq g (n i) (n j) x
          (hunit j x hj) (hcompat i j x hi hj)
        simp [s,axialRicciScalar,he]
  obtain ⟨r,hr⟩ := exists_axial_global_scalar W hW hc s hp
  refine ⟨r,fun i x hx hi => ?_⟩
  have hχ : ∀ᶠ y in 𝓝 x, χ y = 1 := hχone.filter_mono (nhds_le_nhdsSet hx)
  filter_upwards [hχ,(hU i).mem_nhds hi] with y hy hyi
  rw [hr (some i) y hyi]
  simp [s,axialRicciScalar,hy]

end RicciFlow.VolumeDichotomy
