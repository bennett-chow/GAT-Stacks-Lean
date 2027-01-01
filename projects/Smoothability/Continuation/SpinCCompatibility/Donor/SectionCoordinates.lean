import Continuation.SpinCCompatibility.Donor.DiracFiniteEstimates
/-! Selected donor declarations for the generic native H1 Dirac producer.
Exact revisions, source ranges and proof adaptations are in Evidence/donor-provenance.json. -/
noncomputable section

namespace IndexTheory.Index.HermitianSectionLocalL2
open Bundle MeasureTheory Filter
open scoped Manifold ContDiff Topology
open HermitianSectionL2

variable {M : Type*} [TopologicalSpace M]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  {V : M → Type*} [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℂ (V x)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [UnitaryAtlas F V]

lemma norm_trivializationAt (x₀ x : M) (hx : x ∈ (trivializationAt F V x₀).baseSet) (v : V x) :
    ‖((trivializationAt F V x₀) ⟨x,v⟩).2‖ = ‖v‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [norm_sq_eq_re_inner (𝕜 := ℂ), norm_sq_eq_re_inner (𝕜 := ℂ)]
  exact congrArg RCLike.re (UnitaryAtlas.inner_trivializationAt x₀ x hx v v)

end IndexTheory.Index.HermitianSectionLocalL2

noncomputable section
namespace IndexTheory.Index.Spin4.DiracChartEstimate4
open Bundle Filter Set Manifold DifferentialGeometry
open HermitianSectionChartL2 HermitianSectionH1
open DifferentialGeometry.Analysis.Sobolev.Chart
open scoped Manifold ContDiff Topology
open scoped IndexTheory.Index.ComplexSmoothSections
section CutoffSections
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [InnerProductSpace ℂ F] [IsScalarTower ℝ ℂ F]
  {V : M → Type*} [∀ x, NormedAddCommGroup (V x)]
  [∀ x, InnerProductSpace ℂ (V x)] [∀ x, Module ℝ (V x)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V]
  [VectorBundle ℂ F V] [VectorBundle ℝ F V]

omit [InnerProductSpace ℂ F] [IsScalarTower ℝ ℂ F]
  [∀ x, InnerProductSpace ℂ (V x)] [VectorBundle ℂ F V] in
/-- Multiplication by a genuine smooth cutoff is performed on the original
smooth-section carrier and has the expected closed norm-support. -/
theorem tsupport_norm_cutoff_section (ρ : C^∞⟮I, M; ℝ⟯)
    (s : ContMDiffSection I F ∞ V) :
    tsupport (fun x => ‖(ρ • s) x‖) ⊆ tsupport (ρ : M → ℝ) := by
  apply closure_mono
  intro x hx
  change ‖(ρ • s) x‖ ≠ 0 at hx
  change ρ x ≠ 0
  intro hz
  apply hx
  change ‖ρ x • s x‖ = 0
  rw [hz, zero_smul, norm_zero]

omit [IsScalarTower ℝ ℂ F] in
/-- The cutoff coordinate map is exactly the coordinate of the cutoff
section wherever the actual bundle trivialization is valid. -/
theorem cutoffCoordinates_eq_trivialization_cutoff (b : M) (ρ : C^∞⟮I, M; ℝ⟯)
    (s : ContMDiffSection I F ∞ V) {x : M}
    (hx : x ∈ (trivializationAt F V b).baseSet) :
    cutoffCoordinates I b ρ s x =
      (trivializationAt F V b ⟨x, (ρ • s) x⟩).2 := by
  rw [cutoffCoordinates,
    (trivializationAt F V b).coe_linearMapAt_of_mem (R := ℂ) hx]
  have hc := (trivializationAt F V b).coe_linearMapAt_of_mem (R := ℝ) hx
  change ρ x • (trivializationAt F V b ⟨x, s x⟩).2 =
    (trivializationAt F V b ⟨x, ρ x • s x⟩).2
  rw [← congrFun hc (s x), ← congrFun hc (ρ x • s x), map_smul]

/-- Actual bundle coordinates, set to zero by `linearMapAt` outside the
trivialization. Smoothness is derived below for supported sections. -/
def sectionCoordinates (b : M) (s : ContMDiffSection I F ∞ V) (x : M) : F :=
  (trivializationAt F V b).linearMapAt ℂ x (s x)

omit [IsScalarTower ℝ ℂ F] [∀ x, Module ℝ (V x)] [VectorBundle ℝ F V] in
theorem sectionCoordinates_tsupport (b : M) (s : ContMDiffSection I F ∞ V) :
    tsupport (sectionCoordinates b s) ⊆ tsupport (fun x => ‖s x‖) := by
  apply closure_mono
  intro x hx
  change (trivializationAt F V b).linearMapAt ℂ x (s x) ≠ 0 at hx
  change ‖s x‖ ≠ 0
  intro hn
  apply hx
  rw [norm_eq_zero.mp hn, map_zero]

omit [IsScalarTower ℝ ℂ F] [∀ x, Module ℝ (V x)] [VectorBundle ℝ F V] in
theorem norm_sectionCoordinates [HermitianSectionL2.UnitaryAtlas F V]
    (b : M) (s : ContMDiffSection I F ∞ V)
    (hs : tsupport (fun x => ‖s x‖) ⊆ (trivializationAt F V b).baseSet) (x : M) :
    ‖sectionCoordinates b s x‖ = ‖s x‖ := by
  by_cases hx : s x = 0
  · simp only [sectionCoordinates, hx, map_zero, norm_zero]
  · have hxb := hs (subset_tsupport (fun y => ‖s y‖) (by simpa only [Function.mem_support,
      norm_ne_zero_iff] using hx))
    rw [sectionCoordinates, (trivializationAt F V b).coe_linearMapAt_of_mem (R := ℂ) hxb]
    exact HermitianSectionLocalL2.norm_trivializationAt b x hxb (s x)

omit [IsScalarTower ℝ ℂ F] in
theorem contMDiff_sectionCoordinates [ContMDiffVectorBundle ∞ F V I]
    (b : M) (s : ContMDiffSection I F ∞ V)
    (hs : tsupport (fun x => ‖s x‖) ⊆ (trivializationAt F V b).baseSet) :
    ContMDiff I 𝓘(ℝ, F) ∞ (sectionCoordinates b s) := by
  apply contMDiff_of_tsupport
  intro x hx
  have hxb := hs (sectionCoordinates_tsupport b s hx)
  have hc := ((trivializationAt F V b).contMDiffAt_section_iff hxb).mp s.contMDiff.contMDiffAt
  apply hc.congr_of_eventuallyEq
  filter_upwards [(trivializationAt F V b).open_baseSet.mem_nhds hxb] with y hy
  exact congrFun ((trivializationAt F V b).coe_linearMapAt_of_mem (R := ℂ) hy) (s y)

end CutoffSections

end IndexTheory.Index.Spin4.DiracChartEstimate4
