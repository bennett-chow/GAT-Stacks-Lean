import Continuation.SignatureDeRhamProduct.Functionals
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-! Local cutoffs for original smooth simplices, including their entire closed boundary. -/
noncomputable section
open Manifold DifferentialGeometry MeasureTheory
open scoped Manifold ContDiff

namespace IndexTheory.DeRham

/-- A smooth cut-off function equal to `1` near `Δ^n` and supported in a given open
neighbourhood `W` of `Δ^n`. -/
theorem exists_cutoff_stdSimplexAff {n : ℕ} {W : Set (Fin n → ℝ)} (hW : IsOpen W)
    (hΔ : stdSimplexAff n ⊆ W) :
    ∃ χ : (Fin n → ℝ) → ℝ, ContDiff ℝ ∞ χ ∧ tsupport χ ⊆ W ∧
      ∃ V : Set (Fin n → ℝ), IsOpen V ∧ stdSimplexAff n ⊆ V ∧ Set.EqOn χ 1 V := by
  obtain ⟨δ, hδ, hsub⟩ := (isCompact_stdSimplexAff n).exists_thickening_subset_open hW hΔ
  obtain ⟨χ, hχ, -, hsupp, hone⟩ := exists_contDiff_support_eq_eq_one_iff (n := (⊤ : ℕ∞))
    (Metric.isOpen_thickening (δ := δ / 2) (E := stdSimplexAff n))
    (Metric.isClosed_cthickening (δ := δ / 4) (E := stdSimplexAff n))
    (Metric.cthickening_subset_thickening' (by positivity) (by linarith) _)
  refine ⟨χ, hχ, ?_, Metric.thickening (δ / 4) (stdSimplexAff n), Metric.isOpen_thickening,
    Metric.self_subset_thickening (by positivity) _, fun x hx => ?_⟩
  · rw [tsupport, hsupp]
    exact (Metric.closure_thickening_subset_cthickening _ _).trans
      ((Metric.cthickening_subset_thickening' hδ (by linarith) _).trans hsub)
  · exact (hone x).1 (Metric.thickening_subset_cthickening _ _ hx)

/-- A cut-off of a model form smooth on an open set is globally smooth. -/
theorem contDiff_smul_of_tsupport {n p : ℕ} {W : Set (Fin n → ℝ)} (hW : IsOpen W)
    {χ : (Fin n → ℝ) → ℝ} (hχ : ContDiff ℝ ∞ χ) (hsupp : tsupport χ ⊆ W) {A : MF n p}
    (hA : ContDiffOn ℝ ∞ A W) : ContDiff ℝ ∞ (fun x => χ x • A x) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x ∈ W
  · exact hχ.contDiffAt.smul (hA.contDiffAt (hW.mem_nhds hx))
  · have h0 : χ =ᶠ[nhds x] 0 := notMem_tsupport_iff_eventuallyEq.1 fun h => hx (hsupp h)
    refine contDiffAt_const (c := (0 : (Fin n → ℝ) [⋀^Fin p]→L[ℝ] ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [h0] with y hy
    simp [hy]

theorem nonempty_interior_stdSimplexAff (n : ℕ) : (interior (stdSimplexAff n)).Nonempty := by
  let U : Set (Fin n → ℝ) := {x | (∀ i, 0 < x i) ∧ ∑ i, x i < 1}
  have hU : IsOpen U := by
    have h1 : IsOpen {x : Fin n → ℝ | ∀ i, 0 < x i} := by
      rw [Set.ofPred_forall]
      exact isOpen_iInter_of_finite fun i => isOpen_lt continuous_const (continuous_apply i)
    exact h1.inter (isOpen_lt (continuous_finsetSum _ fun i _ => continuous_apply i)
      continuous_const)
  have hUΔ : U ⊆ stdSimplexAff n := fun x hx =>
    show (∀ i, 0 ≤ x i) ∧ ∑ i, x i ≤ 1 from ⟨fun i => (hx.1 i).le, hx.2.le⟩
  refine ⟨fun _ => 1 / (2 * (n + 1)), interior_maximal hUΔ hU ⟨fun i => by positivity, ?_⟩⟩
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [mul_one_div, div_lt_one (by positivity)]
  linarith

theorem stdSimplexAff_subset_closure_interior (n : ℕ) :
    stdSimplexAff n ⊆ closure (interior (stdSimplexAff n)) := by
  rw [(convex_stdSimplexAff n).closure_interior_eq_closure_of_nonempty_interior
    (nonempty_interior_stdSimplexAff n)]
  exact subset_closure

/-! ### Transfer to a manifold -/

local notation "dForm" => DifferentialForm.exteriorDerivative

section Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

namespace SmoothSimplex

variable {n : ℕ}

/-- A chosen cut-off function for a smooth simplex: smooth, supported in the extension domain,
and equal to `1` on an open neighbourhood `σ.cutoffSet` of `Δ^n`. -/
def cutoff (σ : SmoothSimplex I M n) : (Fin n → ℝ) → ℝ :=
  (exists_cutoff_stdSimplexAff σ.isOpen_extensionDomain
    σ.stdSimplexAff_subset_extensionDomain).choose

/-- The open neighbourhood of `Δ^n` on which the chosen cut-off is `1`. -/
def cutoffSet (σ : SmoothSimplex I M n) : Set (Fin n → ℝ) :=
  (exists_cutoff_stdSimplexAff σ.isOpen_extensionDomain
    σ.stdSimplexAff_subset_extensionDomain).choose_spec.2.2.choose

theorem contDiff_cutoff (σ : SmoothSimplex I M n) : ContDiff ℝ ∞ σ.cutoff :=
  (exists_cutoff_stdSimplexAff σ.isOpen_extensionDomain
    σ.stdSimplexAff_subset_extensionDomain).choose_spec.1

theorem tsupport_cutoff_subset (σ : SmoothSimplex I M n) :
    tsupport σ.cutoff ⊆ σ.extensionDomain :=
  (exists_cutoff_stdSimplexAff σ.isOpen_extensionDomain
    σ.stdSimplexAff_subset_extensionDomain).choose_spec.2.1

theorem isOpen_cutoffSet (σ : SmoothSimplex I M n) : IsOpen σ.cutoffSet :=
  (exists_cutoff_stdSimplexAff σ.isOpen_extensionDomain
    σ.stdSimplexAff_subset_extensionDomain).choose_spec.2.2.choose_spec.1

theorem stdSimplexAff_subset_cutoffSet (σ : SmoothSimplex I M n) :
    stdSimplexAff n ⊆ σ.cutoffSet :=
  (exists_cutoff_stdSimplexAff σ.isOpen_extensionDomain
    σ.stdSimplexAff_subset_extensionDomain).choose_spec.2.2.choose_spec.2.1

theorem cutoff_eq_one (σ : SmoothSimplex I M n) {x : Fin n → ℝ} (hx : x ∈ σ.cutoffSet) :
    σ.cutoff x = 1 :=
  (exists_cutoff_stdSimplexAff σ.isOpen_extensionDomain
    σ.stdSimplexAff_subset_extensionDomain).choose_spec.2.2.choose_spec.2.2 hx

end SmoothSimplex

variable [IsManifold I ∞ M]

/-- The cut-off model pullback of a form along a smooth simplex: a globally smooth model form
equal to `pullbackModel α σ.extension` near `Δ^n`. -/
def pbCut {n p : ℕ} (α : DifferentialForm I M p) (σ : SmoothSimplex I M n) : MF n p :=
  fun x => σ.cutoff x • pullbackModel α σ.extension x

theorem contDiff_pbCut {n p : ℕ} (α : DifferentialForm I M p) (σ : SmoothSimplex I M n) :
    ContDiff ℝ ∞ (pbCut α σ) :=
  contDiff_smul_of_tsupport σ.isOpen_extensionDomain σ.contDiff_cutoff σ.tsupport_cutoff_subset
    (contDiffOn_pullbackModel α σ.isOpen_extensionDomain σ.contMDiffOn_extension)

theorem pbCut_eq {n p : ℕ} (α : DifferentialForm I M p) (σ : SmoothSimplex I M n)
    {x : Fin n → ℝ} (hx : x ∈ σ.cutoffSet) : pbCut α σ x = pullbackModel α σ.extension x := by
  simp only [pbCut, σ.cutoff_eq_one hx, one_smul]

theorem pbCut_eqOn {n p : ℕ} (α : DifferentialForm I M p) (σ : SmoothSimplex I M n) :
    Set.EqOn (pbCut α σ) (pullbackModel α σ.extension) (stdSimplexAff n) :=
  fun _ hx => pbCut_eq α σ (σ.stdSimplexAff_subset_cutoffSet hx)

theorem pbCut_zero {n p : ℕ} (σ : SmoothSimplex I M n) :
    pbCut (0 : DifferentialForm I M p) σ = 0 := by
  funext x
  ext v
  change σ.cutoff x • ((0 : DifferentialForm I M p) (σ.extension x)).compContinuousLinearMap
      (mfderiv 𝓘(ℝ, Fin n → ℝ) I σ.extension x) v = 0
  exact smul_zero _

theorem integralSimplex_eq_pbCut {n : ℕ} (α : DifferentialForm I M n) (σ : SmoothSimplex I M n) :
    integralSimplex α σ = integralStd (pbCut α σ) :=
  integralStd_congr fun _ hx => (pbCut_eqOn α σ hx).symm

/-- Pullback forms along two maps smooth near `Δ^n` and agreeing on `Δ^n` agree on `Δ^n`. -/
theorem pullbackModel_eqOn_stdSimplexAff {n p : ℕ} (α : DifferentialForm I M p)
    {σ₁ σ₂ : (Fin n → ℝ) → M} {W₁ W₂ : Set (Fin n → ℝ)} (hW₁ : IsOpen W₁) (hW₂ : IsOpen W₂)
    (hΔ₁ : stdSimplexAff n ⊆ W₁) (hΔ₂ : stdSimplexAff n ⊆ W₂)
    (h₁ : ContMDiffOn 𝓘(ℝ, Fin n → ℝ) I ∞ σ₁ W₁) (h₂ : ContMDiffOn 𝓘(ℝ, Fin n → ℝ) I ∞ σ₂ W₂)
    (h : ∀ x ∈ stdSimplexAff n, σ₁ x = σ₂ x) :
    Set.EqOn (pullbackModel α σ₁) (pullbackModel α σ₂) (stdSimplexAff n) := by
  refine Set.EqOn.of_subset_closure (s := interior (stdSimplexAff n)) (fun x hx => ?_)
    ((contDiffOn_pullbackModel α hW₁ h₁).continuousOn.mono hΔ₁)
    ((contDiffOn_pullbackModel α hW₂ h₂).continuousOn.mono hΔ₂) interior_subset
    (stdSimplexAff_subset_closure_interior n)
  have hev : σ₁ =ᶠ[nhds x] σ₂ := by
    filter_upwards [isOpen_interior.mem_nhds hx] with y hy
    exact h y (interior_subset hy)
  exact (pullbackModel_eventuallyEq α hev).self_of_nhds

/-- The cut-off pullback along a precomposed simplex `σ ∘ A` is the pullback by `A` of the
cut-off pullback along `σ`, on the standard simplex. -/
theorem pbCut_comp_eqOn {m n p : ℕ} (α : DifferentialForm I M p) (σ : SmoothSimplex I M n)
    {A : (Fin m → ℝ) → (Fin n → ℝ)} (hA : ContDiff ℝ ∞ A)
    (hAΔ : Set.MapsTo A (stdSimplexAff m) (stdSimplexAff n)) :
    Set.EqOn (pbCut α (σ.comp A hA hAΔ)) (pb A (pbCut α σ)) (stdSimplexAff m) := by
  intro y hy
  have hW' : IsOpen (A ⁻¹' σ.extensionDomain) :=
    σ.isOpen_extensionDomain.preimage hA.continuous
  have h1 := pullbackModel_eqOn_stdSimplexAff α (σ.comp A hA hAΔ).isOpen_extensionDomain hW'
    (σ.comp A hA hAΔ).stdSimplexAff_subset_extensionDomain
    (fun x hx => σ.stdSimplexAff_subset_extensionDomain (hAΔ hx))
    (σ.comp A hA hAΔ).contMDiffOn_extension
    (σ.contMDiffOn_extension.comp hA.contMDiff.contMDiffOn fun _ hx => hx)
    (fun x hx => ((σ.comp A hA hAΔ).extension_apply ⟨x, hx⟩).trans
      (σ.extension_apply ⟨A x, hAΔ hx⟩).symm) hy
  have hσ : MDifferentiableAt 𝓘(ℝ, Fin n → ℝ) I σ.extension (A y) :=
    (σ.contMDiffOn_extension.contMDiffAt (σ.isOpen_extensionDomain.mem_nhds
      (σ.stdSimplexAff_subset_extensionDomain (hAΔ hy)))).mdifferentiableAt (by simp)
  rw [pbCut_eqOn α _ hy, h1, pullbackModel_comp_of_mdifferentiableAt α hσ
    ((hA.differentiable (by simp)) y)]
  exact (pb_eqOn hAΔ (pbCut_eqOn α σ) hy).symm

theorem pbCut_face_eqOn {N p : ℕ} (α : DifferentialForm I M p) (σ : SmoothSimplex I M (N + 1))
    (i : Fin (N + 2)) :
    Set.EqOn (pbCut α (σ.face i)) (pb (faceMap i) (pbCut α σ)) (stdSimplexAff N) :=
  pbCut_comp_eqOn α σ (contDiff_faceMap i) (mapsTo_faceMap i)

theorem pbCut_extDeriv_eqOn [BoundarylessManifold I M] {n p : ℕ} (α : DifferentialForm I M p)
    (σ : SmoothSimplex I M n) :
    Set.EqOn (pbCut (dForm α) σ) (extDeriv (pbCut α σ)) (stdSimplexAff n) := by
  intro x hx
  have hev : pbCut α σ =ᶠ[nhds x] pullbackModel α σ.extension := by
    filter_upwards [σ.isOpen_cutoffSet.mem_nhds (σ.stdSimplexAff_subset_cutoffSet hx)] with y hy
    exact pbCut_eq α σ hy
  rw [hev.extDeriv_eq, extDeriv_pullbackModel_of_contMDiffOn α σ.isOpen_extensionDomain
    σ.contMDiffOn_extension (σ.stdSimplexAff_subset_extensionDomain hx)]
  exact pbCut_eqOn _ σ hx

/-! ### The cochain homotopy on the manifold -/

end Manifold

end IndexTheory.DeRham
