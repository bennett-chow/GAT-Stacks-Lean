import Continuation.KirbySiebenmannSmoothLinear.PLDiagonal

/-! Open partial homeomorphisms representing the stabilized PL diagonal coordinate germs. -/
noncomputable section
open Set TauCeti
open scoped Manifold
namespace Smoothability

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M]

/-- The diagonal displacement coordinate change as an actual open partial homeomorphism,
obtained by changing both ordinary point coordinates between the two opposite shears. -/
def diagonalChangeHomeomorph (τ : OpenPartialHomeomorph E E) :
    OpenPartialHomeomorph (E × E) (E × E) :=
  ((Homeomorph.shearAddRight E).toOpenPartialHomeomorph.trans (τ.prod τ)).trans
    (Homeomorph.shearAddRight E).symm.toOpenPartialHomeomorph

omit [NormedSpace ℝ E] in
theorem diagonalChangeHomeomorph_source (τ : OpenPartialHomeomorph E E) :
    (diagonalChangeHomeomorph τ).source = diagonalChangeDomain τ.source := by
  ext z
  change ((True ∧ (z.1 ∈ τ.source ∧ z.1 + z.2 ∈ τ.source)) ∧ True) ↔
    z.1 ∈ τ.source ∧ z.1 + z.2 ∈ τ.source
  simp only [true_and, and_true]

omit [NormedSpace ℝ E] in
theorem diagonalChangeHomeomorph_target (τ : OpenPartialHomeomorph E E) :
    (diagonalChangeHomeomorph τ).target = diagonalChangeDomain τ.target := by
  ext z
  change (True ∧ ((z.1 ∈ τ.target ∧ z.1 + z.2 ∈ τ.target) ∧ True)) ↔
    z.1 ∈ τ.target ∧ z.1 + z.2 ∈ τ.target
  simp only [true_and, and_true]

omit [NormedSpace ℝ E] in
private theorem diagonalChangeHomeomorph_apply (τ : OpenPartialHomeomorph E E) (z : E × E) :
    diagonalChangeHomeomorph τ z = (τ z.1, τ (z.1 + z.2) - τ z.1) := by
  change (τ z.1, -τ z.1 + τ (z.1 + z.2)) = _
  rw [sub_eq_add_neg, add_comm (-τ z.1)]

omit [NormedSpace ℝ E] in
private theorem diagonalChangeHomeomorph_symm_apply (τ : OpenPartialHomeomorph E E) (z : E × E) :
    (diagonalChangeHomeomorph τ).symm z = (τ.symm z.1, τ.symm (z.1 + z.2) - τ.symm z.1) := by
  change (τ.symm z.1, -τ.symm z.1 + τ.symm (z.1 + z.2)) = _
  rw [sub_eq_add_neg, add_comm (-τ.symm z.1)]

omit [NormedSpace ℝ E] in
/-- The representative's forward and inverse formulas agree with the two original
geometric diagonal chart transitions on their exact open domains. -/
theorem diagonalChangeHomeomorph_agrees (e f : OpenPartialHomeomorph M E) :
    let h := diagonalChangeHomeomorph (e.symm.trans f)
    EqOn h (diagonalModelChange e f) h.source ∧ EqOn h.symm (diagonalModelChange f e) h.target := by
  constructor
  · intro z hz
    have h := hz
    change z ∈ (diagonalChangeHomeomorph (e.symm.trans f)).source at h
    rw [diagonalChangeHomeomorph_source] at h
    exact (diagonalChangeHomeomorph_apply _ z).trans (diagonalModelChange_on e f h).2.symm
  · intro z hz
    have h := hz
    change z ∈ (diagonalChangeHomeomorph (e.symm.trans f)).target at h
    rw [diagonalChangeHomeomorph_target] at h
    exact (diagonalChangeHomeomorph_symm_apply _ z).trans (diagonalModelChange_on f e h).2.symm

/-- The genuine stabilized transition on the original PL chart pair belongs to the
original PL groupoid on the product model, with both directions jointly PL. -/
theorem diagonalChangeHomeomorph_stabilize_mem_PLGroupoid (V : Type*)
    [NormedAddCommGroup V] [NormedSpace ℝ V] [ChartedSpace E M]
    [HasGroupoid M (PLGroupoid 𝓘(ℝ, E))]
    (e f : OpenPartialHomeomorph M E) (he : e ∈ atlas E M) (hf : f ∈ atlas E M) :
    ((diagonalChangeHomeomorph (e.symm.trans f)).prod (OpenPartialHomeomorph.refl V)) ∈
      PLGroupoid 𝓘(ℝ, (E × E) × V) := by
  let h := diagonalChangeHomeomorph (e.symm.trans f)
  obtain ⟨heq, hseq⟩ := diagonalChangeHomeomorph_agrees e f
  obtain ⟨hPL, hsPL⟩ := isPLOn_diagonalModelChange_of_atlas e f he hf
  have h₁ : IsPLOn h h.source := by
    have hdom : h.source = diagonalChangeDomain (e.symm.trans f).source :=
      diagonalChangeHomeomorph_source _
    exact (hdom.symm ▸ hPL).congr heq
  have h₂ : IsPLOn h.symm h.target := by
    have hdom : h.target = diagonalChangeDomain (f.symm.trans e).source :=
      diagonalChangeHomeomorph_target _
    exact (hdom.symm ▸ hsPL).congr hseq
  rw [mem_PLGroupoid_iff]
  constructor
  · simp only [mfld_simps]
    exact h₁.prodMap (isPLOn_id (univ : Set V))
  · simp only [mfld_simps]
    exact h₂.prodMap (isPLOn_id (univ : Set V))

end Smoothability
