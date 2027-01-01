import Mathlib.Analysis.Normed.Operator.Fredholm.Basic
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-!
# Actual local coordinates at a Fredholm derivative

The finite kernel and cokernel are those of a genuine Fredholm package for
an actual derivative. The nonlinear coordinate map retains the kernel
coordinate and replaces the complementary source coordinate by the actual
range component of the function. The inverse function theorem constructs
its local inverse; a normal-form identity is a conclusion, never a field.
-/

noncomputable section
namespace IndexTheory.Index.FredholmNormalForm
open Set Topology
open scoped ContDiff

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {D : E →L[ℝ] F}

/-- Actual finite kernel coordinate, using a topological complement. -/
def kernelProjection (p : D.FredholmPackage) : E →L[ℝ] p.decDom.X₀ :=
  p.decDom.X₀.projectionOntoL p.decDom.X₁ p.decDom.isTopCompl.symm

/-- The target decomposes as the actual range and a finite complement. -/
def targetCoordinates (p : D.FredholmPackage) : F ≃L[ℝ]
    p.decCodom.X₁ × p.decCodom.X₀ :=
  (p.decCodom.X₁.prodEquivOfIsTopCompl p.decCodom.X₀ p.decCodom.isTopCompl).symm

/-- The derivative of the nonlinear coordinate map is a genuine continuous
linear equivalence, not a surjectivity-only substitute. -/
def derivativeCoordinates (p : D.FredholmPackage) : E ≃L[ℝ]
    p.decDom.X₀ × p.decCodom.X₁ :=
  (p.decDom.X₀.prodEquivOfIsTopCompl p.decDom.X₁ p.decDom.isTopCompl.symm).symm.trans
    ((ContinuousLinearEquiv.refl ℝ p.decDom.X₀).prodCongr p.equiv)

@[simp] theorem derivativeCoordinates_apply (p : D.FredholmPackage) (x : E) :
    derivativeCoordinates p x = (kernelProjection p x, p.decCodom.proj (D x)) := by
  simp only [derivativeCoordinates, ContinuousLinearEquiv.trans_apply,
    ContinuousLinearEquiv.prodCongr_apply, ContinuousLinearEquiv.refl_apply,
    Submodule.prodEquivOfIsTopCompl_symm_apply]
  apply Prod.ext
  · rfl
  · change p.equiv (p.decDom.proj x) = p.decCodom.proj (D x)
    have hxD : D x = (p.equiv (p.decDom.proj x) : F) :=
      congrArg (fun T : E →L[ℝ] F => T x) p.eq_equiv
    rw [hxD]
    change p.equiv (p.decDom.proj x) =
      p.decCodom.proj (↑(p.equiv (p.decDom.proj x)))
    rw [Submodule.projectionOntoL_apply_left]

/-- The actual nonlinear coordinate change used in the Fredholm normal form. -/
def coordinateMap (p : D.FredholmPackage) (f : E → F) :
    E → p.decDom.X₀ × p.decCodom.X₁ :=
  fun x => (kernelProjection p x, p.decCodom.proj (f x))

/-- The coordinate-map derivative is computed from the actual derivative of f. -/
theorem hasFDerivAt_coordinateMap (p : D.FredholmPackage)
    {f : E → F} {a : E} (hf : HasFDerivAt f D a) :
    HasFDerivAt (coordinateMap p f) (derivativeCoordinates p).toContinuousLinearMap a := by
  have h := (kernelProjection p).hasFDerivAt.prodMk
    ((p.decCodom.proj).hasFDerivAt.comp a hf)
  have heq : (kernelProjection p).prod (p.decCodom.proj.comp D) =
      (derivativeCoordinates p).toContinuousLinearMap := by
    apply ContinuousLinearMap.ext
    intro x
    exact (derivativeCoordinates_apply p x).symm
  rw [← heq]
  exact h

/-- Smoothness uses only the actual linear coordinate projections. -/
theorem contDiffOn_coordinateMap (p : D.FredholmPackage)
    {f : E → F} {s : Set E} (hf : ContDiffOn ℝ ∞ f s) :
    ContDiffOn ℝ ∞ (coordinateMap p f) s :=
  (kernelProjection p).contDiff.contDiffOn.prodMk
    (p.decCodom.proj.contDiff.comp_contDiffOn hf)

/-- Shrinking the ordinary inverse-function chart gives smooth inverse on
its ENTIRE open target, with source contained in the supplied smooth domain.
The invertible derivatives on that source are obtained by openness, not assumed. -/
theorem exists_smooth_inverse_chart [CompleteSpace E]
    {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : E → G} {s : Set E} (hs : IsOpen s) (hf : ContDiffOn ℝ ∞ f s)
    {a : E} (ha : a ∈ s) (A : E ≃L[ℝ] G)
    (hA : HasFDerivAt f A.toContinuousLinearMap a) :
    ∃ e : OpenPartialHomeomorph E G, (e : E → G) = f ∧ a ∈ e.source ∧
      e.source ⊆ s ∧ ContDiffOn ℝ ∞ e.symm e.target := by
  have hfa := hf.contDiffAt (hs.mem_nhds ha)
  let e₀ := hfa.toOpenPartialHomeomorph f hA (by simp)
  have hd := (hf.continuousOn_fderiv_of_isOpen hs (by simp)).continuousAt
    (hs.mem_nhds ha)
  have hi : {x | fderiv ℝ f x ∈ Set.range
      (fun u : E ≃L[ℝ] G => u.toContinuousLinearMap)} ∈ 𝓝 a := by
    apply hd.preimage_mem_nhds
    rw [hA.fderiv]
    exact A.nhds
  obtain ⟨v, hvsub, hvopen, hav⟩ := mem_nhds_iff.mp (Filter.inter_mem hi (hs.mem_nhds ha))
  let e := e₀.restr v
  have hesource : e.source = e₀.source ∩ v := by simp [e, hvopen.interior_eq]
  have hsource : e.source ⊆ s := fun x hx => (hvsub ((hesource ▸ hx).2)).2
  refine ⟨e, rfl, ?_, hsource, ?_⟩
  · rw [hesource]
    exact ⟨hfa.mem_toOpenPartialHomeomorph_source hA (by simp), hav⟩
  · intro y hy
    have hx := e.map_target hy
    have hxs := hsource hx
    obtain ⟨B, hB⟩ := (hvsub ((hesource ▸ hx).2)).1
    change B.toContinuousLinearMap = fderiv ℝ f (e.symm y) at hB
    have hfd := hf.contDiffAt (hs.mem_nhds hxs)
    have hder : HasFDerivAt (e : E → G) B.toContinuousLinearMap (e.symm y) := by
      change HasFDerivAt f B.toContinuousLinearMap (e.symm y)
      rw [hB]
      exact (hfd.differentiableAt (by simp)).hasFDerivAt
    exact (e.contDiffAt_symm hy hder hfd).contDiffWithinAt

/-- At a Fredholm derivative, the ordinary inverse function theorem produces
an actual source chart with the exact nonlinear coordinate map as its function. -/
theorem exists_coordinateChart [CompleteSpace E] (p : D.FredholmPackage)
    {f : E → F} {a : E} (hf : ContDiffAt ℝ ∞ f a) (hD : HasFDerivAt f D a) :
    ∃ e : OpenPartialHomeomorph E (p.decDom.X₀ × p.decCodom.X₁),
      (e : E → p.decDom.X₀ × p.decCodom.X₁) = coordinateMap p f ∧ a ∈ e.source ∧
      ContDiffAt ℝ ∞ e.symm (coordinateMap p f a) := by
  have hc : ContDiffAt ℝ ∞ (coordinateMap p f) a :=
    (kernelProjection p).contDiff.contDiffAt.prodMk
      (p.decCodom.proj.contDiff.contDiffAt.comp a hf)
  let e := hc.toOpenPartialHomeomorph (coordinateMap p f)
    (hasFDerivAt_coordinateMap p hD) (by simp)
  refine ⟨e, rfl, hc.mem_toOpenPartialHomeomorph_source _ (by simp), ?_⟩
  exact hc.to_localInverse (hasFDerivAt_coordinateMap p hD) (by simp)

/-- The finite target component after the actual inverse coordinate chart. -/
def remainder (p : D.FredholmPackage) (f : E → F)
    (e : OpenPartialHomeomorph E (p.decDom.X₀ × p.decCodom.X₁)) :
    p.decDom.X₀ × p.decCodom.X₁ → p.decCodom.X₀ :=
  fun z => (targetCoordinates p (f (e.symm z))).2

/-- Exact normal-form equality on the actual chart target. -/
theorem normalForm_eq (p : D.FredholmPackage) (f : E → F)
    (e : OpenPartialHomeomorph E (p.decDom.X₀ × p.decCodom.X₁))
    (he : (e : E → p.decDom.X₀ × p.decCodom.X₁) = coordinateMap p f)
    {z : p.decDom.X₀ × p.decCodom.X₁} (hz : z ∈ e.target) :
    targetCoordinates p (f (e.symm z)) = (z.2, remainder p f e z) := by
  apply Prod.ext
  · have h := congrArg Prod.snd (e.right_inv hz)
    rw [he] at h
    exact h
  · rfl

/-- Smoothness of the genuine finite-cokernel remainder on the actual chart
image follows from smooth inverse charts and the original map. -/
theorem contDiffOn_remainder (p : D.FredholmPackage) {f : E → F} {s : Set E}
    (hf : ContDiffOn ℝ ∞ f s)
    (e : OpenPartialHomeomorph E (p.decDom.X₀ × p.decCodom.X₁))
    (hes : e.source ⊆ s) (he : ContDiffOn ℝ ∞ e.symm e.target) :
    ContDiffOn ℝ ∞ (remainder p f e) e.target := by
  have hc := hf.comp he (fun z hz => hes (e.map_target hz))
  exact ((targetCoordinates p).contDiff.comp_contDiffOn hc).snd

/-- A genuine Fredholm derivative of a smooth map produces actual smooth
normal coordinates. The kernel and cokernel spaces come from that derivative;
its nonlinear normal-form equation and inverse smoothness are proved outputs. -/
theorem exists_smooth_normalForm [CompleteSpace E]
    {f : E → F} {s : Set E} (hs : IsOpen s) (hf : ContDiffOn ℝ ∞ f s)
    {a : E} (ha : a ∈ s) (hFredholm : (fderiv ℝ f a).IsFredholm) :
    ∃ p : (fderiv ℝ f a).FredholmPackage,
    ∃ e : OpenPartialHomeomorph E (p.decDom.X₀ × p.decCodom.X₁),
      (e : E → p.decDom.X₀ × p.decCodom.X₁) = coordinateMap p f ∧
      a ∈ e.source ∧ e.source ⊆ s ∧
      ContDiffOn ℝ ∞ e.symm e.target ∧
      ContDiffOn ℝ ∞ (remainder p f e) e.target ∧
      ∀ z ∈ e.target, targetCoordinates p (f (e.symm z)) =
        (z.2, remainder p f e z) := by
  obtain ⟨p⟩ := hFredholm.nonempty_fredholmPackage
  have hD := ((hf.contDiffAt (hs.mem_nhds ha)).differentiableAt (by simp)).hasFDerivAt
  obtain ⟨e, he, hae, hes, hinv⟩ := exists_smooth_inverse_chart hs
    (contDiffOn_coordinateMap p hf) ha (derivativeCoordinates p)
    (hasFDerivAt_coordinateMap p hD)
  exact ⟨p, e, he, hae, hes, hinv, contDiffOn_remainder p hf e hes hinv,
    fun _ hz => normalForm_eq p f e he hz⟩

/-- The open image of the actual normal chart contains an open product around
the given point. This is the domain shape required by the finite-kernel Sard
slab theorem; no local compactness of the infinite range coordinate is used. -/
theorem exists_open_product_in_target (p : D.FredholmPackage)
    (e : OpenPartialHomeomorph E (p.decDom.X₀ × p.decCodom.X₁))
    {a : E} (ha : a ∈ e.source) :
    ∃ U : Set p.decDom.X₀, ∃ V : Set p.decCodom.X₁,
      IsOpen U ∧ (e a).1 ∈ U ∧ IsOpen V ∧ (e a).2 ∈ V ∧ U ×ˢ V ⊆ e.target :=
  mem_nhds_prod_iff'.mp (e.open_target.mem_nhds (e.map_source ha))

end IndexTheory.Index.FredholmNormalForm
