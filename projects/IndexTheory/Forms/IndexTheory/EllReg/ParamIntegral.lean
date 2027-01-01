import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.ContMDiff.Constructions

/-!
# Smoothness of parametric integrals against a locally integrable kernel

`contDiffOn_integral_apply`: if `f : G → (F →L[ℝ] F')` is locally integrable and `h : P → G → F`
is `Cⁿ` in both variables on `s × G`, with `h p` supported in a fixed compact `k` for `p ∈ s`,
then `p ↦ ∫ f y (h p y) dμ(y)` is `Cⁿ` on `s`. The manifold-parameter version
`contMDiffOn_integral_apply` allows the parameter to range over an open set of a boundaryless
manifold. Both are the pairing form of Mathlib's convolution-with-parameter lemma.
-/

noncomputable section

open Set Function Filter MeasureTheory
open scoped Manifold ContDiff Topology

namespace IndexTheory

namespace EllReg

section Euclidean

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [MeasurableSpace G] [BorelSpace G]
  {μ : Measure G}
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F']
  {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- **Parametric bilinear integrals are smooth.** -/
theorem contDiffOn_integral_bilin {E₀ : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀]
    (L : E₀ →L[ℝ] F →L[ℝ] F') {n : ℕ∞} {f : G → E₀} (hf : LocallyIntegrable f μ)
    {h : P → G → F} {s : Set P} {k : Set G} (hs : IsOpen s) (hk : IsCompact k)
    (hhk : ∀ p ∈ s, ∀ y ∉ k, h p y = 0) (hh : ContDiffOn ℝ n ↿h (s ×ˢ univ)) :
    ContDiffOn ℝ n (fun p => ∫ y, L (f y) (h p y) ∂μ) s := by
  let g : P → G → F := fun p u => h p (-u)
  have hg : ContDiffOn ℝ n ↿g (s ×ˢ univ) := by
    have hlin : ContDiff ℝ n (fun q : P × G => (q.1, -q.2)) :=
      contDiff_fst.prodMk contDiff_snd.neg
    exact hh.comp hlin.contDiffOn (fun q hq => ⟨hq.1, mem_univ _⟩)
  have hgs : ∀ p, ∀ u, p ∈ s → u ∉ -k → g p u = 0 := by
    intro p u hp hu
    exact hhk p hp (-u) (by simpa [Set.mem_neg] using hu)
  have h0 := contDiffOn_convolution_right_with_param_comp (μ := μ) L
    (v := fun _ : P => (0 : G)) contDiffOn_const hs hk.neg hgs hf hg
  refine h0.congr (fun p _ => ?_)
  simp [convolution, g]

/-- **Parametric pairing integrals are smooth.** -/
theorem contDiffOn_integral_apply {n : ℕ∞} {f : G → F →L[ℝ] F'} (hf : LocallyIntegrable f μ)
    {h : P → G → F} {s : Set P} {k : Set G} (hs : IsOpen s) (hk : IsCompact k)
    (hhk : ∀ p ∈ s, ∀ y ∉ k, h p y = 0) (hh : ContDiffOn ℝ n ↿h (s ×ˢ univ)) :
    ContDiffOn ℝ n (fun p => ∫ y, f y (h p y) ∂μ) s :=
  contDiffOn_integral_bilin (ContinuousLinearMap.id ℝ (F →L[ℝ] F')) hf hs hk hhk hh

end Euclidean

section Manifold

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [MeasurableSpace G] [BorelSpace G]
  {μ : Measure G}
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F']
  {EZ : Type*} [NormedAddCommGroup EZ] [NormedSpace ℝ EZ]
  {HZ : Type*} [TopologicalSpace HZ] {IZ : ModelWithCorners ℝ EZ HZ} [IZ.Boundaryless]
  {Z : Type*} [TopologicalSpace Z] [ChartedSpace HZ Z]

/-- **Parametric bilinear integrals with a manifold parameter are smooth.** -/
theorem contMDiffOn_integral_bilin {E₀ : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀]
    (L : E₀ →L[ℝ] F →L[ℝ] F') {n : ℕ∞} [IsManifold IZ n Z] {f : G → E₀}
    (hf : LocallyIntegrable f μ) {h : Z → G → F} {O : Set Z} {k : Set G} (hO : IsOpen O)
    (hk : IsCompact k) (hhk : ∀ z ∈ O, ∀ y ∉ k, h z y = 0)
    (hh : ContMDiffOn (IZ.prod 𝓘(ℝ, G)) 𝓘(ℝ, F) n ↿h (O ×ˢ univ)) :
    ContMDiffOn IZ 𝓘(ℝ, F') n (fun z => ∫ y, L (f y) (h z y) ∂μ) O := by
  apply contMDiffOn_of_locally_contMDiffOn
  intro z₀ hz₀
  let φ := extChartAt IZ z₀
  let s : Set EZ := φ.target ∩ φ.symm ⁻¹' O
  have hs : IsOpen s :=
    (continuousOn_extChartAt_symm z₀).isOpen_inter_preimage (isOpen_extChartAt_target z₀) hO
  let h' : EZ → G → F := fun w y => h (φ.symm w) y
  have hsymm : ContMDiffOn (𝓘(ℝ, EZ).prod 𝓘(ℝ, G)) (IZ.prod 𝓘(ℝ, G)) n
      (fun q : EZ × G => (φ.symm q.1, q.2)) (s ×ˢ univ) :=
    ((contMDiffOn_extChartAt_symm z₀).comp contMDiffOn_fst (fun q hq => hq.1.1)).prodMk
      contMDiffOn_snd
  have hh' : ContDiffOn ℝ n ↿h' (s ×ˢ univ) := by
    have hc := hh.comp hsymm (fun q hq => ⟨hq.1.2, mem_univ _⟩)
    rw [← contMDiffOn_iff_contDiffOn, modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
    exact hc.congr (fun _ _ => rfl)
  have hint := contDiffOn_integral_bilin L hf hs hk (fun w hw y hy => hhk _ hw.2 y hy) hh'
  refine ⟨(chartAt HZ z₀).source ∩ O, (chartAt HZ z₀).open_source.inter hO,
    ⟨mem_chart_source HZ z₀, hz₀⟩, ?_⟩
  have hφ : ContMDiffOn IZ 𝓘(ℝ, EZ) n φ ((chartAt HZ z₀).source ∩ O) :=
    (contMDiffOn_extChartAt (n := n)).mono (fun z hz => by
      simpa [φ, extChartAt_source] using hz.1)
  have hcomp := (contMDiffOn_iff_contDiffOn.mpr hint).comp hφ (fun z hz => by
    refine ⟨(extChartAt IZ z₀).map_source (by simpa [extChartAt_source] using hz.1), ?_⟩
    simp only [mem_preimage, φ]
    rw [(extChartAt IZ z₀).left_inv (by simpa [extChartAt_source] using hz.1)]
    exact hz.2)
  refine (hcomp.congr (fun z hz => ?_)).mono inter_subset_right
  simp only [comp_apply, φ]
  rw [(extChartAt IZ z₀).left_inv (by simpa [extChartAt_source] using hz.1)]

/-- **Parametric scalar-weighted integrals with a manifold parameter are smooth.** -/
theorem contMDiffOn_integral_smul {n : ℕ∞} [IsManifold IZ n Z] {f : G → ℝ}
    (hf : LocallyIntegrable f μ) {h : Z → G → F} {O : Set Z} {k : Set G} (hO : IsOpen O)
    (hk : IsCompact k) (hhk : ∀ z ∈ O, ∀ y ∉ k, h z y = 0)
    (hh : ContMDiffOn (IZ.prod 𝓘(ℝ, G)) 𝓘(ℝ, F) n ↿h (O ×ˢ univ)) :
    ContMDiffOn IZ 𝓘(ℝ, F) n (fun z => ∫ y, f y • h z y ∂μ) O :=
  contMDiffOn_integral_bilin (ContinuousLinearMap.lsmul ℝ ℝ) hf hO hk hhk hh

end Manifold

end EllReg

end IndexTheory
