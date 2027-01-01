/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.RegularConvergence.Composition
import Mathlib.Analysis.Normed.Operator.Prod

/-! Uniform convergence of two derivatives after a fixed smooth outer map. -/
noncomputable section
open Set Metric Filter Function
open scoped Topology ContDiff
namespace DifferentialGeometry.HarmonicRadius
variable {E V W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]

private theorem uniform_pair {X Y Z : Type*} [PseudoMetricSpace Y] [PseudoMetricSpace Z]
    {K : Set X} {f : ℕ → X → Y} {g : ℕ → X → Z} {F : X → Y} {G : X → Z}
    (hf : TendstoUniformlyOn f F atTop K) (hg : TendstoUniformlyOn g G atTop K) :
    TendstoUniformlyOn (fun i x => (f i x,g i x)) (fun x => (F x,G x)) atTop K := by
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hf ε hε,Metric.tendstoUniformlyOn_iff.mp hg ε hε]
    with i hi hj x hx
  exact max_lt (hi x hx) (hj x hx)

private theorem second_comp_germ {f : E → V} {A : V → W} {x : E} (h : ContDiffAt ℝ ∞ f x)
    {S : Set V} (hS : IsOpen S) (hx : f x ∈ S) (hA : ContDiffOn ℝ ∞ A S) :
    (fun p : V × (E →L[ℝ] V) => (fderiv ℝ A p.1).comp p.2) ∘ (fun y => (f y,fderiv ℝ f y))
      =ᶠ[𝓝 x] fderiv ℝ (A ∘ f) := by
  have hd := (h.of_le (show (1 : WithTop ℕ∞) ≤ ∞ by simp)).eventually (by simp)
  filter_upwards [hd,h.continuousAt.preimage_mem_nhds (hS.mem_nhds hx)] with z hz hmem
  exact (fderiv_comp z ((hA.contDiffAt (hS.mem_nhds hmem)).differentiableAt (by simp))
    (hz.differentiableAt one_ne_zero)).symm

/-- Chain rule in the locally uniform two-jet topology on one compact parameter set. -/
theorem uniform_hessian_comp_on_compact {K : Set E} (hK : IsCompact K)
    {f : ℕ → E → V} {F : E → V} (hf : TendstoUniformlyOn f F atTop K)
    (hD : TendstoUniformlyOn (fun i => fderiv ℝ (f i)) (fderiv ℝ F) atTop K)
    (hDD : TendstoUniformlyOn (fun i => fderiv ℝ (fderiv ℝ (f i)))
      (fderiv ℝ (fderiv ℝ F)) atTop K) (hs : ∀ i x, x ∈ K → ContDiffAt ℝ ∞ (f i) x)
    (hF : ∀ x ∈ K, ContDiffAt ℝ ∞ F x) {S : Set V} (hS : IsOpen S)
    (hFS : MapsTo F K S) {A : V → W} (hA : ContDiffOn ℝ ∞ A S) :
    TendstoUniformlyOn (fun i => fderiv ℝ (fderiv ℝ (A ∘ f i)))
      (fderiv ℝ (fderiv ℝ (A ∘ F))) atTop K := by
  let J (u : E → V) (x : E) := (u x,fderiv ℝ u x)
  have hJet (u : E → V) {x : E} (hu : ContDiffAt ℝ ∞ u x) : ContDiffAt ℝ ∞ (J u) x :=
    hu.prodMk (hu.fderiv_right (m := ∞) (by simp))
  have hDer (u : E → V) {x : E} (hu : ContDiffAt ℝ ∞ u x) :
      fderiv ℝ (J u) x = (fderiv ℝ u x).prod (fderiv ℝ (fderiv ℝ u) x) :=
    (hu.differentiableAt (by simp)).fderiv_prodMk
      ((hu.fderiv_right (m := 1) (by simp)).differentiableAt one_ne_zero)
  let T := ContinuousLinearMap.prodₗᵢ (𝕜 := ℝ) (E := E) (F := V) (G := E →L[ℝ] V) ℝ
  have hj : TendstoUniformlyOn (fun i => fderiv ℝ (J (f i))) (fderiv ℝ (J F)) atTop K := by
    have hh := T.isometry.uniformContinuous.comp_tendstoUniformlyOn (uniform_pair hD hDD)
    exact (hh.congr (.of_forall fun i x hx => (hDer (f i) (hs i x hx)).symm)).congr_right
      (fun x hx => (hDer F (hF x hx)).symm)
  let O := S ×ˢ (univ : Set (E →L[ℝ] V))
  have hO : IsOpen O := hS.prod isOpen_univ
  let B (p : V × (E →L[ℝ] V)) := (fderiv ℝ A p.1).comp p.2
  have hb : ContDiffOn ℝ ∞ B O :=
    ((hA.fderiv_of_isOpen hS (m := ∞) (by simp)).comp contDiffOn_fst
      (fun _ h => h.1)).clm_comp contDiffOn_snd
  have h := uniform_fderiv_comp_on_compact (A := B) hK (uniform_pair hf hD) hj
    (fun i x hx => (hJet (f i) (hs i x hx)).differentiableAt (by simp))
    (fun x hx => hJet F (hF x hx)) hO (fun _ hx => ⟨hFS hx,trivial⟩) hb
  have hm := Metric.eventually_mapsTo_of_uniform_compact hK hf
    (fun x hx => (hF x hx).continuousAt.continuousWithinAt) hS hFS
  exact (h.congr (hm.mono fun i hi x hx =>
    (second_comp_germ (hs i x hx) hS (hi hx) hA).fderiv_eq)).congr_right (fun x hx =>
      (second_comp_germ (hF x hx) hS (hFS hx) hA).fderiv_eq)

end DifferentialGeometry.HarmonicRadius
