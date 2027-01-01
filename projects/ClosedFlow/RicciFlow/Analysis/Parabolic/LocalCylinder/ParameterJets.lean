/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Parabolic.LocalCylinder.ProductParameter

/-! # Actual parameter jets preserve a homogeneous parabolic equation -/

noncomputable section
open Set Filter
open scoped ContDiff Topology
namespace RicciFlow.Analysis.Parabolic.LocalCylinder
variable {E F ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype ι]

/-- A fixed parameter direction preserves joint smoothness on a closed time
slab and an open product of spatial and parameter domains. -/
theorem contDiffOn_parameter_directional
    {a b : ℝ} (hab : a < b) {U : Set E} {V : Set F} (hU : IsOpen U) (hV : IsOpen V)
    {u : ℝ → E × F → ℝ}
    (hu : ContDiffOn ℝ ∞ (Function.uncurry u) (Icc a b ×ˢ (U ×ˢ V))) (v : F) :
    ContDiffOn ℝ ∞
      (fun q : ℝ × (E × F) => fderiv ℝ (fun y => u q.1 (q.2.1, y)) q.2.2 v)
      (Icc a b ×ˢ (U ×ˢ V)) := by
  have hd := DifferentialGeometry.Analysis.spatialFDeriv_contDiffOn
    (uniqueDiffOn_Icc hab) (hU.prod hV) hu
  have hh := hd.clm_apply (contDiffOn_const (c := ((0 : E), v)))
  apply hh.congr
  intro q hq
  have hs : DifferentiableAt ℝ (u q.1) q.2 :=
    ((hu.comp (contDiff_const.prodMk contDiff_id).contDiffOn
      (fun z hz => ⟨hq.1, hz⟩)).contDiffAt ((hU.prod hV).mem_nhds hq.2)).differentiableAt
        (by simp)
  rw [RicciFlow.Analysis.Compactness.fderiv_slice_eq_comp_inr hs]
  rfl

/-- Every finite actual parameter jet of a smooth solution satisfies the same
homogeneous parabolic equation when its coefficients are parameter independent.
This proves the differentiated equations, with the final time included. -/
theorem parameter_jet_smooth_and_equation
    {a b : ℝ} (hab : a < b) {U : Set E} {V : Set F} (hU : IsOpen U) (hV : IsOpen V)
    (e : ι → E) (A : ℝ → E → Matrix ι ι ℝ) (drift : ℝ → E → E)
    (u : ℝ → E × F → ℝ)
    (hu : ContDiffOn ℝ ∞ (Function.uncurry u) (Icc a b ×ˢ (U ×ˢ V)))
    (hA : ∀ t ∈ Icc a b, ∀ x ∈ U, ∀ i j,
      DifferentiableAt ℝ (fun z => A t z i j) x)
    (hB : ∀ t ∈ Icc a b, ∀ x ∈ U, DifferentiableAt ℝ (drift t) x)
    (heq : ∀ t ∈ Icc a b, ∀ x ∈ U, ∀ y ∈ V,
      cylinderOperator a b e A drift (fun s z => u s (z, y)) t x = 0)
    (k : ℕ) (v : Fin k → F) :
    ContDiffOn ℝ ∞
      (fun q : ℝ × (E × F) => iteratedFDeriv ℝ k
        (fun y => u q.1 (q.2.1, y)) q.2.2 v) (Icc a b ×ˢ (U ×ˢ V)) ∧
    ∀ t ∈ Icc a b, ∀ x ∈ U, ∀ y ∈ V,
      cylinderOperator a b e A drift
        (fun s z => iteratedFDeriv ℝ k (fun w => u s (z, w)) y v) t x = 0 := by
  induction k with
  | zero =>
    simp only [iteratedFDeriv_zero_apply, Prod.eta]
    constructor
    · convert hu using 1
      funext q
      rfl
    · exact heq
  | succ k ih =>
    let w := fun s (z : E × F) => iteratedFDeriv ℝ k (fun y => u s (z.1, y)) z.2 (Fin.tail v)
    have hw := ih (Fin.tail v)
    have hsmooth := contDiffOn_parameter_directional (u := w) hab hU hV hw.1 (v 0)
    have hid (s : ℝ) (hs : s ∈ Icc a b) (x : E) (hx : x ∈ U) (y : F) (hy : y ∈ V) :
        fderiv ℝ (fun z => w s (x, z)) y (v 0) =
          iteratedFDeriv ℝ (k + 1) (fun z => u s (x, z)) y v := by
      have hslice : ContDiffAt ℝ ∞ (fun z => u s (x, z)) y :=
        (hu.comp (contDiff_const.prodMk (contDiff_const.prodMk contDiff_id)).contDiffOn
          (fun z hz => ⟨hs, hx, hz⟩)).contDiffAt (hV.mem_nhds hy)
      exact ((hslice.iteratedFDeriv_right (m := 1) (by simp)).differentiableAt
        (by norm_num)).iteratedFDeriv_succ_apply_left'.symm
    refine ⟨hsmooth.congr (fun q hq => (hid q.1 hq.1 q.2.1 hq.2.1 q.2.2 hq.2.2).symm), ?_⟩
    intro t ht x hx y hy
    have hh := cylinderOperator_parameter_directional hab hU hV e A drift w hw.1
      ht hx hy (hA t ht x hx) (hB t ht x hx) (v 0)
    have hzero : (fun z => cylinderOperator a b e A drift (fun s x => w s (x, z)) t x)
        =ᶠ[𝓝 y] (fun _ => (0 : ℝ)) := by
      filter_upwards [hV.mem_nhds hy] with z hz
      exact hw.2 t ht x hx z hz
    rw [hzero.fderiv_eq] at hh
    simp only [fderiv_const_apply, zero_apply] at hh
    rw [cylinderOperator_congr_on hU e A drift _ _
      (fun s hs z hz => hid s hs z hz y hy) ht hx] at hh
    exact hh
end RicciFlow.Analysis.Parabolic.LocalCylinder
