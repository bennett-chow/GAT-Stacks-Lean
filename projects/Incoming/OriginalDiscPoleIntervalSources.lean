/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import DifferentialGeometry.Analysis.Schauder.Elliptic.ConstantCoefficient.Estimate
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscPoleInterval
import OriginalDiscGaugeBoundSources

/-! # The adapted atlas on the original positive sheet -/
noncomputable section
open scoped Matrix.Norms.Elementwise Topology ENNReal NNReal ContDiff
open Filter Set MeasureTheory
namespace DifferentialGeometry.PDE.RicciFlow

open Metric

/-- The reference form, discrepancy and pole on the original
positive sheet. Only the two affine endpoints enter here. -/
def nativeDiscPoleData {X E ι : Type*} [TopologicalSpace X] [NormedAddCommGroup E]
    [NormedSpace ℂ E] [FiniteDimensional ℂ E] [Fintype ι]
    (S : X → OpenPartialHomeomorph X E) (P A R : X → E → ℝ) (Z : X → ℝ)
    (e : X → Module.Basis (Fin (Module.finrank ℝ E)) ℝ E) (b : ℝ)
    (l q W : X → ℝ) (r : X → ι → ℝ) (a : ι → ℝ)
    (h : X → E →L[ℝ] E →L[ℝ] ℝ) (c m M D J : ℝ) : Prop :=
  (∀ i, |a i| ≤ J) ∧ ∀ x,
    let p := S x x
    let B := l ∘ (S x).symm
    let Q := q ∘ (S x).symm
    let H := Matrix.of (fun i j => h x (e x i) (e x j))
    l x ≤ 0 ∧ 0 < q x ∧ q x ≤ ∏ i, r x i ∧
    (∀ i, r x i ∈ Ioc (0 : ℝ) 1) ∧ 0 < W x ∧ |Real.log (W x)| ≤ J ∧
    R x p / (Z x * Real.sqrt H.det) = W x * ∏ i, r x i ^ (a i) ∧
    (∀ i j, h x i j = h x j i) ∧ (∀ w, w ≠ 0 → 0 < h x w w) ∧
    (∀ w, m * ‖w‖ ^ 2 ≤ h x w w) ∧ (∀ w, h x w w ≤ M * ‖w‖ ^ 2) ∧
    ContDiffAt ℝ 2 B p ∧ ContDiffAt ℝ 2 (Real.log ∘ Q) p ∧
    (∀ w, |nativeDiscLevi (Real.log ∘ Q) p w| ≤ D * ‖w‖ ^ 2) ∧
    (∀ w, c * h x w w ≤ nativeDiscLevi (P x) p w + nativeDiscLevi B p w) ∧
    (∀ w, c * h x w w ≤ nativeDiscLevi (P x) p w + b * nativeDiscLevi (A x) p w +
      nativeDiscLevi B p w)

/-- Derive the whole atlas test, retaining the lower real
volume comparison in the same basis for the final estimate. -/
def nativeDiscAdaptedAtlasContract : Prop :=
  ∀ {X E ι : Type*} [TopologicalSpace X] [NormedAddCommGroup E]
    [NormedSpace ℂ E] [FiniteDimensional ℂ E] [Fintype ι]
    (S : X → OpenPartialHomeomorph X E) (U : X → Set E) (I : Set ℝ)
    (φ v : ℝ → X → ℝ) (P A R : X → E → ℝ) (Z : X → ℝ)
    (e : X → Module.Basis (Fin (Module.finrank ℝ E)) ℝ E)
    (G : X → ℝ → E → E →L[ℝ] E →L[ℝ] ℝ) (C K b : ℝ)
    (l q W : X → ℝ) (r : X → ι → ℝ) (a : ι → ℝ)
    (h : X → E →L[ℝ] E →L[ℝ] ℝ) (c m M D J V : ℝ),
    0 ≤ b → 0 < c → 0 < m → 0 ≤ D →
    nativeDiscGaugeData S U I φ v P A R Z e G C K b →
    nativeDiscPoleData S P A R Z e b l q W r a h c m M D J →
    (∀ t ∈ Ioc 0 b, ∀ x, |v t x| ≤ V) →
    let f := fun x => nativeDiscGauge (fun t => φ t ∘ (S x).symm) (P x) (A x)
    ∃ κ : ℝ, 0 < κ ∧
      let u := nativeDiscBarrier φ l q C (V + Module.finrank ℝ E) κ
      nativeDiscAtlasFlow S U f u b (C + (K + b * K)) (c / 2) M
        (Real.exp (V + 2 * J)) (2 * J / κ) ∧
      ∀ t ∈ Ioc 0 b, ∀ x,
        let H := Matrix.of (fun i j => h x (e x i) (e x j))
        let F := Matrix.of (fun i j => G x t (S x x) (e x i) (e x j))
        let L := 1 - Real.log (∏ i, r x i)
        Real.exp (-V) * Real.exp (-(2 * J) * L) * H.det ≤ F.det

/-- Propagate strictness in the original affine gauge and
choose the perturbation before the clock and center. The
lower volume bound retains exactly the same frame. -/
theorem native_disc_adapted_atlas : nativeDiscAdaptedAtlasContract := by
  intro X E ι _ _ _ _ _ S U I φ v P A R Z e G C K b l q W r a h c m M D J V
    hb hc hm hD hg hp hv f
  obtain ⟨hover, hflow⟩ := native_disc_gauge_overlap S U I φ v P A R Z e G C K b hb hg
  obtain ⟨κ, hk, htest⟩ := native_disc_adapted_center c m D hc hm hD
  refine ⟨κ, hk, ?_⟩
  intro u
  obtain ⟨_, hi, _, _, _, hd, hφ, hchart, _⟩ := hg
  have hcenter (t : ℝ) (ht : t ∈ Ioc 0 b) (x : X) :
      Real.exp (-V) * Real.exp (-(2 * J) * (1 - Real.log (∏ i, r x i))) *
        (Matrix.of (fun i j => h x (e x i) (e x j))).det ≤
        (Matrix.of (fun i j => G x t (S x x) (e x i) (e x j))).det ∧
      nativeDiscCenterData (e x) (G x t (S x x)) (fun j => u j ∘ (S x).symm) (S x x)
        t (c / 2) M (Real.exp (V + 2 * J) * Real.exp (2 * J / κ * u t x)) := by
    have ht' := Ioc_subset_Icc_self ht
    obtain ⟨hx, hu, _, hz, _, hdata⟩ := hchart x
    have he := (S x).left_inv hx
    obtain ⟨_, _, hreg, hR, _, _, hgs, hgp, heq, hspeed⟩ := (hdata t ht').2 (S x x) hu
    obtain ⟨hl, hq, hqr, hr, hw, hw', hratio, hhs, hhp, hmin, hmax, hl', hq',
      hlog, h₀, hb'⟩ := hp.2 x
    let g := fun j => φ j ∘ (S x).symm
    let B := l ∘ (S x).symm
    let Q := q ∘ (S x).symm
    let p := S x x
    have hei : (S x).symm p = x := he
    have hstrict := native_disc_pole_interval (P x) (A x) B (g t) (G x t p) (h x)
      p c t b ht' h₀ hb' heq
    have H := htest (e x) (G x t p) (h x) g B Q (r x) a p t C M (W x) J V
      (v t ((S x).symm p)) (R x p) (Z x) ht.1.le (hφ t ht' _)
      (by simpa only [B, Function.comp_apply, hei] using hl)
      (by simpa only [Q, Function.comp_apply, hei] using hq)
      (by simpa only [Q, Function.comp_apply, hei] using hqr)
      hreg hl' hq' (hd t (hi ht') _) (by rw [hei]; exact hv t ht x)
      hgs hgp hhs hhp hmin hmax hstrict hlog hr hp.1 hw hw' hR hz hspeed hratio
    refine ⟨H.2.1, ?_⟩
    have H' : nativeDiscCenterData (e x) (G x t p) (fun j => u j ∘ (S x).symm) p
        t (c / 2) M (Real.exp (V + 2 * J) * Real.exp (2 * J / κ * u t ((S x).symm p))) :=
      H.2.2
    rw [hei] at H'
    exact H'
  refine ⟨⟨hover, ?_⟩, fun t ht x => (hcenter t ht x).1⟩
  intro t ht x
  have ht' := Ioc_subset_Icc_self ht
  obtain ⟨_, _, _, _, _, hdata⟩ := hchart x
  obtain ⟨hf, hlev⟩ := hflow t ht' x
  exact ⟨e x, _, G x t, hf, (hdata t ht').1, hlev, (hcenter t ht x).2⟩

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_disc_adapted_atlas))

end DifferentialGeometry.PDE.RicciFlow
end
