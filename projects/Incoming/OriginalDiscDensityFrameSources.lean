/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import DifferentialGeometry.Analysis.Schauder.Elliptic.ConstantCoefficient.Estimate
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscDensityFrame
import OriginalDiscLiftSectionsSources

/-! # Original chart bounds from the compact ambient construction -/
noncomputable section
open scoped Matrix.Norms.Elementwise Topology ENNReal NNReal ContDiff
open Filter Set MeasureTheory
namespace DifferentialGeometry.PDE.RicciFlow

open Metric

/-- Quantitative proper-window metric bounds directly in the
original chart. Only the points of use require the good height
and projection inequalities. All inverse branches, their
differentials, and projected tests are internal to the proof. -/
def nativeDiscOriginalBoundsContract : Prop :=
  ∀ {X E : Type*} [TopologicalSpace X] [T2Space X] [CompactSpace X]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] [Nontrivial E]
    (O : TopologicalSpace.Opens X) (q : X → ℝ) (y : X → E)
    (T : X → OpenPartialHomeomorph X E) (U : X → Set E)
    (w : X → E → ℝ) (s : X → E → ℂ) (B : X → E → E),
    (∀ p, p ∈ O ↔ 0 < q p) → (∀ p, q p ≤ 1) → nativeDiscAmbientData q y T U w s B →
    let Y := fun x : O => y x
    ∃ j : O → X, (range j).Finite ∧
      let S := fun x : O => (T (j x)).subtypeRestr (s := O) ⟨x⟩
      let V := fun x => U (j x) ∩ (S x).target
      (∀ x, x ∈ (S x).source ∧ S x x ∈ V x) ∧
      ∀ (u : ℝ → O → ℝ) (f : O → ℝ → E → ℝ) (a b F c A N d κ H P ρ δ : ℝ),
        0 < a → 0 ≤ F → 0 < c → 0 ≤ A → 0 ≤ N → 0 < κ →
        0 ≤ H → 0 < P → 0 < ρ → 0 ≤ δ →
        ContinuousOn (Function.uncurry u) (Ioc 0 b ×ˢ univ) →
        (∀ t ∈ Ioc 0 b, ∀ x : O, 1 - κ * Real.log (q x) ≤ u t x) →
        nativeDiscAtlasFlow S V f u b F c A N d →
        ∃ C D k l : ℝ, 0 < C ∧ 0 ≤ D ∧ 0 < k ∧ 0 ≤ l ∧
        ∀ t ∈ Icc a b, ∀ x : O, ∀ L : ℝ, u t x ≤ H * L →
        let z := S x x
        let J := fderiv ℂ (Y ∘ (S x).symm) z
        ∀ (e : Module.Basis (Fin (Module.finrank ℝ E)) ℝ E)
          (g h : E →L[ℝ] E →L[ℝ] ℝ),
          (∀ v w, g v w = g w v) → (∀ v, v ≠ 0 → 0 < g v v) →
          (∀ v w, h v w = h w v) → (∀ v, v ≠ 0 → 0 < h v v) →
          (∀ v, g v v = nativeDiscLevi (f x t) z v) →
          (∀ v, ‖J v‖ ^ 2 ≤ P * h v v) →
          ρ * Real.exp (-δ * L) * (Matrix.of (fun i j => h (e i) (e j))).det ≤
            (Matrix.of (fun i j => g (e i) (e j))).det →
          ∀ v, k * Real.exp (-l * L) * h v v ≤ g v v ∧
            g v v ≤ C * Real.exp (D * L) * h v v

private theorem inverse_regular {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    (P Z : E → E) (x y : E) (J : E ≃L[ℂ] E)
    (ha : AnalyticAt ℂ P x) (hd : HasFDerivAt P (J : E →L[ℂ] E) x)
    (hp : P x = y) (hz : Z y = x) (hc : ContinuousAt Z y)
    (he : ∀ᶠ w in 𝓝 y, P (Z w) = w) : ContDiffAt ℂ 2 Z y := by
  let : CompleteSpace E := FiniteDimensional.complete ℂ E
  subst y
  have hs : HasStrictFDerivAt P (J : E →L[ℂ] E) x := hd.fderiv ▸ ha.hasStrictFDerivAt
  have h₁ : AnalyticAt ℂ (hs.localInverse P J x) (P x) :=
    (hs.toOpenPartialHomeomorph P).analyticAt_symm' (i := J)
      hs.mem_toOpenPartialHomeomorph_source ha hd.fderiv
  have ht := hc.tendsto
  rw [hz] at ht
  apply AnalyticAt.contDiffAt
  apply h₁.congr
  filter_upwards [he, ht.eventually hs.eventually_left_inverse] with w hw h
  rwa [hw] at h

private theorem analytic_projection {X E : Type*} [TopologicalSpace X]
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    (O : TopologicalSpace.Opens X) (q : X → ℝ) (y : X → E) (x : O)
    (T : OpenPartialHomeomorph X E) (K U : Set E)
    (w : E → ℝ) (s : E → ℂ) (B : E → E) (ho : ∀ p, p ∈ O ↔ 0 < q p)
    (h : nativeDiscPatch K U (q ∘ T.symm) w s B)
    (he : ∀ z ∈ U, 0 < q (T.symm z) → s z • y (T.symm z) = B z) :
    let S := T.subtypeRestr (s := O) ⟨x⟩
    ∀ z ∈ U ∩ S.target, AnalyticAt ℂ ((fun p : O => y p) ∘ S.symm) z := by
  intro S z hz
  obtain ⟨_, hu, _, _, _, hs, hb, hq⟩ := h
  have hi (p : E) (ht : p ∈ S.target) : (S.symm p : X) = T.symm p :=
    T.subtypeRestr_symm_apply (U := O) ⟨x⟩ ht
  have hd (p : E) (hp : p ∈ U ∩ S.target) : 0 < q (T.symm p) ∧ s p ≠ 0 := by
    have hpos : 0 < q (T.symm p) := by
      rw [← hi p hp.2]
      exact (ho _).mp (S.symm p).property
    refine ⟨hpos, fun h₀ => hpos.ne' ?_⟩
    simpa [h₀] using hq _ hp.1
  apply (((hs z hz.1).inv (hd z hz).2).smul (hb z hz.1)).congr
  filter_upwards [(hu.inter S.open_target).mem_nhds hz] with p hp
  change (s p)⁻¹ • B p = y (S.symm p)
  rw [hi p hp.2, ← he p hp.1 (hd p hp).1, inv_smul_smul₀ (hd p hp).2]

/-- Fix the constants before the point and tangent vector.
Recover the original direction by composing the two actual
differentials, with no quantitative inverse loss in this step. -/
theorem native_disc_original_bounds : nativeDiscOriginalBoundsContract := by
  intro X E _ _ _ _ _ _ _ O q y T U w s B ho hq h Y
  obtain ⟨M, r, j, I, J, hm, hr, hj, hx, hsheet⟩ :=
    native_disc_original_sheet O q y T U w s B ho hq h
  let S := fun x : O => (T (j x)).subtypeRestr (s := O) ⟨x⟩
  let Q := fun x : O => q x
  refine ⟨j, hj, fun x => ⟨(hx x).1, (hx x).2.1⟩, ?_⟩
  intro u f a b F c A N d κ H P ρ δ ha hF hc hA hN hk hH hP hρ hδ hu hlow hf
  have hdata := hsheet u f b F c A N d κ hc hA hN hk hu hlow hf
  have hdim : 1 ≤ Module.finrank ℝ E := Module.finrank_pos
  obtain ⟨C, D, k, l, hC, hD, hk', hl, hbound⟩ :=
    native_disc_two_sided (E := E) hdim 4 a b (N * A * M ^ 2) (1 / c) (d + 2 / κ)
      κ r F H P ρ δ ha (by positivity) (by positivity) hk hr hF hH hP hρ hδ
  refine ⟨C, D, k, l, hC, hD, hk', hl, ?_⟩
  intro t ht x L hL z J' e g h₀ hgs hgp hhs hhp hg hproj hdet
  obtain ⟨e', he, hd⟩ := native_disc_density_frame e g h₀ _ hhs hhp hdet
  let Z := S x ∘ I x
  let W := (J x : E →L[ℂ] E).restrictScalars ℝ
  obtain ⟨_, hmem, hi, hJ, hZ⟩ := hx x
  have hzx : Z (Y x) = z := congrArg (S x) hi
  have hw (v : E) : ‖W v‖ ^ 2 ≤ P * h₀ v v := by
    have heq : J' = (J x : E →L[ℂ] E) := hJ.fderiv
    rw [heq] at hproj
    exact hproj v
  refine hbound Q u Y I _ hdata t ht x L hL W e' g h₀ he hgs hgp ?_ hw hd
  intro v
  have ht' : t ∈ Icc 0 b := ⟨ha.le.trans ht.1, ht.2⟩
  have hreg : ContDiffAt ℝ 2 (f x t) (Z (Y x)) := by
    rw [hzx]
    exact ((hf.1.1 x).2 t ht' z hmem).2
  have h2 : ContDiffAt ℂ 2 Z (Y x) := by
    have hS := (hx x).1
    obtain ⟨_, _, hpatch, he⟩ := h (j x)
    have ha' := analytic_projection O q y x (T (j x)) _ _ _ _ _ ho hpatch he z hmem
    have hp : (Y ∘ (S x).symm) z = Y x := congrArg Y ((S x).left_inv hS)
    have hI := hdata.2.2.2.2.2.1 x
    refine inverse_regular _ Z z (Y x) (J x) ha' hJ hp hzx hZ.continuousAt ?_
    have hc' : ∀ᶠ w in 𝓝 (Y x), I x w ∈ (S x).source :=
      hI.1.eventually ((S x).open_source.mem_nhds (hi.symm ▸ hS))
    filter_upwards [hc', hI.2.2] with w hw hy
    change Y ((S x).symm (S x (I x w))) = w
    rw [(S x).left_inv hw]
    exact hy
  have heq := (native_disc_pullback Z (f x t) (Y x) h2 hreg).2 (W v)
  rw [hzx, hZ.fderiv] at heq
  exact (hg v).trans ((congrArg (nativeDiscLevi (f x t) z)
    ((J x).symm_apply_apply v).symm).trans heq.symm)

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_disc_original_bounds))

end DifferentialGeometry.PDE.RicciFlow
end
