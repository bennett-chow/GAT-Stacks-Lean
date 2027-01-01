/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscDivisorProduct
import OriginalDiscReferenceCoresSources

/-! # Construct all projections for the moving metric estimate -/
noncomputable section
open scoped Matrix.Norms.Elementwise Topology ENNReal NNReal ContDiff
open Filter Set MeasureTheory
namespace DifferentialGeometry.PDE.RicciFlow

open Metric

/-- Derive the projection hypotheses of the polynomial metric
theorem from one ambient family. No selected charts or
projection-dependent estimates occur among the assumptions. -/
def nativeDiscMovingProjectionsContract : Prop :=
  ∀ {X E ι κ : Type*} [TopologicalSpace X] [CompactSpace X] [NormedAddCommGroup E]
    [NormedSpace ℂ E] [FiniteDimensional ℂ E] [Fintype ι] [Fintype κ]
    (Ω : TopologicalSpace.Opens X) (F : Ω → Type*) (T : X → OpenPartialHomeomorph X E)
    (U : X → Set E) (Y : X → E → κ → ℂ) (k : X → κ) (r : X → ι → ℝ) (a : ι → ℝ)
    (I : Set ℝ) (φ v : ℝ → X → ℝ) (P A R : X → E → ℝ) (Z : X → ℝ)
    (e : X → Module.Basis (Fin (Module.finrank ℝ E)) ℝ E)
    (G : X → ℝ → E → E →L[ℝ] E →L[ℝ] ℝ) (h : X → E → E →L[ℝ] E →L[ℝ] ℝ)
    (h₀ : ∀ x, F x → ℝ) (g₀ : ℝ → ∀ x, F x → ℝ) (l W : X → ℝ) (C b t₀ c B V : ℝ),
    nativeDiscImmersionAtlas T U Y k →
    (∀ x, x ∈ Ω ↔ 0 < ∏ i, r x i) →
    (∀ i, Continuous (fun x => r x i)) → (∀ x i, r x i ∈ Icc (0 : ℝ) 1) →
    (∀ p i, ∃ (L : E → ℝ) (D : E → ℂ), ContDiffOn ℝ 2 L (U p) ∧ AnalyticOnNhd ℂ D (U p) ∧
      ∀ z ∈ U p, r ((T p).symm z) i = Real.exp (L z) * ‖D z‖ ^ 2) →
    nativeDiscGlobalGauge Ω T U I φ v P A R Z e G C b →
    nativeDiscReferenceData Ω T U P A R Z e h r a l W c b →
    0 ≤ C → 0 < c → 0 ≤ B → 0 ≤ V →
    (∀ x ∈ Ω, -B * (1 - Real.log (∏ i, r x i)) ≤ l x) →
    (∀ t ∈ Ioc 0 b, ∀ x ∈ Ω, |v t x| ≤ V) →
    (∀ p, ∀ x : Ω, (x : X) ∈ (T p).source → T p x ∈ U p →
      ∃ z : F x → E, ∀ t ∈ Icc t₀ b, ∀ u,
        h p (T p x) (z u) (z u) = h₀ x u ∧ G p t (T p x) (z u) (z u) = g₀ t x u) →
    ∃ (J : Finset X) (d : J → X → ℝ), (∀ i, Continuous (d i)) ∧
      (∀ x, ∑ i, d i x = 1) ∧ (∀ x, ∃ i, 0 < d i x) ∧
      ∀ i, nativeDiscProjectionData (E := E) Ω F r a (fun t x => φ t x)
        (fun t x => v t x) (fun x => l x) (fun x => W x) I t₀ b h₀ g₀ (d i)

/-- Choose the projections once. Every threshold and every
subsequent chart selection use the same two ambient forms. -/
theorem native_disc_moving_projections : nativeDiscMovingProjectionsContract := by
  intro X E ι κ _ _ _ _ _ _ _ Ω F T U Y k r a I φ v P A R Z e G h h₀ g₀ l W C b t₀ c B V
    him hΩ hcont hr hframe hg href hC hc hB hV hl hv hmatch
  let R₀ := fun x => ∏ i, r x i
  obtain ⟨hrc, hrb, he⟩ := native_disc_divisor_product T U r hcont hr hframe
  obtain ⟨V₀, K, hk, J, d, hsum, hcov, hi⟩ :=
    native_disc_core_atlas T U Y k Ω R₀ him hrc hrb hΩ he
  have hsub := fun p => (hk p).2.2
  refine ⟨J, d, fun i => (hi i).1, hsum, hcov, ?_⟩
  intro i
  unfold nativeDiscProjectionData
  intro q
  obtain ⟨O, y, w, s, β, ho, ha, hle, hat, hcore⟩ := (hi i).2.2
  refine ⟨O, y, T, V₀, w, s, β, ho, fun x => (hle x).trans (hrb x).2, hat, ha, ?_⟩
  intro ι₀ j hj S V₁ hs δ hδ
  obtain ⟨K₀, hg'⟩ :=
    native_disc_global_gauge Ω T U I φ v P A R Z e G C b hg V₀ K hsub O ha j hj hs
  have hq (x) (hx : x ∈ O) : q x ∈ Ioc (0 : ℝ) (∏ n, r x n) :=
    ⟨(ho x).mp hx, hle x⟩
  obtain ⟨m, M, D, J₀, P₀, hm, hM, hD, hJ, hP, hp, hd⟩ :=
    native_disc_reference_atlas Ω T U P A R Z e h r a l W c b href
      V₀ K hsub O (d i) q y ha hq hcore j hj hs δ hδ.1
  have hmemb (x : O) : (x : X) ∈ (T (j x)).source := by
    have ht := (hs x).1
    rw [show (S x).source = Subtype.val ⁻¹' (T (j x)).source from
      (T (j x)).subtypeRestr_source _] at ht
    exact ht
  have hu (x : O) : T (j x) x ∈ U (j x) :=
    (hsub _).2.2 ((hsub _).1 (hs x).2.1)
  choose z hz using fun x : O => hmatch (j x) (ι₀ x) (hmemb x) (hu x)
  refine ⟨P ∘ j, A ∘ j, R ∘ j, Z ∘ j, e ∘ j, G ∘ j, fun x => h (j x) (S x x),
    C, K₀, c, m, M, D, J₀, V, B, P₀, z, hc, hm, hD, hM, hC, hV, hJ, hB, hP, hg', hp,
    fun t ht x => hv t ht _ (ι₀ x).property, fun x hx => ?_⟩
  exact ⟨hl _ (ι₀ x).property, hd x hx, hz x⟩

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_disc_moving_projections))

end DifferentialGeometry.PDE.RicciFlow
end
