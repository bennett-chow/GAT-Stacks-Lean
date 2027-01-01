/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscReferenceCores
import OriginalDiscGaugeRestrictionSources

/-! # Reference metric and strict pole in selected charts -/
noncomputable section
open scoped Matrix.Norms.Elementwise Topology ENNReal NNReal ContDiff
open Filter Set MeasureTheory
namespace DifferentialGeometry.PDE.RicciFlow

open Metric

/-- The actual fixed metric and pole before restriction.
Only the two affine background margins are required. -/
def nativeDiscReferenceData {X E ι : Type*} [TopologicalSpace X] [NormedAddCommGroup E]
    [NormedSpace ℂ E] [FiniteDimensional ℂ E] [Fintype ι]
    (Ω : TopologicalSpace.Opens X) (T : X → OpenPartialHomeomorph X E) (U : X → Set E)
    (P A R : X → E → ℝ) (Z : X → ℝ) (e : X → Module.Basis (Fin (Module.finrank ℝ E)) ℝ E)
    (h : X → E → E →L[ℝ] E →L[ℝ] ℝ) (r : X → ι → ℝ) (a : ι → ℝ)
    (l W : X → ℝ) (c b : ℝ) : Prop :=
  (∀ p, ContinuousOn (h p) (U p) ∧ ∀ z ∈ U p,
    (∀ v w, h p z v w = h p z w v) ∧ (∀ v, v ≠ 0 → 0 < h p z v v)) ∧
  (∀ x ∈ Ω, (∀ i, r x i ∈ Ioc (0 : ℝ) 1) ∧ l x ≤ 0) ∧
  Continuous W ∧ (∀ x, 0 < W x) ∧
  ∀ p, ∀ x ∈ Ω, x ∈ (T p).source → T p x ∈ U p →
    let z := T p x
    let H := Matrix.of (fun i j => h p z (e p i) (e p j))
    R p z / (Z p * Real.sqrt H.det) = W x * ∏ i, r x i ^ (a i) ∧
    ContDiffAt ℝ 2 (l ∘ (T p).symm) z ∧
    (∀ v, c * h p z v v ≤ nativeDiscLevi (P p) z v + nativeDiscLevi (l ∘ (T p).symm) z v) ∧
    (∀ v, c * h p z v v ≤ nativeDiscLevi (P p) z v + b * nativeDiscLevi (A p) z v +
      nativeDiscLevi (l ∘ (T p).symm) z v)

/-- Supply all pole clauses in the selected charts and
measure the projection derivative in the same reference form. -/
def nativeDiscReferenceAtlasContract : Prop :=
  ∀ {X E ι : Type*} [TopologicalSpace X] [CompactSpace X] [NormedAddCommGroup E]
    [NormedSpace ℂ E] [FiniteDimensional ℂ E] [Fintype ι]
    (Ω : TopologicalSpace.Opens X) (T : X → OpenPartialHomeomorph X E) (U : X → Set E)
    (P A R : X → E → ℝ) (Z : X → ℝ) (e : X → Module.Basis (Fin (Module.finrank ℝ E)) ℝ E)
    (h : X → E → E →L[ℝ] E →L[ℝ] ℝ) (r : X → ι → ℝ) (a : ι → ℝ) (l W : X → ℝ) (c b : ℝ),
    nativeDiscReferenceData Ω T U P A R Z e h r a l W c b →
    ∀ V K : X → Set E, (∀ p, V p ⊆ K p ∧ IsCompact (K p) ∧ K p ⊆ U p) →
    ∀ (O : TopologicalSpace.Opens X) (d q : X → ℝ) (y : X → E),
    O ≤ Ω → (∀ x ∈ O, q x ∈ Ioc (0 : ℝ) (∏ i, r x i)) →
    nativeDiscCoreEstimates O d q y T V →
    ∀ j : O → X, (range j).Finite →
      let S := fun x : O => (T (j x)).subtypeRestr (s := O) ⟨x⟩
      let H := fun x : O => h (j x) (S x x)
      (∀ x, x ∈ (S x).source ∧ S x x ∈ V (j x) ∩ (S x).target) →
      ∀ δ : ℝ, 0 < δ →
      ∃ m M D J B : ℝ, 0 < m ∧ 0 ≤ M ∧ 0 ≤ D ∧ 0 ≤ J ∧ 0 < B ∧
        nativeDiscPoleData S (P ∘ j) (A ∘ j) (R ∘ j) (Z ∘ j) (e ∘ j) b
          (fun x => l x) (fun x => q x) (fun x => W x) (fun x => r x) a H c m M D J ∧
        ∀ x : O, δ ≤ d x → ∀ v, ‖fderiv ℂ ((fun a : O => y a) ∘ (S x).symm)
          (S x x) v‖ ^ 2 ≤ B * H x v v

/-- Measure the derivative in the same reference metric used
to normalize the density. The restriction preserves both margins. -/
theorem native_disc_reference_atlas : nativeDiscReferenceAtlasContract := by
  intro X E ι _ _ _ _ _ _ Ω T U P A R Z e h r a l W c b hr V K hk O d q y ho hq hcore
    j hj S H hs δ hδ
  obtain ⟨hh, hl, hw, hp, hc⟩ := hr
  obtain ⟨m, M, hm, hM, he⟩ := native_disc_reference_cores U K h j hj
    (fun p => (hk p).2) (fun p => ⟨(hh p).1, fun z hz => ((hh p).2 z hz).2⟩)
  obtain ⟨D, B, hD, hB, hcd⟩ := hcore j hj hs δ hδ
  obtain ⟨A₀, ha⟩ := (Set.finite_range fun i => |a i|).bddAbove
  obtain ⟨L, hL⟩ := isCompact_univ.exists_bound_of_continuousOn
    (hw.log (fun x => (hp x).ne')).continuousOn
  let J := max (max A₀ L) 0
  have hK (x : O) : S x x ∈ K (j x) := (hk _).1 (hs x).2.1
  refine ⟨m, M, D, J, B / m, hm, hM, hD, le_max_right _ _, div_pos hB hm,
    ⟨fun i => (ha (mem_range_self i)).trans
      ((le_max_left _ _).trans (le_max_left _ _)), ?_⟩, ?_⟩
  · intro x z β Q G
    have hx : (x : X) ∈ (T (j x)).source := by
      have ht := (hs x).1
      rw [show (S x).source = Subtype.val ⁻¹' (T (j x)).source from
        (T (j x)).subtypeRestr_source _] at ht
      exact ht
    have hu := (hk (j x)).2.2 (hK x)
    obtain ⟨hd, hb, h₀, h₁⟩ := hc (j x) x (ho x.property) hx hu
    have hβ : β =ᶠ[𝓝 z] l ∘ (T (j x)).symm := by
      filter_upwards [(S x).open_target.mem_nhds (hs x).2.2] with w hw'
      exact congrArg l ((T (j x)).subtypeRestr_symm_apply (U := O) ⟨x⟩ hw')
    have hess : nativeDiscLevi β z = nativeDiscLevi (l ∘ (T (j x)).symm) z := by
      funext w
      unfold nativeDiscLevi
      rw [(hβ.fderiv (𝕜 := ℝ)).fderiv_eq]
    have ha' := hl _ (ho x.property)
    have hh' := (hh _).2 _ hu
    refine ⟨ha'.2, (hq _ x.property).1, (hq _ x.property).2, ha'.1, hp x, ?_,
      hd, hh'.1, hh'.2, fun w => (he x z (hK x) w).1, fun w => (he x z (hK x) w).2,
      hb.congr_of_eventuallyEq hβ, (hcd x).1, (hcd x).2.1, ?_, ?_⟩
    · rw [← Real.norm_eq_abs]
      exact (hL x (mem_univ _)).trans ((le_max_right _ _).trans (le_max_left _ _))
    · rw [hess]
      exact h₀
    · rw [hess]
      exact h₁
  · intro x hd v
    refine ((hcd x).2.2 hd v).trans ?_
    calc
      B * ‖v‖ ^ 2 = B / m * (m * ‖v‖ ^ 2) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left (he x _ (hK x) v).1 (div_pos hB hm).le

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_disc_reference_atlas))

end DifferentialGeometry.PDE.RicciFlow
end
