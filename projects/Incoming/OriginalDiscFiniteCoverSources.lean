/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import DifferentialGeometry.Analysis.Schauder.Elliptic.ConstantCoefficient.Estimate
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscFiniteCover
import OriginalDiscBarrierContinuitySources

/-! # Uniform polynomial comparison on the regular carrier -/
noncomputable section
open scoped Matrix.Norms.Elementwise Topology ENNReal NNReal ContDiff
open Filter Set MeasureTheory
namespace DifferentialGeometry.PDE.RicciFlow

open Metric

/-- Original data available for one projection. Both quadratic
forms are evaluated on the same original tangent vectors,
via their coordinates in the selected chart. -/
def nativeDiscProjectionData {X E ι : Type*} [TopologicalSpace X] [NormedAddCommGroup E]
    [NormedSpace ℂ E] [FiniteDimensional ℂ E] [Fintype ι]
    (Ω : TopologicalSpace.Opens X) (F : Ω → Type*) (r : X → ι → ℝ) (a : ι → ℝ)
    (φ v : ℝ → Ω → ℝ) (l W : Ω → ℝ) (I : Set ℝ) (t₀ b : ℝ)
    (h₀ : ∀ x, F x → ℝ) (g₀ : ℝ → ∀ x, F x → ℝ) (d : X → ℝ) : Prop :=
  let q := fun x => d x * (∏ i, r x i)
  ∃ (O : TopologicalSpace.Opens X) (y : X → E) (T : X → OpenPartialHomeomorph X E)
    (U : X → Set E) (w : X → E → ℝ) (s : X → E → ℂ) (B : X → E → E),
    (∀ p, p ∈ O ↔ 0 < q p) ∧ (∀ p, q p ≤ 1) ∧ nativeDiscAmbientData q y T U w s B ∧
    ∃ ho : O ≤ Ω,
      let ι₀ := fun x : O => (⟨x, ho x.property⟩ : Ω)
      ∀ j : O → X, (range j).Finite →
        let S := fun x : O => (T (j x)).subtypeRestr (s := O) ⟨x⟩
        let V₀ := fun x => U (j x) ∩ (S x).target
        (∀ x, x ∈ (S x).source ∧ S x x ∈ V₀ x) →
        ∀ δ ∈ Ioc (0 : ℝ) 1,
        ∃ (P A R : O → E → ℝ) (Z : O → ℝ)
          (e : O → Module.Basis (Fin (Module.finrank ℝ E)) ℝ E)
          (G : O → ℝ → E → E →L[ℝ] E →L[ℝ] ℝ) (h : O → E →L[ℝ] E →L[ℝ] ℝ)
          (C K c m M D J V B₀ P₀ : ℝ) (z : ∀ x, F (ι₀ x) → E),
          0 < c ∧ 0 < m ∧ 0 ≤ D ∧ 0 ≤ M ∧ 0 ≤ C ∧ 0 ≤ V ∧ 0 ≤ J ∧ 0 ≤ B₀ ∧ 0 < P₀ ∧
          nativeDiscGaugeData S V₀ I (fun t => φ t ∘ ι₀) (fun t => v t ∘ ι₀)
            P A R Z e G C K b ∧
          nativeDiscPoleData S P A R Z e b (l ∘ ι₀) (fun x : O => q x)
            (W ∘ ι₀) (fun x : O => r x) a h c m M D J ∧
          (∀ t ∈ Ioc 0 b, ∀ x, |v t (ι₀ x)| ≤ V) ∧
          ∀ x : O, δ ≤ d x →
            -B₀ * (1 - Real.log (∏ i, r x i)) ≤ l (ι₀ x) ∧
            (∀ u, ‖fderiv ℂ ((fun p : O => y p) ∘ (S x).symm) (S x x) u‖ ^ 2 ≤
              P₀ * h x u u) ∧
            ∀ t ∈ Icc t₀ b, ∀ u, h x (z x u) (z x u) = h₀ (ι₀ x) u ∧
              G x t (S x x) (z x u) (z x u) = g₀ t (ι₀ x) u

/-- All projections use one scalar path, density factors,
divisor, and pair of forms on the regular carrier. Choose
a single natural exponent before time, point and direction. -/
def nativeDiscPolynomialMetricContract : Prop :=
  ∀ {X E ι α : Type*} [TopologicalSpace X] [T2Space X] [CompactSpace X]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [Nontrivial E] [FiniteDimensional ℂ E] [Fintype ι]
    (Ω : TopologicalSpace.Opens X) (F : Ω → Type*) (r : X → ι → ℝ) (a : ι → ℝ)
    (φ v : ℝ → Ω → ℝ) (l W : Ω → ℝ) (I : Set ℝ) (t₀ b : ℝ)
    (h₀ : ∀ x, F x → ℝ) (g₀ : ℝ → ∀ x, F x → ℝ) (d : α → X → ℝ),
    0 < t₀ → 0 ≤ b → (∀ x : Ω, ∀ i, r x i ∈ Ioc (0 : ℝ) 1) →
    (∀ x u, 0 ≤ h₀ x u) → (∀ i, Continuous (d i)) → (∀ x, ∃ i, 0 < d i x) →
    (∀ i, nativeDiscProjectionData (E := E) Ω F r a φ v l W I t₀ b h₀ g₀ (d i)) →
    ∃ N : ℕ, 0 < N ∧ ∀ t ∈ Icc t₀ b, ∀ x : Ω, ∀ u,
      let L := 1 - Real.log (∏ i, r x i)
      Real.exp (-(N : ℝ) * L) * h₀ x u ≤ g₀ t x u ∧
      g₀ t x u ≤ Real.exp ((N : ℝ) * L) * h₀ x u

/-- Point, shifted clock and original vector form one test.
Only its base point enters the choice of a projection. -/
theorem native_disc_polynomial_metric : nativeDiscPolynomialMetricContract := by
  intro X E ι α _ _ _ _ _ _ _ _ Ω F r a φ v l W I t₀ b h₀ g₀ d ht₀ hb hr hh hd hi hdata
  let Z := Σ x : Ω, (Icc t₀ b) × F x
  let π := fun z : Z => (z.1 : X)
  let L := fun z : Z => 1 - Real.log (∏ i, r (π z) i)
  let H := fun z : Z => h₀ z.1 z.2.2
  let G := fun z : Z => g₀ z.2.1 z.1 z.2.2
  have hR (x : Ω) : (∏ i, r x i) ∈ Ioc (0 : ℝ) 1 :=
    ⟨Finset.prod_pos (fun i _ => (hr x i).1),
      Finset.prod_le_one₀ (fun i _ => (hr x i).1.le) (fun i _ => (hr x i).2)⟩
  have hl (z : Z) : 1 ≤ L z := by
    unfold L π
    linarith only [Real.log_nonpos (hR z.1).1.le (hR z.1).2]
  suffices ∃ N : ℕ, 0 < N ∧ ∀ z, Real.exp (-(N : ℝ) * L z) * H z ≤ G z ∧
      G z ≤ Real.exp ((N : ℝ) * L z) * H z by
    obtain ⟨N, hN, h⟩ := this
    exact ⟨N, hN, fun t ht x u => h ⟨x, ⟨t, ht⟩, u⟩⟩
  refine native_disc_finite_cover d π L H G hd hi hl (fun z => hh _ _) ?_
  intro i δ hδ
  let q := fun x => d i x * (∏ j, r x j)
  obtain ⟨O, y, T, U, w, s, B, ho, hq, ha, hsub, hw⟩ := hdata i
  let ι₀ := fun x : O => (⟨x, hsub x.property⟩ : Ω)
  obtain ⟨j, hj, hx, hs⟩ := native_disc_proper_estimate O q y T U w s B ho hq ha
  obtain ⟨P, A, R, Z', e, g, h, C, K, c, m, M, D, J, V, B₀, P₀, z,
    hc, hm, hD, hM, hC, hV, hJ, hB, hP, hg, hp, hv, hgood⟩ := hw j hj hx δ hδ
  obtain ⟨C', D', k, b', h₁, h₂, h₃, h₄, htest⟩ :=
    hs I (fun t => φ t ∘ ι₀) (fun t => v t ∘ ι₀) P A R Z' e g C K b (l ∘ ι₀) (W ∘ ι₀)
      (fun x : O => r x) a h c m M D J V t₀ B₀ P₀ δ hb hc hm hD hM hC hV hJ ht₀
      hB hP hδ hg hp hv
  refine ⟨C', D', k, b', h₁, h₂, h₃, h₄, ?_⟩
  rintro ⟨x, ⟨t, ht⟩, u⟩ hdx
  have hdx' : δ ≤ d i x := hdx
  let p : O := ⟨x, (ho _).mpr (mul_pos (hδ.1.trans_le hdx') (hR x).1)⟩
  obtain ⟨hlow, hproj, he⟩ := hgood p hdx'
  have htest' := htest t ht p (mul_le_mul_of_nonneg_right hdx' (hR x).1.le)
    hlow hproj (z p u)
  rw [(he t ht u).1, (he t ht u).2] at htest'
  exact htest'

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_disc_polynomial_metric))

end DifferentialGeometry.PDE.RicciFlow
end
