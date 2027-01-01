/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedOriginalVaryingOpenRows
import RicciFlow.Bamler.MetricFlow.PairVaryingSubsequence
import RicciFlow.Bamler.MetricFlow.SmoothConvergence

/-! # Restriction and extraction of smooth loci for varying metric-flow pairs -/
noncomputable section
open Set Filter Bamler Bamler.MetricFlow Bamler.MetricFlowPair Bamler.MetricFlow.SmoothConvergence
namespace RicciFlow.VolumeDichotomy
universe u v
/-- Equal source pairs and equal ambient comparison embeddings transport every smooth witness. -/
theorem smoothLocus_heq_of_same_rows
    {I I' : Option ℕ → Set ℝ} {P : ∀ o, MetricFlowPair.{u} (I o)}
    {P' : ∀ o, MetricFlowPair.{u} (I' o)} {A J : Set ℝ}
    (C : Correspondence.{u, v} (fun o => (P o).flow) A)
    (C' : Correspondence.{u, v} (fun o => (P' o).flow) A)
    {hi : ∀ o, (P o).times.OrdConnected} {hn : ∀ o, (P o).times.Nontrivial}
    {hc : RegularPartsCompatible P}
    {hi' : ∀ o, (P' o).times.OrdConnected} {hn' : ∀ o, (P' o).times.Nontrivial}
    {hc' : RegularPartsCompatible P'} (domains : ∀ o, I o = I' o)
    (pairs : ∀ o, HEq (P o) (P' o)) (spaces : C.Space = C'.Space)
    (metrics : HEq C.metric C'.metric) (times : ∀ o, C.times o = C'.times o)
    (maps : ∀ o, HEq (C.embedding o) (C'.embedding o)) :
    HEq (smoothSet C J hi hn hc) (smoothSet C' J hi' hn' hc') := by
  have eI : I = I' := funext domains
  subst I'
  have eP : P = P' := funext fun o => eq_of_heq (pairs o)
  subst P'
  have eE : HEq C.embedding C'.embedding := by
    apply Function.hfunext rfl
    intro o o' eq
    obtain rfl := eq_of_heq eq
    exact maps o
  have eC : C = C' := by
    cases C
    cases C'
    simp only [Correspondence.mk.injEq]
    exact ⟨spaces, metrics, funext times, eE⟩
  subst C'
  rfl

private theorem extractDomain {I U : ℕ → Set ℝ} {A B : Set ℝ}
    (incl : ∀ i, U i ⊆ I i) (lim : B ⊆ A) (o : Option ℕ) :
    o.elim B U ⊆ o.elim A I := by
  cases o with
  | none => exact lim
  | some i => exact incl i

/-- Restricting each original time interval and extracting the same rows
commute at the full native smooth-locus witness. The comparison embeddings,
curvature, time sets, terminal clause and volume bounds travel together. -/
theorem varying_restricted_smoothSet_subsequence
    {I U : ℕ → Set ℝ} {A B J : Set ℝ} (P : ∀ n, MetricFlowPair.{u} (I n))
    (Q : MetricFlowPair.{u} A)
    (C : Correspondence.{u, v} (fun o => (varyingFamily P Q o).flow) A)
    (incl : ∀ i, U i ⊆ I i) (lim : B ⊆ A) (σ : ℕ → ℕ) :
    let hU := extractDomain incl lim
    let hV := extractDomain (fun i => incl (σ i)) lim
    let V := varyingFamily (fun i => P (σ i)) Q
    let R o := ((varyingFamily P Q) o).restrict (hU o)
    let T o := (V o).restrict (hV o)
    let C₁ := originalRestrictedRowCorrespondence V (varyingReindex C σ) hV lim
    let C₂ := (originalRestrictedRowCorrespondence (varyingFamily P Q) C hU lim).reindex
      (Option.map σ)
    ∀ (a : ∀ o, (T o).times.OrdConnected) (b : ∀ o, (T o).times.Nontrivial)
      (c : RegularPartsCompatible T) (a' : ∀ o : Option ℕ, (R (o.map σ)).times.OrdConnected)
      (b' : ∀ o : Option ℕ, (R (o.map σ)).times.Nontrivial)
      (c' : RegularPartsCompatible (fun o => R (o.map σ))),
      smoothSet C₁ J a b c = smoothSet C₂ J a' b' c' := by
  intro hU hV V R T C₁ C₂ a b c a' b' c'
  apply eq_of_heq
  apply smoothLocus_heq_of_same_rows (P := T) (P' := fun o => R (o.map σ)) C₁ C₂
  · intro o; cases o <;> rfl
  · intro o; cases o <;> rfl
  · rfl
  · rfl
  · intro o; cases o <;> rfl
  · intro o; cases o <;> rfl

end RicciFlow.VolumeDichotomy
