/-
Copyright (c) 2026 The DifferentialGeometry contributors and Bennett Chow.
Authors: The DifferentialGeometry contributors, Bennett Chow (Codex-assisted)

Figure 15.3 of the Ricci Flow Stacks Project. Save beside lakefile.toml in
DifferentialGeometry revision bafefb7ce5ce7e40417641d67e6e95727b7bba1f.
Run: lake lean SimplyConnectedHistory.lean

The counted paired-ball induction adapts PairedBallFinite.lean from that revision.
The upstream notice and Apache License, Version 2.0, are at the end.
-/
import Mathlib.Data.Fintype.BigOperators
import Mathlib.SetTheory.Cardinal.NatCard
import DifferentialGeometry.Topology.ThreeManifold.PairedBallFinite
import DifferentialGeometry.Topology.ThreeManifold.CapComponentDiffeomorph
import DifferentialGeometry.Topology.FundamentalGroup.SimplyConnected
import DifferentialGeometry.Topology.Connected.Sum
import DifferentialGeometry.Topology.ThreeManifold.CutCapCappedPresentationRealization
import DifferentialGeometry.Topology.ThreeManifold.PoincareStandardComponentwise
import DifferentialGeometry.Topology.ThreeManifold.ConnectedSum.FiniteCongruence
import DifferentialGeometry.Topology.ThreeManifold.ConnectedSum.OrientedCongruence
import DifferentialGeometry.Topology.ThreeManifold.CutCapConnectedSumTopology
import DifferentialGeometry.Topology.ThreeManifold.PoincareStandardClassification
import DifferentialGeometry.Topology.ThreeManifold.CutCapPoincareStandard

/-!
# Handle counts under one neck gluing

At a loop the vertex survives and gains one handle. At a merge the two endpoint
vertices become a single vertex carrying the sum of their handle counts.
-/

namespace DifferentialGeometry.Topology.PairedBallGluing

universe u

variable {V : Type u}

/-- Total number of handles over all current components. -/
noncomputable def totalHandles [Finite V] (k : V → ℕ) : ℕ :=
  let _ := Fintype.ofFinite V
  ∑ v, k v

theorem totalHandles_eq_sum [Fintype V] (k : V → ℕ) : totalHandles k = ∑ v, k v := by
  unfold totalHandles
  rw [Subsingleton.elim (Fintype.ofFinite V) ‹Fintype V›]

theorem totalHandles_zero [Finite V] : totalHandles (fun _ : V => 0) = 0 := by
  let _ := Fintype.ofFinite V
  simp [totalHandles_eq_sum]

theorem totalHandles_unique [Finite V] [Subsingleton V] (k : V → ℕ) (w : V) :
    totalHandles k = k w := by
  let _ := Fintype.ofFinite V
  exact (totalHandles_eq_sum k).trans (Fintype.sum_subsingleton k w)

theorem card_loopVertices [Finite V] (a : V) :
    Nat.card (Option {v // v ≠ a}) = Nat.card V := by
  classical
  exact Nat.card_congr (Equiv.optionSubtypeNe a)

theorem card_remove_one [Finite V] (a : V) : Nat.card {v // v ≠ a} + 1 = Nat.card V := by
  rw [← Finite.card_option, card_loopVertices]

/-- Removing two distinct vertices at once or in succession gives the same remaining labels. -/
private def removeTwoEquiv {a b : V} (hab : a ≠ b) :
    {x : {v // v ≠ a} // x ≠ ⟨b, hab.symm⟩} ≃ {v // v ≠ a ∧ v ≠ b} where
  toFun x := ⟨x.1.1, x.1.2, fun h => x.2 (Subtype.ext h)⟩
  invFun x := ⟨⟨x.1, x.2.1⟩, fun h => x.2.2 (congrArg Subtype.val h)⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem card_mergeVertices [Finite V] {a b : V} (hab : a ≠ b) :
    Nat.card (Option {v // v ≠ a ∧ v ≠ b}) + 1 = Nat.card V := by
  classical
  rw [← Nat.card_congr (Equiv.optionCongr (removeTwoEquiv hab)), card_loopVertices,
    card_remove_one]

theorem totalHandles_loop [Finite V] (k : V → ℕ) (a : V) :
    totalHandles (fun w : Option {v // v ≠ a} =>
      match w with
      | none => k a + 1
      | some v => k v.val) = totalHandles k + 1 := by
  classical
  let _ := Fintype.ofFinite V
  rw [totalHandles_eq_sum, totalHandles_eq_sum, Fintype.sum_option,
    Fintype.sum_eq_add_sum_subtype_ne k a]
  simp only
  omega

theorem totalHandles_merge [Finite V] (k : V → ℕ) {a b : V} (hab : a ≠ b) :
    totalHandles (fun w : Option {v // v ≠ a ∧ v ≠ b} =>
      match w with
      | none => k a + k b
      | some v => k v.val) = totalHandles k := by
  classical
  let _ := Fintype.ofFinite V
  rw [totalHandles_eq_sum, totalHandles_eq_sum, Fintype.sum_option,
    Fintype.sum_eq_add_sum_subtype_ne k a,
    Fintype.sum_eq_add_sum_subtype_ne (fun v : {v // v ≠ a} => k v.val) ⟨b, hab.symm⟩]
  have h := (removeTwoEquiv hab).sum_comp (fun v => k v.val)
  dsimp [removeTwoEquiv] at h
  simpa only [Nat.add_assoc] using congrArg (fun n => k a + (k b + n)) h.symm

end DifferentialGeometry.Topology.PairedBallGluing

/-!
# Counting handles in smooth paired-ball reconstruction

This file adapts the geometric induction in the DifferentialGeometry contributors'
`Topology/ThreeManifold/PairedBallFinite.lean`, revision
`bafefb7ce5ce7e40417641d67e6e95727b7bba1f`. That source is distributed under the
Apache License, Version 2.0. Its geometric constructions and private label-transport
lemmas are retained here, with the induction strengthened to conserve the total handle
count. The formula uses the labels of the actual components, including repeated
diffeomorphism types.
-/

noncomputable section
open Set Metric
open scoped Manifold ContDiff

section

namespace DifferentialGeometry.Topology.PairedBallGluing

universe v w t
variable {V : Type v} {E : Type w} {A : Type t}
  (endpoint : E → Bool → V) (s : E)
  (assign : A → V) (L : V → List A)

private def loopLabels : Option {v // v ≠ endpoint s false} → List A
  | none => L (endpoint s false)
  | some v => L v.val

private def mergeLabels : Option {v // v ≠ endpoint s false ∧ v ≠ endpoint s true} → List A
  | none => L (endpoint s false) ++ L (endpoint s true)
  | some v => L v.val

private theorem mem_loopLabels
    (hL : ∀ v a, a ∈ L v ↔ assign a = v)
    (v : Option {v // v ≠ endpoint s false}) (a : A) :
    a ∈ loopLabels endpoint s L v ↔ loopVertex endpoint s (assign a) = v := by
  classical
  cases v with
  | none => simp only [loopLabels, hL, loopVertex]; split_ifs <;> simp_all
  | some v =>
    simp only [loopLabels, hL, loopVertex]
    by_cases h : assign a = endpoint s false
    · simp only [dite_eq_left h]
      constructor
      · intro ha
        exact (v.property (ha.symm.trans h)).elim
      · intro he
        exact (Option.some_ne_none _ he.symm).elim
    · simp only [dite_eq_right h, Option.some.injEq]
      exact ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩

private theorem mem_mergeLabels
    (hL : ∀ v a, a ∈ L v ↔ assign a = v)
    (v : Option {v // v ≠ endpoint s false ∧ v ≠ endpoint s true}) (a : A) :
    a ∈ mergeLabels endpoint s L v ↔ mergeVertex endpoint s (assign a) = v := by
  classical
  cases v with
  | none =>
    simp only [mergeLabels, List.mem_append, hL, mergeVertex]
    split_ifs <;> simp_all
  | some v =>
    simp only [mergeLabels, hL, mergeVertex]
    by_cases h : assign a = endpoint s false
    · simp only [dite_eq_left h]
      constructor
      · intro ha
        exact (v.property.1 (ha.symm.trans h)).elim
      · intro he
        exact (Option.some_ne_none _ he.symm).elim
    · simp only [dite_eq_right h]
      by_cases h' : assign a = endpoint s true
      · simp only [dite_eq_left h']
        constructor
        · intro ha
          exact (v.property.2 (ha.symm.trans h')).elim
        · intro he
          exact (Option.some_ne_none _ he.symm).elim
      · simp only [dite_eq_right h', Option.some.injEq]
        exact ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩

private theorem nodup_loopLabels (hL : ∀ v, (L v).Nodup)
    (v : Option {v // v ≠ endpoint s false}) : (loopLabels endpoint s L v).Nodup := by
  cases v <;> exact hL _

private theorem nodup_mergeLabels (hends : endpoint s false ≠ endpoint s true)
    (hL : ∀ v a, a ∈ L v ↔ assign a = v) (hn : ∀ v, (L v).Nodup)
    (v : Option {v // v ≠ endpoint s false ∧ v ≠ endpoint s true}) :
    (mergeLabels endpoint s L v).Nodup := by
  cases v with
  | some v => exact hn _
  | none =>
    apply (hn _).append (hn _)
    rw [List.disjoint_left]
    intro a ha hb
    exact hends ((hL _ a).mp ha |>.symm.trans ((hL _ a).mp hb))


end DifferentialGeometry.Topology.PairedBallGluing

end

section

namespace DifferentialGeometry.Topology

universe u v

private theorem nonempty_orientedDiffeomorph_connectedSum_append_replicate_succ
    {A : Type v} (original : A → ConnectedClosedOrientedManifold.{u} 3)
    (L : List A) (Z X : ConnectedClosedOrientedManifold.{u} 3) (b : ℕ)
    (hX : Nonempty (ClosedOrientedManifold.OrientedDiffeomorph X.toClosedOrientedManifold
      (finiteConnectedSum (L.map original ++ List.replicate b Z)).toClosedOrientedManifold)) :
    Nonempty (ClosedOrientedManifold.OrientedDiffeomorph
      (connectedSum X Z).toClosedOrientedManifold
      (finiteConnectedSum (L.map original ++ List.replicate (b + 1)
          Z)).toClosedOrientedManifold) := by
  obtain ⟨F⟩ := connectedSumOrientedTransport_holds X
    (finiteConnectedSum (L.map original ++ List.replicate b Z)) Z Z hX
    ⟨ClosedOrientedManifold.OrientedDiffeomorph.refl _⟩
  obtain ⟨G⟩ := finiteConnectedSum_append_orientedDiffeomorph
    (L.map original ++ List.replicate b Z) [Z]
  refine ⟨F.trans ?_⟩
  simpa only [finiteConnectedSum_singleton, List.replicate_succ', List.append_assoc]
    using G.symm

private theorem nonempty_orientedDiffeomorph_smoothConnectedSum_append_replicate
    {A : Type v} (original : A → ConnectedClosedOrientedManifold.{u} 3)
    (L K : List A) (Z X Y : ConnectedClosedOrientedManifold.{u} 3) (b c : ℕ)
    (p : OrientedBallChart X.toClosedOrientedManifold)
    (q : OrientedBallChart Y.toClosedOrientedManifold)
    (hX : Nonempty (ClosedOrientedManifold.OrientedDiffeomorph X.toClosedOrientedManifold
      (finiteConnectedSum (L.map original ++ List.replicate b Z)).toClosedOrientedManifold))
    (hY : Nonempty (ClosedOrientedManifold.OrientedDiffeomorph Y.toClosedOrientedManifold
      (finiteConnectedSum (K.map original ++ List.replicate c Z)).toClosedOrientedManifold)) :
    Nonempty (ClosedOrientedManifold.OrientedDiffeomorph
      (smoothConnectedSum X Y p q
          boundaryAttachment).toConnectedClosedOrientedManifold.toClosedOrientedManifold
      (finiteConnectedSum ((L ++ K).map original ++ List.replicate (b + c)
          Z)).toClosedOrientedManifold) := by
  obtain ⟨F₀⟩ := nonempty_orientedDiffeomorph_smoothConnectedSum_of_charts
    p (orientedBallChart X) q (orientedBallChart Y) boundaryAttachment
  obtain ⟨F₁⟩ := connectedSumOrientedTransport_holds X
    (finiteConnectedSum (L.map original ++ List.replicate b Z)) Y
    (finiteConnectedSum (K.map original ++ List.replicate c Z)) hX hY
  obtain ⟨F₂⟩ := finiteConnectedSum_append_orientedDiffeomorph
    (L.map original ++ List.replicate b Z) (K.map original ++ List.replicate c Z)
  have hperm : List.Perm
      ((L.map original ++ List.replicate b Z) ++ (K.map original ++ List.replicate c Z))
      ((L ++ K).map original ++ List.replicate (b + c) Z) := by
    rw [List.map_append, List.replicate_add, List.append_assoc, List.append_assoc]
    exact List.Perm.append_left (L.map original)
      (List.perm_append_comm_assoc (List.replicate b Z) (K.map original) (List.replicate c Z))
  obtain ⟨F₃⟩ := finiteConnectedSum_perm_orientedDiffeomorph hperm
  exact ⟨((F₀.trans F₁).trans F₂.symm).trans F₃⟩


end DifferentialGeometry.Topology

end

namespace DifferentialGeometry.Topology.PairedBallGluing

universe u v w t
private abbrev E3 := EuclideanSpace ℝ (Fin 3)

private theorem remaining_card_lt {E : Type w} [Finite E] (s : E) :
    Nat.card {e // e ≠ s} < Nat.card E := by
  classical
  let := Fintype.ofFinite E
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  exact Fintype.card_subtype_lt (x := s) (by simp)

/-- Restore the seams successively, carrying the labeled original factors, componentwise
handle counts, and a balance equation for the total number of handles. -/
private theorem exists_counted_smooth_quotient_with_factor_lists {A : Type t}
    (original : A → ConnectedClosedOrientedManifold.{u} 3) :
    ∀ n, ∀ {V : Type v} {E : Type w}, [Finite V] → [Finite E] → Nat.card E = n →
      ∀ (N : V → ConnectedClosedOrientedManifold.{u} 3) (endpoint : E → Bool → V)
      (chart : (e : E) → (b : Bool) →
        OrientedBallChart (N (endpoint e b)).toClosedOrientedManifold)
      (hdisj : Pairwise fun p q =>
        Disjoint (flagMap N endpoint chart p '' closedBall (0 : E3) 2)
          (flagMap N endpoint chart q '' closedBall (0 : E3) 2))
      (C : ∀ v, SmoothBoundaryAtlas (𝓡 3) 3
        {x : (N v).Carrier | (⟨v, x⟩ : Σ v, (N v).Carrier) ∉
          ⋃ p, flagMap N endpoint chart p '' ball (0 : E3) 1})
      (assign : A → V) (L : V → List A) (k : V → ℕ),
      (∀ v a, a ∈ L v ↔ assign a = v) → (∀ v, (L v).Nodup) → (∀ v, L v ≠ []) →
      (∀ v, Nonempty (ClosedOrientedManifold.OrientedDiffeomorph (N v).toClosedOrientedManifold
        (finiteConnectedSum ((L v).map original ++
          List.replicate (k v) (sphereTwoTimesCircleLift.ulift.{0,
              u}))).toClosedOrientedManifold)) →
      ∃ (W : Type v) (hW : Finite W) (M : W → ConnectedClosedOrientedManifold.{u} 3)
        (assign' : A → W) (L' : W → List A) (k' : W → ℕ),
        (∀ w a, a ∈ L' w ↔ assign' a = w) ∧ (∀ w, (L' w).Nodup) ∧ (∀ w, L' w ≠ []) ∧
        (∀ w, Nonempty (ClosedOrientedManifold.OrientedDiffeomorph (M w).toClosedOrientedManifold
          (finiteConnectedSum ((L' w).map original ++
            List.replicate (k' w) (sphereTwoTimesCircleLift.ulift.{0,
                u}))).toClosedOrientedManifold)) ∧
        @totalHandles W hW k' + Nat.card V = totalHandles k + Nat.card E + Nat.card W ∧
        let _ : ∀ v, ChartedSpace (EuclideanHalfSpace 3)
          (PuncturedFactor N endpoint chart v) := fun v => (C v).toChartedSpace
        ∃ Qcharts : ChartedSpace E3
          (Quot (fun x y => ∃ e, seamRel N endpoint chart hdisj e boundaryAttachment x y)),
          let _ := Qcharts
          IsManifold (𝓡 3) ∞
            (Quot (fun x y => ∃ e, seamRel N endpoint chart hdisj e boundaryAttachment x y)) ∧
          IsLocalDiffeomorph (𝓡∂ 3) (𝓡 3) ∞
            (allCoreInclusion N endpoint chart hdisj (fun _ => boundaryAttachment)) ∧
          (∀ e, IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞
            (allSeamChart N endpoint chart hdisj (fun _ => boundaryAttachment) e)) ∧
          Nonempty (Diffeomorph (𝓡 3) (𝓡 3)
            (Quot (fun x y => ∃ e, seamRel N endpoint chart hdisj e boundaryAttachment x y))
            (Σ w, (M w).Carrier) ∞) := by
  classical
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro V E hV hE hcard N endpoint chart hdisj C assign L k hmem hnodup hnonempty hpres
    let := hV
    let := hE
    let _ : ∀ v, ChartedSpace (EuclideanHalfSpace 3)
      (PuncturedFactor N endpoint chart v) := fun v => (C v).toChartedSpace
    cases isEmpty_or_nonempty E with
    | inl he =>
      let := he
      obtain ⟨Qcharts, hm, hc, hs, D, hD⟩ :=
        exists_smooth_quotient_atlas_of_isEmpty N endpoint chart hdisj
          (fun _ => boundaryAttachment) C
      exact ⟨V, hV, N, assign, L, k, hmem, hnodup, hnonempty, hpres,
        by simp, Qcharts, hm, hc, hs, ⟨D⟩⟩
    | inr he =>
      let := he
      let s : E := Classical.choice he
      have hlt : Nat.card {e // e ≠ s} < n := hcard ▸ remaining_card_lt s
      by_cases hloop : endpoint s true = endpoint s false
      · obtain ⟨S, F, b, hb, hd, H, hfirst, hu, hH, J, hJ⟩ :=
          exists_quotient_homeomorph_loop N endpoint chart s hloop hdisj
            (fun _ => boundaryAttachment) rfl
        let N' := loopFactor N endpoint s
        let ep' := fun e t => (loopFlag N endpoint chart s b e t).fst
        let ch' := fun e t => (loopFlag N endpoint chart s b e t).snd
        let assign' := loopVertex endpoint s ∘ assign
        let L' := loopLabels endpoint s L
        let k' := fun w : Option {v // v ≠ endpoint s false} =>
          match w with
          | none => k (endpoint s false) + 1
          | some v => k v.val
        have hmem' : ∀ v a, a ∈ L' v ↔ assign' a = v :=
          mem_loopLabels endpoint s assign L hmem
        have hn' : ∀ v, (L' v).Nodup := nodup_loopLabels endpoint s L hnodup
        have hne' : ∀ v, L' v ≠ [] := by intro v; cases v <;> exact hnonempty _
        have hp' : ∀ v, Nonempty (ClosedOrientedManifold.OrientedDiffeomorph
            (N' v).toClosedOrientedManifold
            (finiteConnectedSum ((L' v).map original ++
              List.replicate (k' v) (sphereTwoTimesCircleLift.ulift.{0,
                  u}))).toClosedOrientedManifold) := by
          intro v
          cases v with
          | some v => exact hpres _
          | none =>
            obtain ⟨G⟩ := nonempty_orientedDiffeomorph_connectedSum_of_orientedDiffeomorph
              (M := N (endpoint s false)) (M' := N (endpoint s false))
              (N := sphereTwoTimesCircleLift) (N' := sphereTwoTimesCircleLift.ulift.{0, u})
              (ClosedOrientedManifold.OrientedDiffeomorph.refl
                (N (endpoint s false)).toClosedOrientedManifold)
              (ClosedOrientedManifold.uliftOrientedDiffeomorph.{0, u}
                sphereTwoTimesCircleLift.toClosedOrientedManifold)
            obtain ⟨K⟩ := nonempty_orientedDiffeomorph_connectedSum_append_replicate_succ
              original (L (endpoint s false)) (sphereTwoTimesCircleLift.ulift.{0, u})
              (N (endpoint s false)) (k (endpoint s false)) (hpres _)
            exact ⟨G.trans K⟩
        choose C' _ using fun v => exists_smoothBoundaryAtlas_puncturedFactor N' ep' ch' hd v
        let _ : ∀ v, ChartedSpace (EuclideanHalfSpace 3)
          (PuncturedFactor N' ep' ch' v) := fun v => (C' v).toChartedSpace
        obtain ⟨W, hW, M, assign'', L'', k'', hmem'', hn'', hne'', hp'', hcount,
          Qcharts', hm', hc', hs', ⟨K⟩⟩ :=
          ih _ hlt (V := Option {v // v ≠ endpoint s false}) (E := {e // e ≠ s}) rfl
            N' ep' ch' hd C' assign' L' k' hmem' hn' hne' hp'
        let _ := Qcharts'
        let _ := hm'
        obtain ⟨A, hmH, hcH, hsH, G, hG⟩ :=
          exists_loop_smooth_atlas_of_factor_representatives N endpoint chart s hloop hdisj
            S F b hb C C' H hfirst hu
        let _ := A
        have hGc : (fun q => G q) = H := funext hG
        have hcoreH : IsLocalDiffeomorph (𝓡∂ 3) (𝓡∂ 3) ∞
            (H ∘ seamCoreInclusion N endpoint chart hdisj s boundaryAttachment) := by
          have hh := DifferentialGeometry.isLocalDiffeomorph_comp G.isLocalDiffeomorph hcH
          simpa only [hGc] using hh
        have hseamH : IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡∂ 3) ∞
            (H ∘ seamChart N endpoint chart hdisj s boundaryAttachment) := by
          have hh := DifferentialGeometry.isLocalDiffeomorph_comp G.isLocalDiffeomorph hsH
          simpa only [hGc] using hh
        have hrad := loop_homeomorph_radialPoint N endpoint chart s hloop hdisj
          S F b hb H hfirst hu hd
        obtain ⟨Qcharts, hm, hc, hs, D, _⟩ :=
          exists_smooth_quotient_step_atlas N endpoint chart hdisj (fun _ => boundaryAttachment) s
            N' ep' ch' hd H J hJ (𝓡 3) hcoreH hseamH hrad hc' hs'
        let _ := Qcharts
        have hweights : totalHandles k' = totalHandles k + 1 := by
          convert totalHandles_loop k (endpoint s false) using 1
          congr 1
          funext w
          cases w <;> rfl
        have hvertices := card_loopVertices (endpoint s false)
        have hedges := card_remove_one s
        have hbalance : @totalHandles W hW k'' + Nat.card V =
            totalHandles k + Nat.card E + Nat.card W := by omega
        exact ⟨W, hW, M, assign'', L'', k'', hmem'', hn'', hne'', hp'', hbalance,
          Qcharts, hm, hc, hs, ⟨D.trans K⟩⟩
      · have hends : endpoint s false ≠ endpoint s true := Ne.symm hloop
        obtain ⟨b, hbL, hbR, hd, H, hfirst, hsecond, hu, hH, J, hJ⟩ :=
          exists_quotient_homeomorph_merge N endpoint chart s hdisj
            (fun _ => boundaryAttachment) hends
        let N' := mergeFactor N endpoint chart s boundaryAttachment
        let ep' := fun e t => (mergeFlag N endpoint chart s boundaryAttachment b e t).fst
        let ch' := fun e t => (mergeFlag N endpoint chart s boundaryAttachment b e t).snd
        let assign' := mergeVertex endpoint s ∘ assign
        let L' := mergeLabels endpoint s L
        let k' := fun w : Option {v // v ≠ endpoint s false ∧ v ≠ endpoint s true} =>
          match w with
          | none => k (endpoint s false) + k (endpoint s true)
          | some v => k v.val
        have hmem' : ∀ v a, a ∈ L' v ↔ assign' a = v :=
          mem_mergeLabels endpoint s assign L hmem
        have hn' : ∀ v, (L' v).Nodup := nodup_mergeLabels endpoint s assign L hends hmem hnodup
        have hne' : ∀ v, L' v ≠ [] := by
          intro v
          cases v with
          | some v => exact hnonempty _
          | none => exact fun h => hnonempty _ (List.append_eq_nil_iff.mp h).1
        have hp' : ∀ v, Nonempty (ClosedOrientedManifold.OrientedDiffeomorph
            (N' v).toClosedOrientedManifold
            (finiteConnectedSum ((L' v).map original ++
              List.replicate (k' v) (sphereTwoTimesCircleLift.ulift.{0,
                  u}))).toClosedOrientedManifold) := by
          intro v
          cases v with
          | some v => exact hpres _
          | none =>
            exact nonempty_orientedDiffeomorph_smoothConnectedSum_append_replicate
              original (L (endpoint s false)) (L (endpoint s true))
                  (sphereTwoTimesCircleLift.ulift.{0, u})
              (N (endpoint s false)) (N (endpoint s true)) (k (endpoint s false))
              (k (endpoint s true)) (chart s false) (chart s true) (hpres _) (hpres _)
        choose C' _ using fun v => exists_smoothBoundaryAtlas_puncturedFactor N' ep' ch' hd v
        let _ : ∀ v, ChartedSpace (EuclideanHalfSpace 3)
          (PuncturedFactor N' ep' ch' v) := fun v => (C' v).toChartedSpace
        obtain ⟨W, hW, M, assign'', L'', k'', hmem'', hn'', hne'', hp'', hcount,
          Qcharts', hm', hc', hs', ⟨K⟩⟩ :=
          ih _ hlt (V := Option {v // v ≠ endpoint s false ∧ v ≠ endpoint s true})
            (E := {e // e ≠ s}) rfl N' ep' ch' hd C' assign' L' k' hmem' hn' hne' hp'
        let _ := Qcharts'
        let _ := hm'
        have hbd := pairwise_disjoint_survivorChart_of_mergeFlag N endpoint chart s
          boundaryAttachment hends b hd
        obtain ⟨A, hmH, hcH, hsH, G, hG⟩ :=
          exists_smooth_distinct_merge_of_factor_representatives N endpoint chart hdisj s
            boundaryAttachment hends b C C' H hfirst hsecond hu hbd hbL hbR
        let _ := A
        have hGc : (fun q => G q) = H := funext hG
        have hcoreH : IsLocalDiffeomorph (𝓡∂ 3) (𝓡∂ 3) ∞
            (H ∘ seamCoreInclusion N endpoint chart hdisj s boundaryAttachment) := by
          have hh := DifferentialGeometry.isLocalDiffeomorph_comp G.isLocalDiffeomorph hcH
          simpa only [hGc] using hh
        have hseamH : IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡∂ 3) ∞
            (H ∘ seamChart N endpoint chart hdisj s boundaryAttachment) := by
          have hh := DifferentialGeometry.isLocalDiffeomorph_comp G.isLocalDiffeomorph hsH
          simpa only [hGc] using hh
        have hrad := merge_homeomorph_radialPoint N endpoint chart hdisj s boundaryAttachment
          hends b H hfirst hsecond hu hbL hbR hd
        obtain ⟨Qcharts, hm, hc, hs, D, _⟩ :=
          exists_smooth_quotient_step_atlas N endpoint chart hdisj (fun _ => boundaryAttachment) s
            N' ep' ch' hd H J hJ (𝓡 3) hcoreH hseamH hrad hc' hs'
        let _ := Qcharts
        have hweights : totalHandles k' = totalHandles k := by
          convert totalHandles_merge k hends using 1
          congr 1
          funext w
          cases w <;> rfl
        have hvertices := card_mergeVertices hends
        have hedges := card_remove_one s
        have hbalance : @totalHandles W hW k'' + Nat.card V =
            totalHandles k + Nat.card E + Nat.card W := by omega
        exact ⟨W, hW, M, assign'', L'', k'', hmem'', hn'', hne'', hp'', hbalance,
          Qcharts, hm, hc, hs, ⟨D.trans K⟩⟩


/-- Restore all paired balls by the smooth quotient construction. The multiplicities
in the connected-sum diffeomorphism satisfy the edge–vertex count. -/
theorem exists_finite_connectedSum_diffeomorph_counted
    {V : Type v} {E : Type w} [Finite V] [Finite E]
    (N : V → ConnectedClosedOrientedManifold.{u} 3)
    (endpoint : E → Bool → V)
    (chart : (e : E) → (b : Bool) →
      OrientedBallChart (N (endpoint e b)).toClosedOrientedManifold)
    (hdisj : Pairwise fun p q =>
      Disjoint (flagMap N endpoint chart p '' closedBall (0 : E3) 2)
        (flagMap N endpoint chart q '' closedBall (0 : E3) 2))
    (C : ∀ v, SmoothBoundaryAtlas (𝓡 3) 3
      {x : (N v).Carrier | (⟨v, x⟩ : Σ v, (N v).Carrier) ∉
        ⋃ p, flagMap N endpoint chart p '' ball (0 : E3) 1}) :
    ∃ (W : Type v) (hW : Finite W) (assign : V → W) (L : W → List V) (k : W → ℕ),
      (∀ w v, v ∈ L w ↔ assign v = w) ∧ (∀ w, (L w).Nodup) ∧ (∀ w, L w ≠ []) ∧
      @totalHandles W hW k + Nat.card V = Nat.card E + Nat.card W ∧
      let _ : ∀ v, ChartedSpace (EuclideanHalfSpace 3)
        (PuncturedFactor N endpoint chart v) := fun v => (C v).toChartedSpace
      ∃ Qcharts : ChartedSpace E3
        (Quot (fun x y => ∃ e, seamRel N endpoint chart hdisj e boundaryAttachment x y)),
        let _ := Qcharts
        IsManifold (𝓡 3) ∞
          (Quot (fun x y => ∃ e, seamRel N endpoint chart hdisj e boundaryAttachment x y)) ∧
        IsLocalDiffeomorph (𝓡∂ 3) (𝓡 3) ∞
          (allCoreInclusion N endpoint chart hdisj (fun _ => boundaryAttachment)) ∧
        (∀ e, IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞
          (allSeamChart N endpoint chart hdisj (fun _ => boundaryAttachment) e)) ∧
        Nonempty (Diffeomorph (𝓡 3) (𝓡 3)
          (Quot (fun x y => ∃ e, seamRel N endpoint chart hdisj e boundaryAttachment x y))
          (Σ w, (finiteConnectedSum ((L w).map N ++
            List.replicate (k w) (sphereTwoTimesCircleLift.ulift.{0, u}))).Carrier) ∞) := by
  classical
  have hpres (v : V) : Nonempty (ClosedOrientedManifold.OrientedDiffeomorph
      (N v).toClosedOrientedManifold
      (finiteConnectedSum (([v] : List V).map N ++
        List.replicate 0 (sphereTwoTimesCircleLift.ulift.{0, u}))).toClosedOrientedManifold) :=
    ⟨ClosedOrientedManifold.OrientedDiffeomorph.refl _⟩
  obtain ⟨W, hW, M, assign, L, k, hm, hn, hne, hp, hcount, Qcharts, hman, hcore, hseam, ⟨H⟩⟩ :=
    exists_counted_smooth_quotient_with_factor_lists N (Nat.card E) rfl N endpoint chart hdisj C id
      (fun v => [v]) (fun _ => 0) (fun _ _ => List.mem_singleton) (fun _ => List.nodup_singleton _)
      (fun _ => List.cons_ne_nil _ _) hpres
  let _ : ∀ v, ChartedSpace (EuclideanHalfSpace 3)
    (PuncturedFactor N endpoint chart v) := fun v => (C v).toChartedSpace
  let _ := Qcharts
  let F := fun w => Classical.choice (hp w)
  exact ⟨W, hW, assign, L, k, hm, hn, hne, by simpa only [totalHandles_zero, zero_add] using hcount,
    Qcharts, hman, hcore, hseam,
    ⟨H.trans (sigmaCongrRightDiffeomorph fun w => (F w).val)⟩⟩

end DifferentialGeometry.Topology.PairedBallGluing

end

/-!
# The exact handle count in connected cut–cap reconstruction

The list of capped pieces enumerates their connected-component labels, so pieces
with the same diffeomorphism type occur with their original multiplicities.
-/

noncomputable section
open Set Metric
open scoped Manifold ContDiff

namespace DifferentialGeometry.Topology

universe u
variable {M Q : ClosedOrientedManifold.{u} 3} (E : SphericalCutCapTransition M Q)

/-- A decomposition of a connected manifold into a disjoint union of nonempty manifolds
has one index. The inclusion of that fiber is a diffeomorphism. -/
private theorem connected_sigma_one_piece [ConnectedSpace M.Carrier] {W : Type u}
    (P : W → ConnectedClosedOrientedManifold.{u} 3)
    (D : M.Carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ (Σ w, (P w).Carrier)) :
    ∃ w : W, (∀ v, v = w) ∧ Nonempty (M.Carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ (P w).Carrier) := by
  classical
  let x := Classical.choice (inferInstance : Nonempty M.Carrier)
  let w := (D x).1
  have : PreconnectedSpace (Σ v, (P v).Carrier) :=
    D.toHomeomorph.surjective.denseRange.preconnectedSpace D.toHomeomorph.continuous
  have hloc : IsLocallyConstant (Sigma.fst : (Σ v, (P v).Carrier) → W) :=
    fun S => isOpen_sigma_fst_preimage S
  have hall (v : W) : v = w :=
    hloc.apply_eq_of_preconnectedSpace
      ⟨v, Classical.choice (inferInstance : Nonempty (P v).Carrier)⟩ (D x)
  have hbij : Function.Bijective (Sigma.mk (β := fun v => (P v).Carrier) w) := by
    refine ⟨sigma_mk_injective, ?_⟩
    rintro ⟨v, y⟩
    cases hall v
    exact ⟨y, rfl⟩
  let incl := (isLocalDiffeomorph_sigmaMk (I := 𝓡 3) (M := fun v => (P v).Carrier)
    (n := ∞) w).diffeomorphOfBijective hbij
  exact ⟨w, hall, ⟨D.trans incl.symm⟩⟩

/-- Restoring all the necks of a connected oriented cut–cap transition reconstructs the
original manifold as the connected sum of its labeled capped pieces and e + 1 − v
additional copies of S² × S¹, where e counts necks and v counts those pieces. -/
theorem SphericalCutCapTransition.exists_diffeomorph_finiteConnectedSum_capComponents_exactCount
    [ConnectedSpace M.Carrier] :
    ∃ L : List (ConnectedComponents E.capped.Carrier), L.Nodup ∧ (∀ K, K ∈ L) ∧
      Nonempty (M.Carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯
        (finiteConnectedSum (L.map E.capped.component ++
          List.replicate
            (Nat.card E.tubes.Index + 1 - Nat.card (ConnectedComponents E.capped.Carrier))
            (sphereTwoTimesCircleLift.ulift.{0, u}))).Carrier) := by
  classical
  let N := E.capped.component
  let marks := fun a side => E.capComponentBallChart (a, side)
  let disjointMarks := E.pairwise_disjoint_capComponentBallChart_image
  let := E.capped.finite_components
  choose atlas _ using fun v =>
    PairedBallGluing.exists_smoothBoundaryAtlas_puncturedFactor
      N E.cutCapVertex marks disjointMarks v
  obtain ⟨W, hW, assign, lists, k, hlabels, hnodup, _, hcount,
      quotientCharts, _, hcore, hseam, ⟨D⟩⟩ :=
    PairedBallGluing.exists_finite_connectedSum_diffeomorph_counted
      N E.cutCapVertex marks disjointMarks atlas
  -- Identify the glued quotient with the given pre-surgery manifold.
  let _ := quotientCharts
  obtain ⟨uncut⟩ := E.exists_pairedBallQuotient_diffeomorph atlas quotientCharts hcore
    (fun a z => hseam a ⟨(z, 0), Set.mem_univ _, by norm_num [SelfAttachment.directSeamDomain]⟩)
  let P := fun w => finiteConnectedSum ((lists w).map N ++
    List.replicate (k w) (sphereTwoTimesCircleLift.ulift.{0, u}))
  obtain ⟨w, hall, hwDiff⟩ := connected_sigma_one_piece P (uncut.symm.trans D)
  -- Connectedness puts the entire conserved handle count in this one piece.
  have : Nonempty W := ⟨w⟩
  have : Subsingleton W := ⟨fun i j => (hall i).trans (hall j).symm⟩
  have hcount' : k w + Nat.card (ConnectedComponents E.capped.Carrier) =
      Nat.card E.tubes.Index + 1 := by
    simpa only [PairedBallGluing.totalHandles_unique k w, Nat.card_unique] using hcount
  have hk : k w = Nat.card E.tubes.Index + 1 - Nat.card (ConnectedComponents E.capped.Carrier) := by
    omega
  refine ⟨lists w, hnodup w, fun v => (hlabels w v).mpr (hall _), ?_⟩
  rw [← hk]
  exact hwDiff

end DifferentialGeometry.Topology

end

/-!
# The two necks of Figure 15.4

The target of the first surgery is the source of the second. The empty final
slice has no components, but the last discard still has the two labels C and D.
-/

noncomputable section
open scoped Manifold ContDiff

namespace DifferentialGeometry.Topology.SphericalCutCapTransition

universe u

variable {M Q : ClosedOrientedManifold.{u} 3}

private def outputLabelEquiv (E : SphericalCutCapTransition M Q) :
    ConnectedComponents E.capped.Carrier ≃
      ConnectedComponents Q.Carrier ⊕ ConnectedComponents E.discarded.Carrier :=
  Equiv.trans
    { toFun := E.presentation.continuous.connectedComponentsMap
      invFun := E.presentation.symm.continuous.connectedComponentsMap
      left_inv := by
        intro k
        obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe k
        simp only [Continuous.connectedComponentsMap_mk, E.presentation.symm_apply_apply]
      right_inv := by
        intro k
        obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe k
        simp only [Continuous.connectedComponentsMap_mk, E.presentation.apply_symm_apply] }
    ConnectedComponents.sumEquiv

private abbrev outputPiece (E : SphericalCutCapTransition M Q) :=
  Sum.elim Q.component E.discarded.component

/-- The cut-cap presentation identifies a capped component with its retained
or discarded copy, preserving the orientation used for connected sum. -/
private theorem cappedPiece_eq_outputPiece (E : SphericalCutCapTransition M Q)
    (k : ConnectedComponents Q.Carrier ⊕ ConnectedComponents E.discarded.Carrier) :
    Nonempty (ClosedOrientedManifold.OrientedDiffeomorph
      (E.capped.component ((outputLabelEquiv E).symm k)).toClosedOrientedManifold
      (outputPiece E k).toClosedOrientedManifold) := by
  let e : ClosedOrientedManifold.OrientedDiffeomorph E.capped
      (ClosedOrientedManifold.sum Q E.discarded) :=
    ⟨E.presentation, E.presentation_preservesOrientation⟩
  rcases k with k | k
  · obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe k
    let k := ConnectedComponents.mk (E.presentation.symm (Sum.inl x))
    change Nonempty (ClosedOrientedManifold.OrientedDiffeomorph
      (E.capped.component k).toClosedOrientedManifold _)
    have h : e.val.continuous.connectedComponentsMap k = ConnectedComponents.mk (Sum.inl x) := by
      change ConnectedComponents.mk (E.presentation (E.presentation.symm (Sum.inl x))) = _
      rw [E.presentation.apply_symm_apply]
      rfl
    refine ⟨(e.component k).trans ?_⟩
    rw [h]
    exact ClosedOrientedManifold.sumComponentInlOrientedDiffeomorph x
  · obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe k
    let k := ConnectedComponents.mk (E.presentation.symm (Sum.inr x))
    change Nonempty (ClosedOrientedManifold.OrientedDiffeomorph
      (E.capped.component k).toClosedOrientedManifold _)
    have h : e.val.continuous.connectedComponentsMap k = ConnectedComponents.mk (Sum.inr x) := by
      change ConnectedComponents.mk (E.presentation (E.presentation.symm (Sum.inr x))) = _
      rw [E.presentation.apply_symm_apply]
      rfl
    refine ⟨(e.component k).trans ?_⟩
    rw [h]
    exact ClosedOrientedManifold.sumComponentInrOrientedDiffeomorph x

/-- Reverse one separating cut. The two output labels remember on which
side of the retained/discarded partition each capped piece lies. -/
private theorem restore_one_neck [ConnectedSpace M.Carrier]
    (E : SphericalCutCapTransition M Q) (oneNeck : Nat.card E.tubes.Index = 1)
    (outputs : Bool ≃ ConnectedComponents Q.Carrier ⊕ ConnectedComponents E.discarded.Carrier) :
    Nonempty (M.Carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯
      (connectedSum (outputPiece E (outputs false)) (outputPiece E (outputs true))).Carrier) := by
  let labels := outputs.trans (outputLabelEquiv E).symm
  obtain ⟨xs, nodup, complete, ⟨rebuild⟩⟩ :=
    E.exists_diffeomorph_finiteConnectedSum_capComponents_exactCount
  have twoPieces : Nat.card (ConnectedComponents E.capped.Carrier) = 2 :=
    (Nat.card_congr labels.symm).trans (by simp [Nat.card_eq_fintype_card])
  have ordered : xs.Perm [labels false, labels true] := by
    apply (List.perm_ext_iff_of_nodup nodup (by simp)).mpr
    intro k
    obtain ⟨b, rfl⟩ := labels.surjective k
    cases b <;> simp [complete]
  obtain ⟨reorder⟩ := finiteConnectedSum_perm_orientedDiffeomorph (ordered.map E.capped.component)
  obtain ⟨left⟩ := cappedPiece_eq_outputPiece E (outputs false)
  obtain ⟨right⟩ := cappedPiece_eq_outputPiece E (outputs true)
  obtain ⟨identify⟩ := nonempty_orientedDiffeomorph_connectedSum_of_orientedDiffeomorph left right
  have h : Nat.card E.tubes.Index + 1 - Nat.card (ConnectedComponents E.capped.Carrier) = 0 := by
    rw [oneNeck, twoPieces]
  have dropHandles : xs.map E.capped.component ++ List.replicate
      (Nat.card E.tubes.Index + 1 - Nat.card (ConnectedComponents E.capped.Carrier))
      (sphereTwoTimesCircleLift.ulift.{0,u}) = xs.map E.capped.component := by
    rw [h, List.replicate_zero, List.append_nil]
  let rebuilt := (congrArg (fun ps => Nonempty
    (M.Carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ (finiteConnectedSum ps).Carrier)) dropHandles).mp ⟨rebuild⟩
  exact ⟨(rebuilt.some.trans reorder.val).trans identify.val⟩

private abbrev connectedDiscard (E : SphericalCutCapTransition M Q)
    [ConnectedSpace E.discarded.Carrier] : ConnectedClosedOrientedManifold.{u} 3 :=
  { toClosedOrientedManifold := E.discarded, connected := inferInstance }

/-- One connected component A is discarded and the component B is retained. -/
private theorem restore_first_neck
    {M B : ConnectedClosedOrientedManifold.{u} 3}
    (first : SphericalCutCapTransition M.toClosedOrientedManifold B.toClosedOrientedManifold)
    [ConnectedSpace first.discarded.Carrier] (oneFirst : Nat.card first.tubes.Index = 1) :
    Nonempty (M.Carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯
      (connectedSum (connectedDiscard first) B).Carrier) := by
  classical
  let A : ConnectedClosedOrientedManifold 3 := (connectedDiscard first)
  let a := ConnectedComponents.mk (chosenPoint A)
  let b := ConnectedComponents.mk (chosenPoint B)
  let : Unique (ConnectedComponents first.discarded.Carrier) :=
    ⟨⟨a⟩, fun _ => Subsingleton.elim _ _⟩
  let : Unique (ConnectedComponents B.Carrier) := ⟨⟨b⟩, fun _ => Subsingleton.elim _ _⟩
  let outputs := (Equiv.boolEquivPUnitSumPUnit.{0,0}.trans
    (Equiv.sumCongr (Equiv.ofUnique PUnit (ConnectedComponents first.discarded.Carrier))
      (Equiv.ofUnique PUnit (ConnectedComponents B.Carrier)))).trans (Equiv.sumComm _ _)
  obtain ⟨uncut⟩ := restore_one_neck first oneFirst outputs
  obtain ⟨whole⟩ := nonempty_orientedDiffeomorph_connectedSum_of_orientedDiffeomorph
    (M' := A) (first.discarded.componentOrientedDiffeomorph a)
    (B.toClosedOrientedManifold.componentOrientedDiffeomorph b)
  exact ⟨uncut.trans whole.val⟩

/-- Both components C and D are discarded at the terminal cut. -/
private theorem restore_last_neck
    {B : ConnectedClosedOrientedManifold.{u} 3} {Z : ClosedOrientedManifold.{u} 3}
    (second : SphericalCutCapTransition B.toClosedOrientedManifold Z) [IsEmpty Z.Carrier]
    (oneSecond : Nat.card second.tubes.Index = 1)
    (last : Bool ≃ ConnectedComponents second.discarded.Carrier) :
    Nonempty (B.Carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ (connectedSum
      (second.discarded.component (last false))
      (second.discarded.component (last true))).Carrier) := by
  let : IsEmpty (ConnectedComponents Z.Carrier) := ConnectedComponents.isEmpty_iff_isEmpty.mpr
    (inferInstance : IsEmpty Z.Carrier)
  exact restore_one_neck second oneSecond
    (last.trans (Equiv.emptySum (ConnectedComponents Z.Carrier) _).symm)

/-- The two surgeries are composable, with connected retained component B at the
first cut and no retained component at the second. The two outputs of the last
cut are the actual discarded components C (false) and D (true). Reversing
neck 2 recovers B from D, then reversing neck 1 recovers M from the same D. -/
theorem recover_two_neck_survivor
    {M B : ConnectedClosedOrientedManifold.{u} 3} {Z : ClosedOrientedManifold.{u} 3}
    (first : SphericalCutCapTransition M.toClosedOrientedManifold B.toClosedOrientedManifold)
    (second : SphericalCutCapTransition B.toClosedOrientedManifold Z) [IsEmpty Z.Carrier]
    (oneFirst : Nat.card first.tubes.Index = 1) (oneSecond : Nat.card second.tubes.Index = 1)
    (last : Bool ≃ ConnectedComponents second.discarded.Carrier)
    (sphereA : ClosedOrientedManifold.OrientedDiffeomorph first.discarded
      standardThreeSphereLift.{u}.toClosedOrientedManifold)
    (sphereC : ClosedOrientedManifold.OrientedDiffeomorph
      (second.discarded.component (last false)).toClosedOrientedManifold
      standardThreeSphereLift.{u}.toClosedOrientedManifold) :
    Nonempty (B.Carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ (second.discarded.component (last true)).Carrier) ∧
    Nonempty (M.Carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ (second.discarded.component (last true)).Carrier) := by
  let D := second.discarded.component (last true)
  -- Reverse neck 2 to recover B as C # D, then absorb C ≃ S³.
  obtain ⟨uncut2⟩ := restore_last_neck second oneSecond last
  obtain ⟨replaceC⟩ := nonempty_orientedDiffeomorph_connectedSum_of_orientedDiffeomorph
    sphereC (ClosedOrientedManifold.OrientedDiffeomorph.refl D.toClosedOrientedManifold)
  obtain ⟨fill2⟩ := connectedSum_sphere_left D
  let fromB := (uncut2.trans replaceC.val).trans fill2.val
  -- Reverse neck 1 to recover M as A # B, then absorb A ≃ S³.
  let : ConnectedSpace first.discarded.Carrier :=
    sphereA.val.toHomeomorph.connectedSpace_iff.mpr inferInstance
  obtain ⟨uncut1⟩ := restore_first_neck first oneFirst
  obtain ⟨replaceA⟩ := nonempty_orientedDiffeomorph_connectedSum_of_orientedDiffeomorph
    (M := (connectedDiscard first)) sphereA
    (ClosedOrientedManifold.OrientedDiffeomorph.refl B.toClosedOrientedManifold)
  obtain ⟨fill1⟩ := connectedSum_sphere_left B
  exact ⟨⟨fromB⟩, ⟨((uncut1.trans replaceA.val).trans fill1.val).trans fromB⟩⟩

end DifferentialGeometry.Topology.SphericalCutCapTransition

end

-- Begin Figure 15.3 proofs

/-!
# Figure 15.3: reading the same two surgeries in both directions

The first cut discards A and retains B. The second cut is on that very B,
discards C and D, and leaves the empty slice. Simple connectivity propagates
along the two cuts. Discard control then identifies the three missing pieces,
and restoring the two necks gives smooth identifications for B and M as well.
-/

open scoped Manifold ContDiff

namespace DifferentialGeometry.Topology.SphericalCutCapTransition

universe u

/-- Simple connectivity passes from the source components to a particular
discard. Its standard presentation identifies it as an oriented three-sphere. -/
private theorem recognize_discard {X Y : ClosedOrientedManifold.{u} 3}
    (cut : SphericalCutCapTransition X Y) (control : cut.poincareControlled)
    (source : ∀ k : ConnectedComponents X.Carrier, SimplyConnectedSpace (X.component k).Carrier)
    (j : ConnectedComponents cut.discarded.Carrier) :
    Nonempty (ClosedOrientedManifold.OrientedDiffeomorph
      (cut.discarded.component j).toClosedOrientedManifold
      standardThreeSphereLift.{u}.toClosedOrientedManifold) := by
  let : SimplyConnectedSpace (cut.discarded.component j).Carrier :=
    cut.simplyConnectedSpace_discardedComponent_of_componentwise source j
  exact nonempty_orientedDiffeomorph_standardThreeSphere_of_diffeomorph _
    (exists_diffeomorph_standardThreeSphere_of_isPoincareStandard (control j))

/-- For the two surgeries of Figure 15.3, identify the discarded pieces A, C and D
as spheres, then follow the same cuts backward to identify B and the initial M. -/
theorem recover_simply_connected_two_necks
    {M B : ConnectedClosedOrientedManifold.{u} 3} {Z : ClosedOrientedManifold.{u} 3}
    (first : SphericalCutCapTransition M.toClosedOrientedManifold B.toClosedOrientedManifold)
    (second : SphericalCutCapTransition B.toClosedOrientedManifold Z) [IsEmpty Z.Carrier]
    [ConnectedSpace first.discarded.Carrier] [SimplyConnectedSpace M.Carrier]
    (oneFirst : Nat.card first.tubes.Index = 1) (oneSecond : Nat.card second.tubes.Index = 1)
    (last : Bool ≃ ConnectedComponents second.discarded.Carrier)
    (controlFirst : first.poincareControlled) (controlSecond : second.poincareControlled) :
    Nonempty (first.discarded.Carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ standardThreeSphereLift.{u}.Carrier) ∧
      Nonempty ((second.discarded.component (last false)).Carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯
        standardThreeSphereLift.{u}.Carrier) ∧
      Nonempty ((second.discarded.component (last true)).Carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯
        standardThreeSphereLift.{u}.Carrier) ∧
      Nonempty (B.Carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ standardThreeSphereLift.{u}.Carrier) ∧
      Nonempty (M.Carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ standardThreeSphereLift.{u}.Carrier) := by
  -- Read down. B is retained at the first cut, so the second cut inherits simple connectivity.
  have sourceM (k : ConnectedComponents M.Carrier) :
      SimplyConnectedSpace (M.toClosedOrientedManifold.component k).Carrier := by
    let inclusion := M.toClosedOrientedManifold.componentInclusionDiffeomorph k
    exact inclusion.toHomeomorph.toHomotopyEquiv.simplyConnectedSpace_iff.mpr inferInstance
  have sourceB := first.simplyConnectedSpace_retainedComponent_of_componentwise sourceM
  let a := ConnectedComponents.mk
    (Classical.choice (inferInstance : Nonempty first.discarded.Carrier))
  obtain ⟨pieceA⟩ := recognize_discard first controlFirst sourceM a
  let sphereA := (first.discarded.componentOrientedDiffeomorph a).symm.trans pieceA
  obtain ⟨sphereC⟩ := recognize_discard second controlSecond sourceB (last false)
  obtain ⟨sphereD⟩ := recognize_discard second controlSecond sourceB (last true)
  -- Read up. Restoring C # D recovers B from D; restoring A # B recovers M from D.
  obtain ⟨⟨fromB⟩, ⟨fromM⟩⟩ :=
    recover_two_neck_survivor first second oneFirst oneSecond last sphereA sphereC
  exact ⟨⟨sphereA.val⟩, ⟨sphereC.val⟩, ⟨sphereD.val⟩,
    ⟨fromB.trans sphereD.val⟩, ⟨fromM.trans sphereD.val⟩⟩

end DifferentialGeometry.Topology.SphericalCutCapTransition

/-!
# Reading a simply connected surgery history back to the three-sphere

Simple connectivity passes forward to the surviving components. Starting at the
empty terminal slice, reconstruction gives a standard connected-sum presentation
for each of those same components. Together these facts identify each one as a
three-sphere, including the initial manifold.
-/

open scoped Manifold ContDiff

namespace DifferentialGeometry.Topology.FiniteCutCapTrace

universe u

/-- Every component at every stage of a controlled extinct trace is a sphere
if all initial components are simply connected. -/
theorem stage_diffeomorph_standardThreeSphere_of_extinct
    (T : FiniteCutCapTrace.{u}) (control : T.poincareControlled) (extinction : T.extinct)
    (initial : ∀ K : ConnectedComponents (T.stage 0).Carrier,
      SimplyConnectedSpace ((T.stage 0).component K).Carrier)
    (i : Fin (T.eventCount + 1)) (C : ConnectedComponents (T.stage i).Carrier) :
    Nonempty (((T.stage i).component C).Carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯
      standardThreeSphereLift.{u}.Carrier) := by
  -- Read forward from time zero to the chosen component.
  let := T.componentwise_simplyConnectedSpace initial i C
  -- Read backward from the empty slice to the same component.
  have presentation := T.componentwise_isPoincareStandard_of_poincareControlled_extinct
    control extinction i C
  exact exists_diffeomorph_standardThreeSphere_of_isPoincareStandard presentation

/-- A controlled finite trace ending in the empty slice reconstructs the
specified simply connected initial manifold as a smooth three-sphere. -/
theorem diffeomorph_standardThreeSphere_of_simplyConnected
    (T : FiniteCutCapTrace.{u}) (control : T.poincareControlled) (extinction : T.extinct)
    (M : ClosedOrientedManifold.{u} 3) [SimplyConnectedSpace M.Carrier]
    (initial : T.InitialIdentification M) :
    Nonempty (M.Carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ standardThreeSphereLift.{u}.Carrier) := by
  let : SimplyConnectedSpace (T.stage 0).Carrier :=
    initial.val.toHomeomorph.toHomotopyEquiv.simplyConnectedSpace_iff.mp inferInstance
  have h0 (K : ConnectedComponents (T.stage 0).Carrier) :
      SimplyConnectedSpace ((T.stage 0).component K).Carrier := by
    let inclusion := (T.stage 0).componentInclusionDiffeomorph K
    exact inclusion.toHomeomorph.toHomotopyEquiv.simplyConnectedSpace_iff.mpr inferInstance
  let p : M.Carrier := Classical.choice inferInstance
  let C := ConnectedComponents.mk (initial.val p)
  obtain ⟨sphere⟩ := T.stage_diffeomorph_standardThreeSphere_of_extinct control extinction h0 0 C
  exact ⟨(initial.val.trans ((T.stage 0).componentInclusionDiffeomorph C).symm).trans sphere⟩

end DifferentialGeometry.Topology.FiniteCutCapTrace

-- End Figure 15.3 proofs

/-
DifferentialGeometry
Copyright 2026 The DifferentialGeometry contributors

The files under DifferentialGeometry/External/Schoenflies derive from
https://github.com/alonamaloh/schoenflies-lean
Copyright (c) 2026 Álvaro Begué. All rights reserved.
Released under the Apache License 2.0.
See that directory's LICENSE, the project notes and provenance records.

The selected source under DifferentialGeometry/External/TauCeti derives from
https://github.com/TauCetiProject/TauCeti
revision 3358033ba2fd35f321356dceaf2372a0fd6c0bfd.
Copyright (c) 2026 Joseph Tooby-Smith and The Tau Ceti contributors.
Authors include Joseph Tooby-Smith, Codex and The Tau Ceti contributors,
as recorded in the preserved original source headers.
Released under the Apache License 2.0.
See that directory's LICENSE, SOURCE_MAP.json and the project notes.
Native Sard, Morse, embedding and extension modules consume this external API.

The source under DifferentialGeometry/External/CanonicalTopology is restored
from the canonical-topology/Poincare project by Ayush Khaitan and its
contributors. See its pinned source archives, SOURCE_MAP.json, LICENSE
and the project notes for exact revisions and declaration-level adaptations.
The derivative homotopy includes adapted source from plby/HopfProblem,
Solution.lean at 9ac8a456b526527837d7082ff775213ca8bc9809, lines 62156–62228,
under Apache-2.0; the nested attribution and license are preserved.

The source under DifferentialGeometry/External/ClassificationOfSurfaces
derives from https://github.com/mccorvie/classification-of-surfaces.
It includes work by the ClassificationOfSurfaces contributors, Steven Sivek
and Kai Lam, as recorded in the original source and nested provenance.
Released under the Apache License 2.0. See its LICENSE and the project notes.

                                 Apache License
                           Version 2.0, January 2004
                        http://www.apache.org/licenses/

   TERMS AND CONDITIONS FOR USE, REPRODUCTION, AND DISTRIBUTION

   1. Definitions.

      "License" shall mean the terms and conditions for use, reproduction,
      and distribution as defined by Sections 1 through 9 of this document.

      "Licensor" shall mean the copyright owner or entity authorized by
      the copyright owner that is granting the License.

      "Legal Entity" shall mean the union of the acting entity and all
      other entities that control, are controlled by, or are under common
      control with that entity. For the purposes of this definition,
      "control" means (i) the power, direct or indirect, to cause the
      direction or management of such entity, whether by contract or
      otherwise, or (ii) ownership of fifty percent (50%) or more of the
      outstanding shares, or (iii) beneficial ownership of such entity.

      "You" (or "Your") shall mean an individual or Legal Entity
      exercising permissions granted by this License.

      "Source" form shall mean the preferred form for making modifications,
      including but not limited to software source code, documentation
      source, and configuration files.

      "Object" form shall mean any form resulting from mechanical
      transformation or translation of a Source form, including but
      not limited to compiled object code, generated documentation,
      and conversions to other media types.

      "Work" shall mean the work of authorship, whether in Source or
      Object form, made available under the License, as indicated by a
      copyright notice that is included in or attached to the work
      (an example is provided in the Appendix below).

      "Derivative Works" shall mean any work, whether in Source or Object
      form, that is based on (or derived from) the Work and for which the
      editorial revisions, annotations, elaborations, or other modifications
      represent, as a whole, an original work of authorship. For the purposes
      of this License, Derivative Works shall not include works that remain
      separable from, or merely link (or bind by name) to the interfaces of,
      the Work and Derivative Works thereof.

      "Contribution" shall mean any work of authorship, including
      the original version of the Work and any modifications or additions
      to that Work or Derivative Works thereof, that is intentionally
      submitted to Licensor for inclusion in the Work by the copyright owner
      or by an individual or Legal Entity authorized to submit on behalf of
      the copyright owner. For the purposes of this definition, "submitted"
      means any form of electronic, verbal, or written communication sent
      to the Licensor or its representatives, including but not limited to
      communication on electronic mailing lists, source code control systems,
      and issue tracking systems that are managed by, or on behalf of, the
      Licensor for the purpose of discussing and improving the Work, but
      excluding communication that is conspicuously marked or otherwise
      designated in writing by the copyright owner as "Not a Contribution."

      "Contributor" shall mean Licensor and any individual or Legal Entity
      on behalf of whom a Contribution has been received by Licensor and
      subsequently incorporated within the Work.

   2. Grant of Copyright License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      copyright license to reproduce, prepare Derivative Works of,
      publicly display, publicly perform, sublicense, and distribute the
      Work and such Derivative Works in Source or Object form.

   3. Grant of Patent License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      (except as stated in this section) patent license to make, have made,
      use, offer to sell, sell, import, and otherwise transfer the Work,
      where such license applies only to those patent claims licensable
      by such Contributor that are necessarily infringed by their
      Contribution(s) alone or by combination of their Contribution(s)
      with the Work to which such Contribution(s) was submitted. If You
      institute patent litigation against any entity (including a
      cross-claim or counterclaim in a lawsuit) alleging that the Work
      or a Contribution incorporated within the Work constitutes direct
      or contributory patent infringement, then any patent licenses
      granted to You under this License for that Work shall terminate
      as of the date such litigation is filed.

   4. Redistribution. You may reproduce and distribute copies of the
      Work or Derivative Works thereof in any medium, with or without
      modifications, and in Source or Object form, provided that You
      meet the following conditions:

      (a) You must give any other recipients of the Work or
          Derivative Works a copy of this License; and

      (b) You must cause any modified files to carry prominent notices
          stating that You changed the files; and

      (c) You must retain, in the Source form of any Derivative Works
          that You distribute, all copyright, patent, trademark, and
          attribution notices from the Source form of the Work,
          excluding those notices that do not pertain to any part of
          the Derivative Works; and

      (d) If the Work includes a "NOTICE" text file as part of its
          distribution, then any Derivative Works that You distribute must
          include a readable copy of the attribution notices contained
          within such NOTICE file, excluding those notices that do not
          pertain to any part of the Derivative Works, in at least one
          of the following places: within a NOTICE text file distributed
          as part of the Derivative Works; within the Source form or
          documentation, if provided along with the Derivative Works; or,
          within a display generated by the Derivative Works, if and
          wherever such third-party notices normally appear. The contents
          of the NOTICE file are for informational purposes only and
          do not modify the License. You may add Your own attribution
          notices within Derivative Works that You distribute, alongside
          or as an addendum to the NOTICE text from the Work, provided
          that such additional attribution notices cannot be construed
          as modifying the License.

      You may add Your own copyright statement to Your modifications and
      may provide additional or different license terms and conditions
      for use, reproduction, or distribution of Your modifications, or
      for any such Derivative Works as a whole, provided Your use,
      reproduction, and distribution of the Work otherwise complies with
      the conditions stated in this License.

   5. Submission of Contributions. Unless You explicitly state otherwise,
      any Contribution intentionally submitted for inclusion in the Work
      by You to the Licensor shall be under the terms and conditions of
      this License, without any additional terms or conditions.
      Notwithstanding the above, nothing herein shall supersede or modify
      the terms of any separate license agreement you may have executed
      with Licensor regarding such Contributions.

   6. Trademarks. This License does not grant permission to use the trade
      names, trademarks, service marks, or product names of the Licensor,
      except as required for reasonable and customary use in describing the
      origin of the Work and reproducing the content of the NOTICE file.

   7. Disclaimer of Warranty. Unless required by applicable law or
      agreed to in writing, Licensor provides the Work (and each
      Contributor provides its Contributions) on an "AS IS" BASIS,
      WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or
      implied, including, without limitation, any warranties or conditions
      of TITLE, NON-INFRINGEMENT, MERCHANTABILITY, or FITNESS FOR A
      PARTICULAR PURPOSE. You are solely responsible for determining the
      appropriateness of using or redistributing the Work and assume any
      risks associated with Your exercise of permissions under this License.

   8. Limitation of Liability. In no event and under no legal theory,
      whether in tort (including negligence), contract, or otherwise,
      unless required by applicable law (such as deliberate and grossly
      negligent acts) or agreed to in writing, shall any Contributor be
      liable to You for damages, including any direct, indirect, special,
      incidental, or consequential damages of any character arising as a
      result of this License or out of the use or inability to use the
      Work (including but not limited to damages for loss of goodwill,
      work stoppage, computer failure or malfunction, or any and all
      other commercial damages or losses), even if such Contributor
      has been advised of the possibility of such damages.

   9. Accepting Warranty or Additional Liability. While redistributing
      the Work or Derivative Works thereof, You may choose to offer,
      and charge a fee for, acceptance of support, warranty, indemnity,
      or other liability obligations and/or rights consistent with this
      License. However, in accepting such obligations, You may act only
      on Your own behalf and on Your sole responsibility, not on behalf
      of any other Contributor, and only if You agree to indemnify,
      defend, and hold each Contributor harmless for any liability
      incurred by, or claims asserted against, such Contributor by reason
      of your accepting any such warranty or additional liability.

   END OF TERMS AND CONDITIONS

   APPENDIX: How to apply the Apache License to your work.

      To apply the Apache License to your work, attach the following
      boilerplate notice, with the fields enclosed by brackets "[]"
      replaced with your own identifying information. (Don't include
      the brackets!)  The text should be enclosed in the appropriate
      comment syntax for the file format. We also recommend that a
      file or class name and description of purpose be included on the
      same "printed page" as the copyright notice for easier
      identification within third-party archives.

   Copyright [yyyy] [name of copyright owner]

   Licensed under the Apache License, Version 2.0 (the "License");
   you may not use this file except in compliance with the License.
   You may obtain a copy of the License at

       http://www.apache.org/licenses/LICENSE-2.0

   Unless required by applicable law or agreed to in writing, software
   distributed under the License is distributed on an "AS IS" BASIS,
   WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
   See the License for the specific language governing permissions and
   limitations under the License.
-/
