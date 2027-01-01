/-
Copyright (c) 2026 The DifferentialGeometry contributors and Bennett Chow.
Authors: The DifferentialGeometry contributors, Bennett Chow (Codex-assisted)

Figure 15.4 of the Ricci Flow Stacks Project. Save this file beside lakefile.toml
in DifferentialGeometry revision bafefb7ce5ce7e40417641d67e6e95727b7bba1f.
Run: lake lean SphericalSummandRecovery.lean

The counted paired-ball induction adapts PairedBallFinite.lean from that revision.
The upstream notice and Apache License, Version 2.0, are at the end.
-/
import Mathlib.Data.Fintype.BigOperators
import Mathlib.SetTheory.Cardinal.NatCard
import DifferentialGeometry.Topology.ThreeManifold.PairedBallFinite
import DifferentialGeometry.Topology.ThreeManifold.CapComponentDiffeomorph
import DifferentialGeometry.Topology.Algebra.Group.FreeProduct.FiniteCoprodSupport
import DifferentialGeometry.Topology.VanKampen.FiniteConnectedSumFreeProduct
import DifferentialGeometry.Topology.FundamentalGroup.HomotopyEquiv
import DifferentialGeometry.Topology.ThreeManifold.PoincareStandardDiscardedModels
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import DifferentialGeometry.Topology.ThreeManifold.PoincareStandardOriented
import DifferentialGeometry.Topology.ThreeManifold.ConnectedSum.FiniteLawInstances
import DifferentialGeometry.Topology.ThreeManifold.CutCapPoincareStandard
import Mathlib.Data.List.Perm.Basic
import DifferentialGeometry.Topology.FundamentalGroup.SimplyConnected
import DifferentialGeometry.Topology.Connected.Sum
import DifferentialGeometry.Topology.ThreeManifold.CutCapCappedPresentationRealization
import DifferentialGeometry.Topology.ThreeManifold.PoincareStandardComponentwise
import DifferentialGeometry.Topology.ThreeManifold.ConnectedSum.FiniteCongruence
import DifferentialGeometry.Topology.ThreeManifold.ConnectedSum.OrientedCongruence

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
# The finite fundamental group branch in Figure 15.4

The factor labels are positions in the connected-sum list. Thus two copies of
the same spherical space form are counted separately. The argument applies to
arbitrary closed oriented three-manifold summands.
-/

open scoped Manifold ContDiff

namespace DifferentialGeometry.Topology

universe u

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    (L : List (ConnectedClosedOrientedManifold.{u} 3))
    (d : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ (finiteConnectedSum L).Carrier)
    (p : M) (x : (i : Fin L.length) → (L.get i).Carrier)

include d

/-- Transport along the reconstruction diffeomorphism, then apply van Kampen
to the same list of summands. -/
private theorem fundamentalGroup_equiv_summand_coprod :
    Nonempty (FundamentalGroup M p ≃*
      Monoid.CoprodI (fun i : Fin L.length => FundamentalGroup (L.get i).Carrier (x i))) := by
  obtain ⟨vanKampen⟩ := fundamentalGroup_finiteConnectedSum_freeProduct L x (d p)
  exact ⟨(fundamentalGroupMulEquivOfHomotopyEquiv d.toHomeomorph.toHomotopyEquiv
    p (d p) rfl).trans vanKampen⟩

/-- If the parent group is finite and summand `i` has a nontrivial group,
every other summand `j` has trivial fundamental group. -/
theorem subsingleton_fundamentalGroup_other_summand_of_finite
    [Finite (FundamentalGroup M p)]
    (i : Fin L.length) [Nontrivial (FundamentalGroup (L.get i).Carrier (x i))]
    (j : Fin L.length) (hji : j ≠ i) :
    Subsingleton (FundamentalGroup (L.get j).Carrier (x j)) := by
  let G (k : Fin L.length) := FundamentalGroup (L.get k).Carrier (x k)
  obtain ⟨e⟩ := fundamentalGroup_equiv_summand_coprod L d p x
  let : Finite (Monoid.CoprodI G) := Finite.of_equiv _ e.toEquiv
  -- Two nonidentity letters from distinct factors give reduced words of length 2n.
  exact GC.Group.finite_coprodI_other_subsingleton G i j hji

/-- If the parent group is also nontrivial, one summand carries the whole group
up to isomorphism, and every other summand has trivial group. -/
theorem exists_summand_fundamentalGroup_equiv_of_finite_nontrivial
    [Finite (FundamentalGroup M p)] [Nontrivial (FundamentalGroup M p)] :
    ∃ i : Fin L.length, Nontrivial (FundamentalGroup (L.get i).Carrier (x i)) ∧
      Nonempty (FundamentalGroup (L.get i).Carrier (x i) ≃* FundamentalGroup M p) ∧
      ∀ j : Fin L.length, j ≠ i → Subsingleton (FundamentalGroup (L.get j).Carrier (x j)) := by
  let G (k : Fin L.length) := FundamentalGroup (L.get k).Carrier (x k)
  obtain ⟨e⟩ := fundamentalGroup_equiv_summand_coprod L d p x
  let : Finite (Monoid.CoprodI G) := Finite.of_equiv _ e.toEquiv
  let : Nontrivial (Monoid.CoprodI G) := e.symm.toEquiv.nontrivial
  obtain ⟨i, hi, hsurj⟩ := GC.Group.finite_coprodI_exists_surjective_factor G
  let : Nontrivial (G i) := hi
  -- With all other groups trivial, the inclusion of factor i is also surjective.
  let inclusion : G i ≃* Monoid.CoprodI G :=
    MulEquiv.ofBijective Monoid.CoprodI.of ⟨Monoid.CoprodI.of_injective i, hsurj⟩
  exact ⟨i, hi, ⟨inclusion.trans e.symm⟩, GC.Group.finite_coprodI_other_subsingleton G i⟩

end DifferentialGeometry.Topology

-- Begin Figure 15.4 recovery proofs

/-!
# Recognizing the projective summand

The geometric model of real projective three-space is the smooth quotient of
the unit three-sphere by the two linear isometries `1` and `-1`. A spherical
discard with fundamental group of order two has precisely this action.
-/

namespace DifferentialGeometry.Topology

universe u

private theorem card_antipodal_group : Nat.card SphericalSpaceFormGroup.antipodal.group = 2 := by
  let G := SphericalSpaceFormGroup.antipodal
  let : Nontrivial G.group :=
    not_subsingleton_iff_nontrivial.mp SphericalSpaceFormGroup.not_subsingleton_antipodal_group
  obtain ⟨g, hg⟩ := exists_ne (1 : G.group)
  apply (Nat.card_eq_two_iff' (1 : G.group)).mpr
  refine ⟨g, hg, ?_⟩
  intro h hh
  rcases g.property with h₁ | h₂
  · exact (hg (Subtype.ext h₁)).elim
  rcases h.property with h₁ | h₃
  · exact (hh (Subtype.ext h₁)).elim
  exact Subtype.ext (h₃.trans h₂.symm)

/-- The fundamental group of the smooth model used for recovery is the group of order two. -/
noncomputable def fundamentalGroup_projectiveThreeSpaceLift_equiv_twoElement
    (p : projectiveThreeSpaceLift.{u}.Carrier) :
    FundamentalGroup projectiveThreeSpaceLift.Carrier p ≃* Multiplicative (ZMod 2) := by
  let G := SphericalSpaceFormGroup.antipodal
  let d := (ClosedOrientedManifold.uliftDiffeomorph.{0, u} G.manifold.toClosedOrientedManifold).symm
  let transport := fundamentalGroupMulEquivOfHomotopyEquiv d.toHomeomorph.toHomotopyEquiv
    p (d p) rfl
  refine (transport.trans (G.fundamentalGroupManifoldEquiv (d p))).trans ?_
  apply mulEquivOfPrimeCardEq card_antipodal_group
  exact Nat.card_zmod 2

private theorem antipodal_of_free_involution (G : SphericalSpaceFormGroup) (g : G.group)
    (hne : g ≠ 1) (hsquare : g ^ 2 = 1) : g.val = LinearIsometryEquiv.neg ℝ := by
  apply LinearIsometryEquiv.ext
  intro v
  have hv : g.val (g.val v) = v := by
    simpa [sq] using congrArg (fun h : G.group => h.val v) hsquare
  -- If nonzero, this fixed vector would give a fixed point on the unit sphere.
  let w := g.val v + v
  have hw : g.val w = w := by simp [w, hv, add_comm]
  apply eq_neg_of_add_eq_zero_left
  by_contra hwzero
  let z : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
    ⟨‖w‖⁻¹ • w, by simp [norm_smul, show w ≠ 0 from hwzero]⟩
  apply hne (G.free g z ?_)
  apply Subtype.ext
  change g.val (‖w‖⁻¹ • w) = _
  rw [map_smul, hw]

/-- A free orthogonal action of order two is exactly the antipodal subgroup. -/
theorem SphericalSpaceFormGroup.eq_antipodal_of_card_two (G : SphericalSpaceFormGroup)
    (h : Nat.card G.group = 2) : G = antipodal := by
  obtain ⟨a, ha, _⟩ := (Nat.card_eq_two_iff' (1 : G.group)).mp h
  have hneg (g : G.group) (hg : g ≠ 1) : g.val = LinearIsometryEquiv.neg ℝ :=
    antipodal_of_free_involution G g hg (h ▸ pow_card_eq_one')
  have hgroups : G.group = antipodal.group := by
    ext b
    constructor
    · intro hb
      by_cases h1 : b = 1
      · exact Or.inl h1
      exact Or.inr (hneg ⟨b, hb⟩ (fun he => h1 (congrArg Subtype.val he)))
    · intro hb
      rcases hb with rfl | hb
      · exact G.group.one_mem
      rw [show b = LinearIsometryEquiv.neg ℝ from hb, ← hneg a ha]
      exact a.property
  have ext {H K : SphericalSpaceFormGroup} (heq : H.group = K.group) : H = K := by
    cases H
    cases K
    congr
  exact ext hgroups

/-- A spherical summand with fundamental group of order two is oriented-diffeomorphic
to the fixed antipodal quotient used in Figure 15.4. -/
theorem orientedDiffeomorph_projectiveThreeSpaceLift_of_spherical_order_two
    (D : ConnectedClosedOrientedManifold.{u} 3) (G : SphericalSpaceFormGroup)
    (d : ClosedOrientedManifold.OrientedDiffeomorph
      D.toClosedOrientedManifold G.manifold.toClosedOrientedManifold)
    (p : D.Carrier) (h : Nat.card (FundamentalGroup D.Carrier p) = 2) :
    Nonempty (ClosedOrientedManifold.OrientedDiffeomorph
      D.toClosedOrientedManifold projectiveThreeSpaceLift.{u}.toClosedOrientedManifold) := by
  let e := fundamentalGroupMulEquivOfHomotopyEquiv d.1.toHomeomorph.toHomotopyEquiv
    p (d.1 p) rfl
  have hG : Nat.card G.group = 2 :=
    (Nat.card_congr (e.trans (G.fundamentalGroupManifoldEquiv (d.1 p))).toEquiv).symm.trans h
  obtain rfl := G.eq_antipodal_of_card_two hG
  exact ⟨d.trans (ClosedOrientedManifold.uliftOrientedDiffeomorph
    SphericalSpaceFormGroup.antipodal.manifold.toClosedOrientedManifold)⟩

end DifferentialGeometry.Topology

/-!
# Recovering the surviving summand

The reconstruction presentation remembers a particular occurrence of each summand.
Once a summand carries a nontrivial finite fundamental group, every other standard
summand is a three-sphere. Regrouping the connected sum gives a diffeomorphism
to the summand at that very index.
-/

open scoped Manifold ContDiff

namespace DifferentialGeometry.Topology

universe u

/-- A reconstructed manifold with finite fundamental group is diffeomorphic to
the specified nontrivial summand of its standard presentation. -/
theorem PoincareStandardPresentation.diffeomorph_surviving_summand
    {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    (P : PoincareStandardPresentation M) (p : M) [Finite (FundamentalGroup M p)]
    (i : Fin P.factors.length) (x : (P.factors.get i).Carrier)
    [Nontrivial (FundamentalGroup (P.factors.get i).Carrier x)] :
    Nonempty (M ≃ₘ⟮𝓡 3, 𝓡 3⟯ (P.factors.get i).Carrier) := by
  let pts (j : Fin P.factors.length) := chosenPoint (P.factors.get j)
  let : Nontrivial (FundamentalGroup (P.factors.get i).Carrier (pts i)) :=
    (FundamentalGroup.fundamentalGroupMulEquivOfPathConnected (pts i) x).toEquiv.nontrivial
  -- Delete only the marked occurrence; every remaining occurrence is a sphere.
  let rest := P.factors.eraseIdx i.val
  have hspheres (F) (hF : F ∈ rest) : Nonempty (ClosedOrientedManifold.OrientedDiffeomorph
      F.toClosedOrientedManifold standardThreeSphereLift.{u}.toClosedOrientedManifold) := by
    obtain ⟨j, hj, hji, rfl⟩ := List.mem_eraseIdx_iff_getElem.mp hF
    let k : Fin P.factors.length := ⟨j, hj⟩
    exact exists_orientedDiffeomorph_standardThreeSphere_of_isStandardFactor
      (P.factors.get k) (pts k) (P.standard _ (List.get_mem _ _))
      (subsingleton_fundamentalGroup_other_summand_of_finite P.factors P.diffeomorph p pts
        i k (fun h => hji (congrArg Fin.val h)))
  -- Bring the marked piece to the front and join the remaining spheres.
  obtain ⟨reorder⟩ := finiteConnectedSum_perm_of_connectedSumLaws connectedSumLaws_holds
    (List.getElem_cons_eraseIdx_perm i.isLt).symm
  obtain ⟨split⟩ := finiteConnectedSum_append [P.factors.get i] rest
  obtain ⟨sphere⟩ := nonempty_orientedDiffeomorph_standardThreeSphere_of_diffeomorph
    (finiteConnectedSum rest)
    (exists_diffeomorph_finiteConnectedSum_standardThreeSphere rest hspheres)
  obtain ⟨replaceSphere⟩ := connectedSum_transport_right_holds (P.factors.get i)
    (finiteConnectedSum rest) standardThreeSphereLift sphere.1 sphere.2
  obtain ⟨unit⟩ := connectedSum_sphere_right (P.factors.get i)
  exact ⟨((((P.diffeomorph.trans reorder.1).trans split.1).trans replaceSphere).trans unit.1)⟩

/-- With a finite fundamental group the product alternative on the discard list
is impossible, since its fundamental group is infinite cyclic. -/
private theorem spherical_of_finite_standardFactor (F : ConnectedClosedOrientedManifold.{u} 3)
    (x : F.Carrier) [Finite (FundamentalGroup F.Carrier x)] (hF : isStandardFactor F) :
    ∃ G : SphericalSpaceFormGroup, Nonempty (ClosedOrientedManifold.OrientedDiffeomorph
      F.toClosedOrientedManifold G.manifold.toClosedOrientedManifold) := by
  obtain hspherical | ⟨f, _⟩ := hF
  · exact hspherical
  · obtain ⟨cyclic⟩ := exists_fundamentalGroupMulEquivInt_sphereTwoTimesCircle (f x)
    let e := (fundamentalGroupMulEquivOfHomotopyEquiv f.toHomeomorph.toHomotopyEquiv
      x (f x) rfl).trans cyclic
    let : Finite (Multiplicative ℤ) := Finite.of_equiv _ e.toEquiv
    exact (not_finite (Multiplicative ℤ)).elim

private theorem PoincareStandardPresentation.exists_surviving_spherical_summand
    {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    (P : PoincareStandardPresentation M) (p : M)
    [Finite (FundamentalGroup M p)] [Nontrivial (FundamentalGroup M p)] :
    ∃ i : Fin P.factors.length,
      Nontrivial (FundamentalGroup (P.factors.get i).Carrier (chosenPoint (P.factors.get i))) ∧
      (∃ G : SphericalSpaceFormGroup, Nonempty (ClosedOrientedManifold.OrientedDiffeomorph
        (P.factors.get i).toClosedOrientedManifold G.manifold.toClosedOrientedManifold)) ∧
      Nonempty (M ≃ₘ⟮𝓡 3, 𝓡 3⟯ (P.factors.get i).Carrier) := by
  let x (j : Fin P.factors.length) := chosenPoint (P.factors.get j)
  obtain ⟨i, hi, ⟨e⟩, _⟩ := exists_summand_fundamentalGroup_equiv_of_finite_nontrivial
    P.factors P.diffeomorph p x
  let : Nontrivial (FundamentalGroup (P.factors.get i).Carrier (x i)) := hi
  let : Finite (FundamentalGroup (P.factors.get i).Carrier (x i)) :=
    Finite.of_equiv _ e.symm.toEquiv
  exact ⟨i, hi, spherical_of_finite_standardFactor _ (x i) (P.standard _ (List.get_mem _ _)),
    P.diffeomorph_surviving_summand p i (x i)⟩

/-- A controlled extinct history starting at a manifold with nontrivial finite
fundamental group supplies a standard presentation and a spherical summand in
that presentation diffeomorphic to the initial manifold. -/
theorem FiniteCutCapTrace.exists_diffeomorph_surviving_spherical_summand
    (T : FiniteCutCapTrace.{u}) (hctrl : T.poincareControlled) (hext : T.extinct)
    (M : ClosedOrientedManifold.{u} 3) [ConnectedSpace M.Carrier]
    (initial : T.InitialIdentification M) (p : M.Carrier)
    [Finite (FundamentalGroup M.Carrier p)] [Nontrivial (FundamentalGroup M.Carrier p)] :
    ∃ (P : PoincareStandardPresentation M.Carrier) (i : Fin P.factors.length),
      Nontrivial (FundamentalGroup (P.factors.get i).Carrier (chosenPoint (P.factors.get i))) ∧
      (∃ G : SphericalSpaceFormGroup, Nonempty (ClosedOrientedManifold.OrientedDiffeomorph
        (P.factors.get i).toClosedOrientedManifold G.manifold.toClosedOrientedManifold)) ∧
      Nonempty (M.Carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ (P.factors.get i).Carrier) := by
  obtain ⟨P⟩ := T.isPoincareStandard_of_initialIdentification_of_poincareControlled_extinct
    hctrl hext M initial
  exact ⟨P, P.exists_surviving_spherical_summand p⟩

/-- Any standard connected-sum presentation with fundamental group of order
two recovers the smooth antipodal quotient. -/
theorem diffeomorph_projectiveThreeSpaceLift_of_isPoincareStandard_order_two
    {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    (hstd : isPoincareStandard M) (p : M) (h : Nat.card (FundamentalGroup M p) = 2) :
    Nonempty (M ≃ₘ⟮𝓡 3, 𝓡 3⟯ projectiveThreeSpaceLift.{u}.Carrier) := by
  obtain ⟨P⟩ := hstd
  let : Finite (FundamentalGroup M p) := Nat.finite_of_card_ne_zero (by omega)
  obtain ⟨a, ha, _⟩ := (Nat.card_eq_two_iff' (1 : FundamentalGroup M p)).mp h
  let : Nontrivial (FundamentalGroup M p) := ⟨⟨a, 1, ha⟩⟩
  obtain ⟨i, _, ⟨G, ⟨spherical⟩⟩, ⟨recover⟩⟩ := P.exists_surviving_spherical_summand p
  let e := fundamentalGroupMulEquivOfHomotopyEquiv recover.toHomeomorph.toHomotopyEquiv
    p (recover p) rfl
  have hD := (Nat.card_congr e.toEquiv).symm.trans h
  obtain ⟨identify⟩ := orientedDiffeomorph_projectiveThreeSpaceLift_of_spherical_order_two
    (P.factors.get i) G spherical (recover p) hD
  exact ⟨recover.trans identify.1⟩

/-- An initial manifold with fundamental group of order two is recovered as real
projective three-space from any controlled extinct history starting at it. -/
theorem FiniteCutCapTrace.diffeomorph_projectiveThreeSpace_of_order_two
    (T : FiniteCutCapTrace.{u}) (hctrl : T.poincareControlled) (hext : T.extinct)
    (M : ClosedOrientedManifold.{u} 3) [ConnectedSpace M.Carrier]
    (initial : T.InitialIdentification M) (p : M.Carrier)
    (h : Nat.card (FundamentalGroup M.Carrier p) = 2) :
    Nonempty (M.Carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ projectiveThreeSpaceLift.{u}.Carrier) := by
  exact diffeomorph_projectiveThreeSpaceLift_of_isPoincareStandard_order_two
    (T.isPoincareStandard_of_initialIdentification_of_poincareControlled_extinct
      hctrl hext M initial) p h

end DifferentialGeometry.Topology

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

/-- If the initial fundamental group has order two and the marked discarded
component is spherical, the two reconstructions recover the antipodal quotient. -/
theorem recover_two_neck_projectiveThreeSpace
    {M B : ConnectedClosedOrientedManifold.{u} 3} {Z : ClosedOrientedManifold.{u} 3}
    (first : SphericalCutCapTransition M.toClosedOrientedManifold B.toClosedOrientedManifold)
    (second : SphericalCutCapTransition B.toClosedOrientedManifold Z) [IsEmpty Z.Carrier]
    (oneFirst : Nat.card first.tubes.Index = 1) (oneSecond : Nat.card second.tubes.Index = 1)
    (last : Bool ≃ ConnectedComponents second.discarded.Carrier)
    (sphereA : ClosedOrientedManifold.OrientedDiffeomorph first.discarded
      standardThreeSphereLift.{u}.toClosedOrientedManifold)
    (sphereC : ClosedOrientedManifold.OrientedDiffeomorph
      (second.discarded.component (last false)).toClosedOrientedManifold
      standardThreeSphereLift.{u}.toClosedOrientedManifold)
    (G : SphericalSpaceFormGroup)
    (sphericalD : ClosedOrientedManifold.OrientedDiffeomorph
      (second.discarded.component (last true)).toClosedOrientedManifold
      G.manifold.toClosedOrientedManifold)
    (p : M.Carrier) (orderTwo : Nat.card (FundamentalGroup M.Carrier p) = 2) :
    Nonempty (B.Carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ projectiveThreeSpaceLift.{u}.Carrier) ∧
    Nonempty (M.Carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ projectiveThreeSpaceLift.{u}.Carrier) := by
  obtain ⟨⟨fromB⟩, ⟨fromM⟩⟩ :=
    recover_two_neck_survivor first second oneFirst oneSecond last sphereA sphereC
  let D := second.discarded.component (last true)
  let e := fundamentalGroupMulEquivOfHomotopyEquiv fromM.toHomeomorph.toHomotopyEquiv
    p (fromM p) rfl
  have orderD : Nat.card (FundamentalGroup D.Carrier (fromM p)) = 2 :=
    (Nat.card_congr e.toEquiv).symm.trans orderTwo
  obtain ⟨projective⟩ := orientedDiffeomorph_projectiveThreeSpaceLift_of_spherical_order_two
    D G sphericalD (fromM p) orderD
  exact ⟨⟨fromB.trans projective.val⟩, ⟨fromM.trans projective.val⟩⟩

/-- Van Kampen embeds the right summand group in the parent group. Finiteness
of the parent and nontriviality on the right force the left group to be trivial. -/
private theorem groups_at_fork (X A B : ConnectedClosedOrientedManifold.{u} 3)
    (d : X.Carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ (connectedSum A B).Carrier) (p : X.Carrier) :
    Nonempty (FundamentalGroup B.Carrier (chosenPoint B) ↪ FundamentalGroup X.Carrier p) ∧
    (Finite (FundamentalGroup X.Carrier p) →
      Nontrivial (FundamentalGroup B.Carrier (chosenPoint B)) →
      Subsingleton (FundamentalGroup A.Carrier (chosenPoint A))) := by
  let L := [A, B]
  let points (i : Fin L.length) := chosenPoint (L.get i)
  let G (i : Fin L.length) := FundamentalGroup (L.get i).Carrier (points i)
  obtain ⟨vk⟩ := fundamentalGroup_finiteConnectedSum_freeProduct L points (d p)
  let e := (fundamentalGroupMulEquivOfHomotopyEquiv d.toHomeomorph.toHomotopyEquiv
    p (d p) rfl).trans vk
  let inc : G 1 →* Monoid.CoprodI G := Monoid.CoprodI.of
  refine ⟨⟨⟨e.symm ∘ inc, e.symm.injective.comp (Monoid.CoprodI.of_injective 1)⟩⟩, ?_⟩
  intro finiteX marked
  let : Nontrivial (G 1) := marked
  exact subsingleton_fundamentalGroup_other_summand_of_finite L d p points 1 0 (fun h =>
    Nat.zero_ne_one (congrArg Fin.val h))

private theorem sphere_of_controlled_trivial_group (X : ConnectedClosedOrientedManifold.{u} 3)
    (controlled : isPoincareStandard X.Carrier)
    (trivialGroup : Subsingleton (FundamentalGroup X.Carrier (chosenPoint X))) :
    Nonempty (ClosedOrientedManifold.OrientedDiffeomorph X.toClosedOrientedManifold
      standardThreeSphereLift.{u}.toClosedOrientedManifold) := by
  let : SimplyConnectedSpace X.Carrier :=
    (simplyConnectedSpace_iff_fundamentalGroup_eq_one (chosenPoint X)).mpr
      (fun g => trivialGroup.elim g 1)
  exact nonempty_orientedDiffeomorph_standardThreeSphere_of_diffeomorph X
    (exists_diffeomorph_standardThreeSphere_of_isPoincareStandard controlled)

/-- Starting at the marked loop in D, discard control and finiteness recognize A and
C as spheres. The same two cut-cap records then recover B and M from the actual D;
D itself is the smooth antipodal quotient because the initial group has order two. -/
theorem recover_marked_projective_branch
    {M B : ConnectedClosedOrientedManifold.{u} 3} {Z : ClosedOrientedManifold.{u} 3}
    (first : SphericalCutCapTransition M.toClosedOrientedManifold B.toClosedOrientedManifold)
    (second : SphericalCutCapTransition B.toClosedOrientedManifold Z) [IsEmpty Z.Carrier]
    [ConnectedSpace first.discarded.Carrier]
    (oneFirst : Nat.card first.tubes.Index = 1) (oneSecond : Nat.card second.tubes.Index = 1)
    (last : Bool ≃ ConnectedComponents second.discarded.Carrier)
    (controlFirst : first.poincareControlled) (controlSecond : second.poincareControlled)
    (p : M.Carrier) (orderTwo : Nat.card (FundamentalGroup M.Carrier p) = 2)
    (q : (second.discarded.component (last true)).Carrier)
    [Nontrivial (FundamentalGroup (second.discarded.component (last true)).Carrier q)] :
    Nonempty (B.Carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ (second.discarded.component (last true)).Carrier) ∧
    Nonempty (M.Carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ (second.discarded.component (last true)).Carrier) ∧
    Nonempty ((second.discarded.component (last true)).Carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯
      projectiveThreeSpaceLift.{u}.Carrier) ∧
    Nonempty (B.Carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ projectiveThreeSpaceLift.{u}.Carrier) ∧
    Nonempty (M.Carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ projectiveThreeSpaceLift.{u}.Carrier) := by
  let A : ConnectedClosedOrientedManifold 3 := (connectedDiscard first)
  let C := second.discarded.component (last false)
  let D := second.discarded.component (last true)
  obtain ⟨sum1⟩ := restore_first_neck first oneFirst
  obtain ⟨sum2⟩ := restore_last_neck second oneSecond last
  obtain ⟨⟨embedB⟩, noGroupA⟩ := groups_at_fork M A B sum1 p
  obtain ⟨⟨embedD⟩, noGroupC⟩ := groups_at_fork B C D sum2 (chosenPoint B)
  -- Finiteness passes down from M; a nontrivial loop in D passes up to B.
  let : Finite (FundamentalGroup M.Carrier p) := Nat.finite_of_card_ne_zero (by omega)
  let : Finite (FundamentalGroup B.Carrier (chosenPoint B)) :=
    Finite.of_injective embedB embedB.injective
  let : Nontrivial (FundamentalGroup D.Carrier (chosenPoint D)) :=
    (FundamentalGroup.fundamentalGroupMulEquivOfPathConnected (chosenPoint D) q).toEquiv.nontrivial
  let : Nontrivial (FundamentalGroup B.Carrier (chosenPoint B)) := embedD.injective.nontrivial
  let a := ConnectedComponents.mk (chosenPoint A)
  obtain ⟨sphereA⟩ := sphere_of_controlled_trivial_group A
    (first.discarded.isPoincareStandard_of_component a (controlFirst a))
    (noGroupA inferInstance inferInstance)
  obtain ⟨sphereC⟩ := sphere_of_controlled_trivial_group C (controlSecond (last false))
    (noGroupC inferInstance inferInstance)
  -- Read back the very same surgeries; their diffeomorphisms transport the order to D.
  obtain ⟨⟨fromB⟩, ⟨fromM⟩⟩ :=
    recover_two_neck_survivor first second oneFirst oneSecond last sphereA sphereC
  let e := fundamentalGroupMulEquivOfHomotopyEquiv fromM.toHomeomorph.toHomotopyEquiv
    p (fromM p) rfl
  have orderD : Nat.card (FundamentalGroup D.Carrier (fromM p)) = 2 :=
    (Nat.card_congr e.toEquiv).symm.trans orderTwo
  obtain ⟨antipodal⟩ := diffeomorph_projectiveThreeSpaceLift_of_isPoincareStandard_order_two
    (controlSecond (last true)) (fromM p) orderD
  exact ⟨⟨fromB⟩, ⟨fromM⟩, ⟨antipodal⟩, ⟨fromB.trans antipodal⟩, ⟨fromM.trans antipodal⟩⟩

end DifferentialGeometry.Topology.SphericalCutCapTransition

end

-- End Figure 15.4 recovery proofs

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
