/-
Copyright (c) 2026 The DifferentialGeometry contributors and Bennett Chow.
Authors: The DifferentialGeometry contributors, Bennett Chow (Codex-assisted)

Figure 15.2 in the Ricci Flow Stacks Project.
Save beside lakefile.toml in qinz1yang/differential-geometry at revision
bafefb7ce5ce7e40417641d67e6e95727b7bba1f and run: lake lean ParallelFiberCuts.lean

The counted gluing induction is included from the book's GeneralHandleCount.lean
and adapts DifferentialGeometry's PairedBallFinite.lean. The buffered cutting
construction follows PrimeDecomposition/CutCapExistence.lean. The final comment
preserves the upstream notice and Apache License, Version 2.0.
-/
import Mathlib.Data.Fintype.BigOperators
import Mathlib.SetTheory.Cardinal.NatCard
import DifferentialGeometry.Topology.ThreeManifold.PairedBallFinite
import DifferentialGeometry.Topology.ThreeManifold.CapComponentDiffeomorph
import DifferentialGeometry.Topology.ThreeManifold.CutCapConnectedSumTopology
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import DifferentialGeometry.Topology.VanKampen.FiniteConnectedSumFreeProduct
import DifferentialGeometry.Topology.Algebra.Group.FreeProduct.Commutative
import DifferentialGeometry.Topology.ThreeManifold.PoincareStandardClassification
import DifferentialGeometry.Topology.ThreeManifold.ConnectedSum.FiniteLawInstances
import DifferentialGeometry.Topology.ThreeManifold.ConnectedSum.OppositeInvarianceObstruction
import DifferentialGeometry.Topology.ThreeManifold.ConnectedSum.OrientedCongruence
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.BufferedSmoothCutCapTransition
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.WorldBridges
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.LocalDiffeomorphPartial
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.CylindricalCoreCapping
import DifferentialGeometry.Topology.Manifold.StereographicClosedBall
import DifferentialGeometry.Topology.ThreeManifold.Surgery.FiniteCap.OriginalTubularEmbedding
import DifferentialGeometry.Topology.Manifold.BallChartPalaisTransport
import DifferentialGeometry.Topology.Manifold.StereographicChart
import DifferentialGeometry.Topology.ThreeManifold.CapComponentQuotient
import DifferentialGeometry.Topology.ThreeManifold.PairedBallGluing
import DifferentialGeometry.Topology.ThreeManifold.SelfAttachment.ConnectedSum
import DifferentialGeometry.Topology.ThreeManifold.ConnectedSum.OrientedLaws
import DifferentialGeometry.Topology.ThreeManifold.CutCapMarkedGraphBridge

section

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

/-- Removing a vertex and remembering it as the extra point preserves cardinality. -/
theorem card_loopVertices (a : V) :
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

private def loopLabels : Option {v // v ≠ endpoint s false} → List A :=
  fun v => Option.casesOn v (L (endpoint s false)) (fun w => L w.val)

private def mergeLabels : Option {v // v ≠ endpoint s false ∧ v ≠ endpoint s true} → List A :=
  fun v => Option.casesOn v (L (endpoint s false) ++ L (endpoint s true)) (fun w => L w.val)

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

end

section

open scoped Manifold ContDiff

namespace DifferentialGeometry.Topology.SphericalCutCapTransition

private theorem productGroupCommutative (p : sphereTwoTimesCircleLift.Carrier)
    (a b : FundamentalGroup sphereTwoTimesCircleLift.Carrier p) : a * b = b * a := by
  let d := sphereTwoTimesCircleModelCopy.equiv.symm
  let e :=
    (fundamentalGroupMulEquivOfHomotopyEquiv d.toHomeomorph.toHomotopyEquiv p (d p) rfl).trans
    (exists_fundamentalGroupMulEquivInt_sphereTwoTimesCircle (d p)).some
  apply e.injective
  exact (e.map_mul a b).trans ((mul_comm (e a) (e b)).trans (e.map_mul b a).symm)

/-- If summing an oriented three-manifold with the sphere product returns the
sphere product, its fundamental group is trivial. -/
theorem _root_.DifferentialGeometry.Topology.simplyConnectedSpace_of_connectedSum_product
    (N : ConnectedClosedOrientedManifold.{0} 3)
    (d : sphereTwoTimesCircleLift.Carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯
      (connectedSum N sphereTwoTimesCircleLift).Carrier) : SimplyConnectedSpace N.Carrier := by
  let P := sphereTwoTimesCircleLift
  let p := chosenPoint P
  let e :=
    (fundamentalGroupMulEquivOfHomotopyEquiv d.toHomeomorph.toHomotopyEquiv p (d p) rfl).trans
    ((FundamentalGroup.fundamentalGroupMulEquivOfPathConnected
      (d p) (chosenPoint (connectedSum N P))).trans
      (fundamentalGroup_connectedSum_freeProduct N P).some)
  have comm : ∀ x y : Monoid.Coprod (FundamentalGroup N.Carrier (chosenPoint N))
      (FundamentalGroup P.Carrier (chosenPoint P)), x * y = y * x := by
    intro x y
    apply e.symm.injective
    simpa only [map_mul] using productGroupCommutative p (e.symm x) (e.symm y)
  rcases GC.Group.subsingleton_factor_of_commutative_coprod _ _ comm with hN | hP
  · exact (VanKampen.simplyConnectedSpace_iff_fundamentalGroup_subsingleton
      N.Carrier (chosenPoint N)).mpr hN
  · exact False.elim (not_simplyConnectedSpace_sphereTwoTimesCircleLift
      ((VanKampen.simplyConnectedSpace_iff_fundamentalGroup_subsingleton
        P.Carrier (chosenPoint P)).mpr hP))

end DifferentialGeometry.Topology.SphericalCutCapTransition

end

section

/-!
# Recognizing the capped cylinders in a one-cycle cut of the sphere product
-/

open scoped Manifold ContDiff

namespace DifferentialGeometry.Topology.SphericalCutCapTransition

/-- In a cut of the sphere product with one independent graph cycle, each capped
piece is simply connected. Its fundamental group is a free factor alongside the
infinite cyclic factor supplied by that cycle. -/
theorem simplyConnectedSpace_cap_of_product_one_cycle
    {Q : ClosedOrientedManifold.{0} 3}
    (cut : SphericalCutCapTransition sphereTwoTimesCircleLift.toClosedOrientedManifold Q)
    (oneCycle : Nat.card cut.tubes.Index + 1 -
      Nat.card (ConnectedComponents cut.capped.Carrier) = 1)
    (v : ConnectedComponents cut.capped.Carrier) :
    SimplyConnectedSpace (cut.capped.component v).Carrier := by
  obtain ⟨L, _, exhaustive, ⟨recover⟩⟩ :=
    cut.exists_diffeomorph_finiteConnectedSum_capComponents_exactCount
  let P := sphereTwoTimesCircleLift
  let caps := L.map cut.capped.component
  rw [oneCycle, List.replicate_one] at recover
  obtain ⟨regroup⟩ := finiteConnectedSum_append caps [P.ulift.{0, 0}]
  obtain ⟨unlift⟩ := nonempty_orientedDiffeomorph_connectedSum_of_orientedDiffeomorph
    (M := finiteConnectedSum caps) (M' := finiteConnectedSum caps)
    (N := P.ulift.{0, 0}) (N' := P)
    (ClosedOrientedManifold.OrientedDiffeomorph.refl _)
    (ClosedOrientedManifold.uliftOrientedDiffeomorph.{0, 0} P.toClosedOrientedManifold).symm
  have simply := simplyConnectedSpace_of_connectedSum_product (finiteConnectedSum caps)
    ((recover.trans regroup.val).trans unlift.val)
  exact (simplyConnectedSpace_finiteConnectedSum_iff caps).mp simply _
    (List.mem_map_of_mem (exhaustive v))

end DifferentialGeometry.Topology.SphericalCutCapTransition

end

section

/-!
# Moving a marked point of a sphere while fixing its pole
-/

open Set Metric
open scoped Manifold ContDiff

namespace DifferentialGeometry.Topology.Manifold

/-- A sphere diffeomorphism can carry one point to another while fixing a specified
pole. In stereographic coordinates a compactly supported translation does this. -/
theorem exists_sphereDiffeomorph_fixing_pole {n : ℕ}
    (p x y : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) (hx : x ≠ p) (hy : y ≠ p) :
    ∃ F : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 ≃ₘ⟮𝓡 n, 𝓡 n⟯
        sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1, F p = p ∧ F x = y := by
  let : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) = n + 1) := ⟨by simp⟩
  let E := EuclideanSpace ℝ (Fin n)
  let e := stereographic' n p
  have chart : chartAt E (-p) = e := by
    change stereographic' n (- -p) = _
    rw [neg_neg]
  have smooth : ContMDiffOn (𝓡 n) (𝓡 n) ∞ e e.source := by
    rw [← chart]
    exact contMDiffOn_chart
  have inverse : ContMDiffOn (𝓡 n) (𝓡 n) ∞ e.symm e.target := by
    rw [← chart]
    exact contMDiffOn_chart_symm
  let R := ‖e y - e x‖ + 1
  obtain ⟨D, move, fixed⟩ :=
    DifferentialGeometry.Analysis.exists_compact_diffeomorph_translate_on_closedBall
      (e x) (e y) (r := 0) (R := R) le_rfl (by dsimp [R]; linarith)
  have moved : D (e x) = e y := by simpa using move (e x) (mem_closedBall_self le_rfl)
  obtain ⟨J, _, _, action, _, _, _⟩ := exists_diffeomorph_extension_of_partial_chart_family
    e smooth inverse (fun _ : ℝ => D)
    (D.contDiff.comp contDiff_snd) (D.symm.contDiff.comp contDiff_snd)
    (isCompact_closedBall (e x) R) (by simp [e]) (fun _ z hz => fixed z hz)
  have xmem : x ∈ e.source := by simpa [e] using hx
  have ymem : y ∈ e.source := by simpa [e] using hy
  have pole : p ∉ e.source := by simp [e]
  exact ⟨J 0, by rw [(action 0 p).1, extendChartById, ite_eq_right pole],
    by rw [(action 0 x).1, extendChartById, ite_eq_left xmem, moved, e.left_inv ymem]⟩

end DifferentialGeometry.Topology.Manifold

end

section

/-!
# Restoring two parallel necks

The first gluing uses the actual ball charts of the separating pair. The two
remaining ball charts persist on opposite sides of this connected sum. The
second gluing is the self-attachment at those very charts.
-/

open Set Metric
open scoped Manifold ContDiff

namespace DifferentialGeometry.Topology.SphericalCutCapTransition

variable {M Q : ClosedOrientedManifold.{0} 3} (cut : SphericalCutCapTransition M Q)

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The smooth connected sum made with the two marked balls at the neck. -/
noncomputable abbrev capChartSum (p : cut.tubes.Index) :=
  (smoothConnectedSum (cut.capped.component (cut.cutCapVertex p false))
    (cut.capped.component (cut.cutCapVertex p true))
    (cut.capComponentBallChart (p, false)) (cut.capComponentBallChart (p, true))
    boundaryAttachment).toConnectedClosedOrientedManifold

/-- A cap chart viewed on the component identified by its incidence equation. -/
noncomputable abbrev capChartOn {v : ConnectedComponents cut.capped.Carrier}
    (q : cut.tubes.Index) (side : Bool) (atVertex : cut.cutCapVertex q side = v) :
    OrientedBallChart (cut.capped.component v).toClosedOrientedManifold :=
  atVertex ▸ cut.capComponentBallChart (q, side)

/-- The two restorations with the surviving cap charts marked. The two chart
equations track every point of the retained balls through the first gluing.
The last attachment is taken at the same two marked charts. -/
structure ParallelNeckRestoration (p q : cut.tubes.Index) (side : Bool)
    (atLeft : cut.cutCapVertex q side = cut.cutCapVertex p false)
    (atRight : cut.cutCapVertex q (!side) = cut.cutCapVertex p true) where
  /-- The surviving ball on the left side of the connected sum. -/
  left : OrientedBallChart (cut.capChartSum p).toClosedOrientedManifold
  /-- The surviving ball on the right side of the connected sum. -/
  right : OrientedBallChart (cut.capChartSum p).toClosedOrientedManifold
  left_mark : ∀ x ∈ closedBall (0 : E3) 2,
    let saved := cut.capChartOn q side atLeft
    ∃ hx : saved.chart x ∉ (cut.capComponentBallChart (p, false)).chart '' ball 0 1,
      left.chart x = ConnectedSumQuotient.inl
        (cut.capComponentBallChart (p, false)).toBallChart
        (cut.capComponentBallChart (p, true)).toBallChart boundaryAttachment.1.toHomeomorph
        ⟨saved.chart x, hx⟩
  right_mark : ∀ x ∈ closedBall (0 : E3) 2,
    let saved := cut.capChartOn q (!side) atRight
    ∃ hx : saved.chart x ∉ (cut.capComponentBallChart (p, true)).chart '' ball 0 1,
      right.chart x = ConnectedSumQuotient.inr
        (cut.capComponentBallChart (p, false)).toBallChart
        (cut.capComponentBallChart (p, true)).toBallChart boundaryAttachment.1.toHomeomorph
        ⟨saved.chart x, hx⟩
  disjoint : Disjoint (left.chart '' closedBall (0 : E3) 2) (right.chart '' closedBall 0 2)
  /-- The intermediate connected sum of the two capped spheres is a three-sphere. -/
  joined : ClosedOrientedManifold.OrientedDiffeomorph
    (cut.capChartSum p).toClosedOrientedManifold
    standardThreeSphereLift.{0}.toClosedOrientedManifold
  /-- The self-attachment at the two transported cap balls. -/
  attachment : SmoothSelfAttachment left right disjoint boundaryAttachment
  /-- Restoring the second neck adds a sphere-times-circle summand to the intermediate manifold. -/
  restore : ClosedOrientedManifold.OrientedDiffeomorph
    attachment.toConnectedClosedOrientedManifold.toClosedOrientedManifold
    (connectedSum (cut.capChartSum p) sphereTwoTimesCircleLift).toClosedOrientedManifold
  /-- Removing the sphere summand identifies the resulting connected sum with the sphere product. -/
  fill : ClosedOrientedManifold.OrientedDiffeomorph
    (connectedSum (cut.capChartSum p) sphereTwoTimesCircleLift).toClosedOrientedManifold
    sphereTwoTimesCircleLift.toClosedOrientedManifold

/-- For two parallel necks on capped spheres, the first gluing joins the two
spheres. Its surviving marked balls determine the self-attachment which adds
one sphere-times-circle summand. Either end of the second neck can be on the left. -/
theorem restore_parallel_necks (p q : cut.tubes.Index) (different : q ≠ p)
    (separate : cut.cutCapVertex p false ≠ cut.cutCapVertex p true) (side : Bool)
    (atLeft : cut.cutCapVertex q side = cut.cutCapVertex p false)
    (atRight : cut.cutCapVertex q (!side) = cut.cutCapVertex p true)
    (caps : ∀ t, Nonempty (ClosedOrientedManifold.OrientedDiffeomorph
      (cut.capped.component (cut.cutCapVertex p t)).toClosedOrientedManifold
      standardThreeSphereLift.{0}.toClosedOrientedManifold)) :
    Nonempty (cut.ParallelNeckRestoration p q side atLeft atRight) := by
  classical
  let A := cut.capped.component (cut.cutCapVertex p false)
  let B := cut.capped.component (cut.cutCapVertex p true)
  let S := standardThreeSphereLift.{0}
  let P := sphereTwoTimesCircleLift
  -- At p the connecting cylinder has one ball in each capped sphere.
  obtain ⟨chooseCharts⟩ := nonempty_orientedDiffeomorph_smoothConnectedSum_of_charts
    (cut.capComponentBallChart (p, false)) (orientedBallChart A)
    (cut.capComponentBallChart (p, true)) (orientedBallChart B) boundaryAttachment
  obtain ⟨identify⟩ := nonempty_orientedDiffeomorph_connectedSum_of_orientedDiffeomorph
    (M := A) (M' := S) (N := B) (N' := S) (caps false).some (caps true).some
  obtain ⟨fillSphere⟩ := sphereUnitLaws_holds.1 S
  let joined := chooseCharts.trans (identify.trans fillSphere)
  -- Track the q balls through the inclusions of the punctured left and right pieces.
  let N := cut.capped.component
  let e := cut.cutCapVertex
  let c := fun i t => cut.capComponentBallChart (i, t)
  obtain ⟨marks, leftMark, rightMark, disjointMarks, _⟩ :=
    PairedBallGluing.exists_seam_quotient_homeomorph N e c
      cut.pairwise_disjoint_capComponentBallChart_image p boundaryAttachment separate
  let l : {t : cut.tubes.Index × Bool // t.1 ≠ p ∧ e t.1 t.2 = e p false} :=
    ⟨(q, side), different, atLeft⟩
  let r : {t : cut.tubes.Index × Bool // t.1 ≠ p ∧ e t.1 t.2 = e p true} :=
    ⟨(q, !side), different, atRight⟩
  have disjoint := disjointMarks (i := Sum.inl l) (j := Sum.inr r) (by simp)
  -- Now the same two q balls lie on the joined manifold.
  obtain ⟨attachment, ⟨restore⟩⟩ := exists_smoothSelfAttachment_orientedDiffeomorph
    (cut.capChartSum p) (marks (Sum.inl l)) (marks (Sum.inr r)) disjoint
  obtain ⟨replaceSphere⟩ := nonempty_orientedDiffeomorph_connectedSum_of_orientedDiffeomorph
    (M := cut.capChartSum p) (M' := S) (N := P) (N' := P) joined
    (ClosedOrientedManifold.OrientedDiffeomorph.refl P.toClosedOrientedManifold)
  obtain ⟨fillProduct⟩ := sphereUnitLaws_holds.1 P
  exact ⟨⟨_, _, leftMark l, rightMark r, disjoint, joined, attachment, restore,
    replaceSphere.trans fillProduct⟩⟩

end DifferentialGeometry.Topology.SphericalCutCapTransition

end

section

/-!
# The two parallel sphere fibers

We first parametrize the circle by a diffeomorphism and cut simultaneously over
the images of a point and its antipode.
In stereographic coordinates the two remaining closed arcs are the intervals
from 1 / 2 to 8 and from −1 / 2 to −8. Their products with the sphere are precisely
the two components of the retained core.

The capping construction and product chart proof adapt those in
`RicciFlow.Poincare.SingleCutExamples`. The buffered capping theorem and its
sources carry the upstream license reproduced in `DifferentialGeometry-LICENSE.txt`.
-/

noncomputable section
open Set Function Manifold
open DifferentialGeometry DifferentialGeometry.Topology
open DifferentialGeometry.Geometry.Neck DifferentialGeometry.Topology.ThreeManifold.Surgery
open DifferentialGeometry.PDE.RicciFlow.Surgery.Topology
open DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.ParallelFiberGeometry

private abbrev CircleSphere := Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1
private abbrev SectionSphere := Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1
private abbrev Line := EuclideanSpace ℝ (Fin 1)
private abbrev IC := (𝓡 2).prod 𝓘(ℝ)
private local instance : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 1 + 1) := ⟨by simp⟩

private def coord : Line ≃L[ℝ] ℝ := PiLp.equivOfUnique 2 ℝ (fun _ : Fin 1 => ℝ)

private theorem norm_coord (t : ℝ) : ‖coord.symm t‖ = |t| := by
  have h : coord.symm t = EuclideanSpace.single (0 : Fin 1) t := by
    ext i
    fin_cases i
    simp [coord]
  rw [h]
  exact (PiLp.norm_single 2 (fun _ : Fin 1 => ℝ) 0 t).trans (Real.norm_eq_abs t)

private def arc (p : CircleSphere) (t : ℝ) : CircleSphere :=
  (stereographic' 1 (-p)).symm (coord.symm t)

private theorem arc_local (p : CircleSphere) : IsLocalDiffeomorph 𝓘(ℝ) (𝓡 1) ∞ (arc p) :=
  isLocalDiffeomorph_comp (Manifold.stereographicInverse_isLocalDiffeomorph (-p))
    coord.symm.toDiffeomorph.isLocalDiffeomorph

private theorem arc_inj (p : CircleSphere) : Injective (arc p) :=
  ((stereographic' 1 (-p)).symm.isOpenEmbedding (by simp)).injective.comp coord.symm.injective

private theorem arc_zero (p : CircleSphere) : arc p 0 = p := by
  simp [arc, Manifold.stereographic_symm_zero]

private theorem arc_ne_pole (p : CircleSphere) (t : ℝ) : arc p t ≠ -p := by
  have h := (stereographic' 1 (-p)).map_target (show coord.symm t ∈ _ by simp)
  simpa only [stereographic'_source, mem_compl_iff, mem_singleton_iff, arc] using h

private theorem arc_neg (p : CircleSphere) (t : ℝ) (h : t ≠ 0) :
    -(arc p t) = arc p (-4 / t) := by
  have hc : coord.symm t ≠ 0 := fun e => h (coord.symm.map_eq_zero_iff.mp e)
  rw [arc, ← Manifold.stereographicInverse_antipodal (-p) (coord.symm t) hc, norm_coord]
  apply congrArg (stereographic' 1 (-p)).symm
  rw [← map_smul]
  congr 1
  rw [smul_eq_mul, sq_abs]
  field_simp

private def affine (a b : ℝ) (ha : a ≠ 0) : ℝ ≃ₘ[ℝ] ℝ where
  toFun t := a * t + b
  invFun t := (t - b) / a
  left_inv t := by field_simp; ring
  right_inv t := by field_simp; ring
  contMDiff_toFun := (contMDiff_const.mul contMDiff_id).add contMDiff_const
  contMDiff_invFun := by
    change ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ (fun t : ℝ => (t - b) / a)
    simp only [div_eq_mul_inv]
    exact (contMDiff_id.sub contMDiff_const).mul contMDiff_const

private def tubeArc (p : CircleSphere) (edge : Bool) (t : ℝ) : CircleSphere :=
  if edge then -(arc p (t / 2)) else arc p (t / 2)

private theorem tubeArc_local (p : CircleSphere) (edge : Bool) :
    IsLocalDiffeomorph 𝓘(ℝ) (𝓡 1) ∞ (tubeArc p edge) := by
  have a : IsLocalDiffeomorph 𝓘(ℝ) 𝓘(ℝ) ∞ (fun t : ℝ => t / 2) := by
    convert (affine (1 / 2) 0 (by norm_num)).isLocalDiffeomorph using 2 with t
    change t / 2 = 1 / 2 * t + 0
    ring
  cases edge
  · exact isLocalDiffeomorph_comp (arc_local p) a
  · have b : IsLocalDiffeomorph 𝓘(ℝ) (𝓡 1) ∞ (arc p ∘ (fun t : ℝ => t/2)) :=
      isLocalDiffeomorph_comp (arc_local p) a
    exact isLocalDiffeomorph_comp Manifold.sphereAntipodalDiffeomorph.isLocalDiffeomorph b

private abbrev CircleMap := CircleSphere ≃ₘ⟮𝓡 1, 𝓡 1⟯ CircleSphere

private def ambient (F : CircleMap) : SphereTwoTimesCircle ≃ₘ⟮(𝓡 2).prod (𝓡 1), 𝓡 3⟯
    sphereTwoTimesCircleLift.Carrier :=
  ((Diffeomorph.refl (𝓡 2) SectionSphere ∞).prodCongr F).trans sphereTwoTimesCircleModelCopy.equiv

private def productMap (F : CircleMap) (g : ℝ → CircleSphere) (q : SectionSphere × ℝ) :
    sphereTwoTimesCircleLift.Carrier := ambient F (q.1, g q.2)

private theorem productMap_local (F : CircleMap) {g : ℝ → CircleSphere}
    (hc : IsLocalDiffeomorph 𝓘(ℝ) (𝓡 1) ∞ g) :
    IsLocalDiffeomorph IC (𝓡 3) ∞ (productMap F g) := by
  apply isLocalDiffeomorph_comp (ambient F).isLocalDiffeomorph
  rintro ⟨x,t⟩
  obtain ⟨e, ht, he⟩ := hc t
  let d := (Diffeomorph.refl (𝓡 2) SectionSphere ∞).toPartialDiffeomorph
  let pair : PartialDiffeomorph IC ((𝓡 2).prod (𝓡 1)) (SectionSphere × ℝ)
      SphereTwoTimesCircle ∞ := {
    toPartialEquiv := d.toPartialEquiv.prod e.toPartialEquiv
    open_source := d.open_source.prod e.open_source
    open_target := d.open_target.prod e.open_target
    contMDiffOn_toFun := d.contMDiffOn_toFun.prodMap e.contMDiffOn_toFun
    contMDiffOn_invFun := d.contMDiffOn_invFun.prodMap e.contMDiffOn_invFun }
  exact ⟨pair, ⟨mem_univ _, ht⟩, fun _ hz => Prod.ext rfl (he hz.2)⟩

private theorem productMap_inj (F : CircleMap) {g : ℝ → CircleSphere} (hg : Injective g) :
    Injective (productMap F g) := by
  intro v w h
  have e := (ambient F).injective h
  exact Prod.ext (congrArg (fun x : SphereTwoTimesCircle => x.1) e)
    (hg (congrArg (fun x : SphereTwoTimesCircle => x.2) e))

private def tubeChart (F : CircleMap) (p : CircleSphere) (edge : Bool)
    (u : bufferedCylinder (1 / 2)) :
    sphereTwoTimesCircleLift.Carrier := productMap F (tubeArc p edge) u.val

private theorem tubeChart_local (F : CircleMap) (p : CircleSphere) (e : Bool) :
    IsLocalDiffeomorph IC (𝓡 3) ∞ (tubeChart F p e) :=
  isLocalDiffeomorph_comp (productMap_local F (tubeArc_local p e))
    (isLocalDiffeomorph_subtype_val (bufferedCylinder (1 / 2)))

private theorem tubeChart_open (F : CircleMap) (p : CircleSphere) (e : Bool) :
    _root_.Topology.IsOpenEmbedding (tubeChart F p e) := by
  apply _root_.Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap
    (tubeChart_local F p e).contMDiff.continuous _ (tubeChart_local F p e).isOpenMap
  apply (productMap_inj F (g := tubeArc p e) ?_).comp Subtype.val_injective
  intro t u h
  cases e <;> simp only [tubeArc, Bool.false_eq_true, ite_false, ite_true, neg_inj] at h
  all_goals linarith [arc_inj p h]

private theorem tubeChart_disjoint (F : CircleMap) (p : CircleSphere) :
    Pairwise fun i j => Disjoint (range (tubeChart F p i)) (range (tubeChart F p j)) := by
  have hd : Disjoint (range (tubeChart F p false)) (range (tubeChart F p true)) := by
    apply Set.disjoint_left.mpr
    rintro _ ⟨x, rfl⟩ ⟨y, hy⟩
    have e : -(arc p (y.val.2 / 2)) = arc p (x.val.2 / 2) :=
      congrArg Prod.snd ((ambient F).injective hy)
    have bounds (w : bufferedCylinder (1 / 2)) : |w.val.2| < 3 := by
      have hw := w.property
      change w.val.2 ∈ Ioo (-(1 / 2 : ℝ)⁻¹ - 1) ((1 / 2 : ℝ)⁻¹ + 1) at hw
      norm_num at hw
      exact abs_lt.mpr hw
    by_cases hz : y.val.2 / 2 = 0
    · rw [hz, arc_zero] at e
      exact arc_ne_pole p _ e.symm
    · rw [arc_neg p _ hz] at e
      have h := (div_eq_iff hz).mp (arc_inj p e)
      have hprod := congrArg abs h
      rw [abs_mul, abs_div, abs_div] at hprod
      norm_num at hprod
      nlinarith [mul_lt_mul_of_nonneg (bounds x) (bounds y) (abs_nonneg _) (abs_nonneg _)]
  intro i j h
  cases i <;> cases j <;> first | exact (h rfl).elim | exact hd | exact hd.symm

private theorem pair_cut_of_smoothOrientation {X : Type} [TopologicalSpace X]
    [T2Space X] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) X] [IsManifold (𝓡 3) ∞ X]
    [CompactSpace X] (o : Topology.Manifold.SmoothOrientation (𝓡 3) X)
    (f : Bool → bufferedCylinder (1 / 2) → X) (hf : ∀ e, _root_.Topology.IsOpenEmbedding (f e))
    (hd : Pairwise fun i j => Disjoint (range (f i)) (range (f j)))
    (hs : ∀ e, IsLocalDiffeomorph IC (𝓡 3) ∞ (f e)) :
    ∃ (Q : ClosedOrientedManifold 3)
      (cut : SphericalCutCapTransition
        (OrientedThreeStage.ofSmoothOrientation X o).toClosedOrientedManifold Q)
      (edges : Bool ≃ cut.tubes.Index), ∀ e u, cut.tubes.tube (edges e) u =
        originalTubularMap (by norm_num) (by norm_num) (f e) u := by
  let : Nonempty X := ⟨f false (cylinderCenter _ (by norm_num))⟩
  obtain ⟨oQ, oRet, oDisc, A, B, att, hboundary, -, -, Y, hY, hrev⟩ :=
    exists_smoothCutCapTransition_boundaryFrameReversing_of_buffered_finite_caps
      (δ := fun _ => (1 / 2 : ℝ)) (L := 1) one_pos (fun _ => by norm_num) (fun _ => by norm_num)
      f hf hd hs Set.univ o (Or.inl ⟨false⟩)
  cases Y
  dsimp only at hY
  subst hY
  let cut := SphericalCutCapTransition.ofSmoothCutCapTransition _
    (SmoothCutCapTransition.toSmoothCutCapCompletion _ hrev)
  exact ⟨_, cut, Equiv.refl Bool, fun _ _ => rfl⟩

private theorem pair_cut (M : ClosedOrientedManifold.{0} 3)
    (f : Bool → bufferedCylinder (1 / 2) → M.Carrier)
    (hf : ∀ e, _root_.Topology.IsOpenEmbedding (f e))
    (hd : Pairwise fun i j => Disjoint (range (f i)) (range (f j)))
    (hs : ∀ e, IsLocalDiffeomorph IC (𝓡 3) ∞ (f e)) :
    ∃ (Q : ClosedOrientedManifold 3) (cut : SphericalCutCapTransition M Q)
      (edges : Bool ≃ cut.tubes.Index), ∀ e u, cut.tubes.tube (edges e) u =
        originalTubularMap (by norm_num) (by norm_num) (f e) u := by
  revert f
  let P := OrientedThreeStage.ofClosedOrientedManifold M
  have h := congrArg OrientedThreeStage.toClosedOrientedManifold
    (OrientedThreeStage.ofSmoothOrientation_smoothOrientation P)
  rw [← h.trans (OrientedThreeStage.ofClosedOrientedManifold_toClosedOrientedManifold M)]
  exact fun f hf hd hs => pair_cut_of_smoothOrientation _ f hf hd hs



private theorem arc_neg_eq_iff (p : CircleSphere) (t r : ℝ) :
    -(arc p t) = arc p r ↔ r * t = -4 := by
  by_cases ht : t = 0
  · subst t
    rw [arc_zero]
    exact iff_of_false (fun h => arc_ne_pole p r h.symm) (by norm_num)
  rw [arc_neg p t ht, (arc_inj p).eq_iff]
  exact ⟨fun h => ((div_eq_iff ht).mp h).symm, fun h => (div_eq_iff ht).mpr h.symm⟩

private def stripInterval (side : Bool) : Set ℝ :=
  if side then Icc (1 / 2) 8 else Icc (-8) (-1 / 2)

private def strip (F : CircleMap) (p : CircleSphere) (side : Bool) :
    Set sphereTwoTimesCircleLift.Carrier :=
  productMap F (arc p) '' (univ ×ˢ stripInterval side)

private theorem strip_mem (F : CircleMap) (p : CircleSphere) (side : Bool)
    (z : SectionSphere) (r : ℝ) :
    ambient F (z, arc p r) ∈ strip F p side ↔ r ∈ stripInterval side := by
  change productMap F (arc p) (z,r) ∈ productMap F (arc p) '' (univ ×ˢ stripInterval side) ↔ _
  rw [(productMap_inj F (arc_inj p)).mem_set_image]
  exact and_iff_right (mem_univ z)

private theorem strip_disjoint (F : CircleMap) (p : CircleSphere) (s : Bool) :
    Disjoint (strip F p s) (strip F p (!s)) := by
  apply Set.disjoint_left.mpr
  rintro _ ⟨⟨z,r⟩, ⟨_, hr⟩, rfl⟩ h
  have hr' := (strip_mem F p (!s) z r).mp h
  cases s <;> simp [stripInterval] at hr hr' <;> linarith [hr.1, hr.2, hr'.1, hr'.2]

private theorem strip_compact (F : CircleMap) (p : CircleSphere) (s : Bool) :
    IsCompact (strip F p s) := by
  have h : IsCompact (stripInterval s) := by cases s <;> exact isCompact_Icc
  exact (isCompact_univ.prod h).image ((productMap_local F (arc_local p)).contMDiff.continuous)

private theorem strip_preconnected (F : CircleMap) (p : CircleSphere) (s : Bool) :
    IsPreconnected (strip F p s) := by
  let : ConnectedSpace SectionSphere := isConnected_iff_connectedSpace.mp
    (isConnected_sphere (Module.one_lt_rank_of_one_lt_finrank (by simp))
      (0 : EuclideanSpace ℝ (Fin 3)) (by norm_num))
  have h : IsPreconnected (stripInterval s) := by cases s <;> exact isPreconnected_Icc
  exact (isPreconnected_univ.prod h).image _
    (productMap_local F (arc_local p)).contMDiff.continuous.continuousOn

private abbrev Cut {Q : ClosedOrientedManifold.{0} 3} :=
  SphericalCutCapTransition sphereTwoTimesCircleLift.toClosedOrientedManifold Q

private def HasTubes {Q : ClosedOrientedManifold.{0} 3} (F : CircleMap) (p : CircleSphere)
    (cut : Cut (Q := Q)) (edges : Bool ≃ cut.tubes.Index) : Prop :=
  ∀ e u, cut.tubes.tube (edges e) u = productMap F (tubeArc p e) (u.1, u.2.val)

section
variable {Q : ClosedOrientedManifold.{0} 3} {F : CircleMap} {p : CircleSphere}
  {cut : Cut (Q := Q)} {edges : Bool ≃ cut.tubes.Index} (ht : HasTubes F p cut edges)

include ht

private theorem band_iff (e : Bool) (z : SectionSphere) (v : CircleSphere) :
    ambient F (z,v) ∈ cut.tubes.removedBand (edges e) ↔
      ∃ t ∈ Ioo (-1 : ℝ) 1, tubeArc p e t = v := by
  constructor
  · rintro ⟨⟨w,t⟩, h, he⟩
    rw [ht] at he
    exact ⟨t.val, h, congrArg Prod.snd ((ambient F).injective he)⟩
  · rintro ⟨t, h, rfl⟩
    refine ⟨(z, ⟨t, ⟨by linarith [h.1], by linarith [h.2]⟩⟩), h, ht _ _⟩

private theorem exactly_two_bands (z : SectionSphere) (v : CircleSphere) :
    ambient F (z,v) ∈ cut.tubes.core ↔
      ∀ e : Bool, ¬∃ t ∈ Ioo (-1 : ℝ) 1, tubeArc p e t = v := by
  constructor
  · intro h e hy
    exact h (mem_iUnion.mpr ⟨edges e, (band_iff ht e z v).mpr hy⟩)
  · intro h hy
    obtain ⟨a, ha⟩ := mem_iUnion.mp hy
    obtain ⟨e, rfl⟩ := edges.surjective a
    exact h e ((band_iff ht e z v).mp ha)

omit ht in
private theorem first_band (p : CircleSphere) (r : ℝ) :
    (∃ t ∈ Ioo (-1 : ℝ) 1, tubeArc p false t = arc p r) ↔ |r| < 1 / 2 := by
  constructor
  · rintro ⟨t, h, he⟩
    have e := arc_inj p he
    apply abs_lt.mpr
    change t / 2 = r at e
    constructor <;> linarith [h.1, h.2]
  · intro h
    exact ⟨2*r, ⟨by linarith [(abs_lt.mp h).1], by linarith [(abs_lt.mp h).2]⟩,
      congrArg (arc p) (by ring : 2*r/2 = r)⟩

omit ht in
private theorem second_band (p : CircleSphere) (r : ℝ) :
    (∃ t ∈ Ioo (-1 : ℝ) 1, tubeArc p true t = arc p r) ↔ 8 < |r| := by
  constructor
  · rintro ⟨t, h, he⟩
    have e := (arc_neg_eq_iff p (t/2) r).mp he
    have hprod := congrArg abs e
    rw [abs_mul, abs_div] at hprod
    norm_num at hprod
    nlinarith [mul_lt_mul_of_pos_left (abs_lt.mpr h) (show 0 < |r| by
      apply abs_pos.mpr
      intro hr
      simp [hr] at e)]
  · intro h
    have hr : r ≠ 0 := by intro e; norm_num [e] at h
    refine ⟨-8/r, abs_lt.mp ?_, (arc_neg_eq_iff p _ _).mpr (by field_simp; ring)⟩
    rw [abs_div, div_lt_one (by positivity : 0 < |r|)]
    norm_num
    exact h

private theorem core_eq_strips (s : Bool) :
    cut.tubes.core = strip F p s ∪ strip F p (!s) := by
  have order : strip F p s ∪ strip F p (!s) = strip F p false ∪ strip F p true := by
    cases s
    · rfl
    · exact union_comm _ _
  rw [order]
  ext x
  obtain ⟨⟨z,v⟩, rfl⟩ := (ambient F).surjective x
  by_cases hp : v = -p
  · subst v
    have hnot : ambient F (z, -p) ∉ cut.tubes.core := by
      intro h
      exact ((exactly_two_bands ht z (-p)).mp h true) ⟨0, by norm_num, by simp [tubeArc, arc_zero]⟩
    have excluded (s : Bool) : ambient F (z, -p) ∉ strip F p s := by
      rintro ⟨⟨w,r⟩, _, h⟩
      exact arc_ne_pole p r (congrArg Prod.snd ((ambient F).injective h))
    exact iff_of_false hnot (fun h => h.elim (excluded false) (excluded true))
  · have hv : v ∈ (stereographic' 1 (-p)).source := by simpa using hp
    let r := coord (stereographic' 1 (-p) v)
    have he : arc p r = v := by
      unfold arc r
      rw [coord.symm_apply_apply]
      exact (stereographic' 1 (-p)).left_inv hv
    change ambient F (z,v) ∈ cut.tubes.core ↔ ambient F (z,v) ∈ _
    rw [← he, exactly_two_bands ht, Bool.forall_bool, first_band, second_band, mem_union, strip_mem,
      strip_mem, not_lt, not_lt]
    change _ ↔ r ∈ Icc (-8 : ℝ) (-1 / 2) ∨ r ∈ Icc (1 / 2 : ℝ) 8
    simp only [abs_le, mem_Icc, le_abs']
    grind (splits := 10)

private theorem boundary_strip_iff (e s t : Bool) (z : SectionSphere) :
    (cut.tubes.boundarySphere (edges e,s) z) ∈ strip F p t ↔ (if e then !s else s) = t := by
  change cut.tubes.tube (edges e) (z, SphericalTubeSystem.boundaryLevel s) ∈ _ ↔ _
  rw [ht]
  cases e <;> cases s
  · change ambient F (z, arc p (-1 / 2)) ∈ _ ↔ _
    rw [strip_mem]
    cases t <;> norm_num [stripInterval]
  · change ambient F (z, arc p (1 / 2)) ∈ _ ↔ _
    rw [strip_mem]
    cases t <;> norm_num [stripInterval]
  · change ambient F (z, -(arc p (-1 / 2))) ∈ _ ↔ _
    rw [arc_neg p _ (by norm_num), strip_mem]
    cases t <;> norm_num [stripInterval]
  · change ambient F (z, -(arc p (1 / 2))) ∈ _ ↔ _
    rw [arc_neg p _ (by norm_num), strip_mem]
    cases t <;> norm_num [stripInterval]

private theorem component_strip (s : Bool) :
    Subtype.val '' connectedComponent (cut.tubes.coreBoundarySphere (edges false,s)
      sphereBasePoint) =
      strip F p s := by
  let x := cut.tubes.coreBoundarySphere (edges false,s) sphereBasePoint
  let U := (Subtype.val : cut.tubes.core → _) ⁻¹' strip F p s
  have hx : x ∈ U := (boundary_strip_iff ht false s s sphereBasePoint).mpr rfl
  have hcover := core_eq_strips ht s
  have hcomp : Uᶜ = (Subtype.val : cut.tubes.core → _) ⁻¹' strip F p (!s) := by
    ext y
    change (y.val ∉ strip F p s) ↔ y.val ∈ strip F p (!s)
    have mem : y.val ∈ strip F p s ∪ strip F p (!s) := by rw [← hcover]; exact y.property
    exact ⟨fun h => mem.resolve_left h, fun h h' =>
      Set.disjoint_left.mp (strip_disjoint F p s) h' h⟩
  have hcl : IsClopen U := ⟨(strip_compact F p s).isClosed.preimage continuous_subtype_val,
    isClosed_compl_iff.mp
      (hcomp ▸ (strip_compact F p (!s)).isClosed.preimage continuous_subtype_val)⟩
  apply Subset.antisymm
  · rintro _ ⟨u, hu, rfl⟩
    exact hcl.connectedComponent_subset hx hu
  · rw [← connectedComponentIn_eq_image x.property]
    exact (strip_preconnected F p s).subset_connectedComponentIn hx
      (by rw [hcover]; exact subset_union_left)

private theorem in_strip_iff {s : Bool} (v : cut.tubes.core) :
    v.val ∈ strip F p s ↔
      ConnectedComponents.mk v =
        ConnectedComponents.mk (cut.tubes.coreBoundarySphere (edges false,s) sphereBasePoint) := by
  rw [← component_strip ht s, Subtype.coe_injective.mem_set_image]
  constructor
  · intro h
    exact ConnectedComponents.coe_eq_coe'.mpr h
  · intro h
    exact ConnectedComponents.coe_eq_coe'.mp h

private theorem opposite_ends (s : Bool) :
    cut.cutCapVertex (edges true) (!s) = cut.cutCapVertex (edges false) s := by
  change cut.capping.componentMap
      (ConnectedComponents.mk (cut.tubes.coreBoundarySphere (edges true,!s) sphereBasePoint)) =
    cut.capping.componentMap
      (ConnectedComponents.mk (cut.tubes.coreBoundarySphere (edges false,s) sphereBasePoint))
  apply congrArg cut.capping.componentMap
  apply (in_strip_iff ht _).mp
  exact (boundary_strip_iff ht true (!s) s _).mpr (by cases s <;> rfl)

private theorem distinct_ends :
    cut.cutCapVertex (edges false) false ≠ cut.cutCapVertex (edges false) true := by
  intro h
  change cut.capping.componentMap
      (ConnectedComponents.mk (cut.tubes.coreBoundarySphere (edges false,false) sphereBasePoint)) =
    cut.capping.componentMap
      (ConnectedComponents.mk (cut.tubes.coreBoundarySphere (edges false, true)
        sphereBasePoint)) at h
  have e := cut.capping.rfs_cap_component_bijection.injective h
  have hs := (in_strip_iff ht _).mpr e
  exact Bool.false_ne_true ((boundary_strip_iff ht false false true _).mp hs)

private theorem all_vertices :
    Surjective (fun s => cut.cutCapVertex (edges false) s) := by
  intro v
  obtain ⟨x,rfl⟩ := cut.capping.component_meets_core v
  have mem : x.val ∈ strip F p false ∪ strip F p (!false) := by
    rw [← core_eq_strips ht false]
    exact x.property
  rcases mem with h | h
  · exact ⟨false, congrArg cut.capping.componentMap ((in_strip_iff ht x).mp h).symm⟩
  · exact ⟨true, congrArg cut.capping.componentMap ((in_strip_iff ht x).mp h).symm⟩

/-- The unit interval parametrizes a retained strip from the first neck to the second.
The negative strip is traversed from −1 / 2 to −8. -/
private def stripParam (s : Bool) : ℝ ≃ₘ[ℝ] ℝ :=
  if s then affine (15/2) (1 / 2) (by norm_num) else affine (-15/2) (-1 / 2) (by norm_num)

omit ht in
private theorem stripParam_image (s : Bool) :
    stripParam s '' Icc (0 : ℝ) 1 = stripInterval s := by
  ext r
  cases s
  · change (∃ t ∈ Icc (0 : ℝ) 1, -15/2*t + -1 / 2 = r) ↔ r ∈ Icc (-8 : ℝ) (-1 / 2)
    constructor
    · rintro ⟨t, ⟨hl, hu⟩, rfl⟩
      constructor <;> linarith
    · rintro ⟨hl, hu⟩
      exact ⟨(-2*r-1)/15, ⟨by linarith, by linarith⟩, by ring⟩
  · change (∃ t ∈ Icc (0 : ℝ) 1, 15/2*t + 1 / 2 = r) ↔ r ∈ Icc (1 / 2 : ℝ) 8
    constructor
    · rintro ⟨t, ⟨hl, hu⟩, rfl⟩
      constructor <;> linarith
    · rintro ⟨hl, hu⟩
      exact ⟨(2*r-1)/15, ⟨by linarith, by linarith⟩, by ring⟩

private theorem cylinder_standard (s : Bool) :
    isPoincareStandard (cut.capped.component (cut.cutCapVertex (edges false) s)).Carrier := by
  let x := cut.tubes.coreBoundarySphere (edges false, s) sphereBasePoint
  let g := arc p ∘ stripParam s
  have hf := productMap_local F (g := g) (isLocalDiffeomorph_comp
    (arc_local p) (stripParam s).isLocalDiffeomorph)
  let U := partialDiffeomorphOfInjectiveLocalDiffeomorph (productMap F g) hf
    (productMap_inj F ((arc_inj p).comp (stripParam s).injective))
  have hU : (univ : Set SectionSphere) ×ˢ Icc (0 : ℝ) 1 ⊆ U.source := by
    rw [partialDiffeomorphOfInjectiveLocalDiffeomorph_source]
    exact subset_univ _
  have hcore : U '' ((univ : Set SectionSphere) ×ˢ Icc (0 : ℝ) 1) =
      Subtype.val '' connectedComponent x := by
    rw [component_strip ht s]
    change (productMap F (arc p) ∘ Prod.map id (stripParam s)) '' _ = _
    rw [image_comp, prodMap_image_prod, image_id, stripParam_image]
    rfl
  apply cut.capping.isPoincareStandard_component_of_cylindrical_core
    x U hU hcore (edges false, s) (edges true, !s)
  · intro z
    change productMap F g (z, 0) = cut.tubes.tube (edges false) _
    rw [ht]
    apply congrArg (fun v => ambient F (z, v))
    cases s <;> apply congrArg (arc p)
    · change (-15/2 : ℝ) * 0 + -1 / 2 = -1 / 2
      norm_num
    · change (15/2 : ℝ) * 0 + 1 / 2 = 1 / 2
      norm_num
  · intro z
    change productMap F g (z, 1) = cut.tubes.tube (edges true) _
    rw [ht]
    apply congrArg (fun v => ambient F (z, v))
    cases s <;> symm <;> apply (arc_neg_eq_iff p _ _).mpr
    · change ((-15/2 : ℝ) * 1 + -1 / 2) * (1 / 2) = -4
      norm_num
    · change ((15/2 : ℝ) * 1 + 1 / 2) * (-1 / 2) = -4
      norm_num
  · rintro ⟨a,t⟩ ⟨z,hz⟩
    obtain ⟨e, rfl⟩ := edges.surjective a
    have hv : cut.tubes.boundarySphere (edges e, t) z ∈ strip F p s := by
      rw [← component_strip ht s]
      exact ⟨_, hz, rfl⟩
    have he := (boundary_strip_iff ht e t s z).mp hv
    cases e <;> cases t <;> cases s <;> simp_all

end

/-- Cut the sphere product simultaneously along the two fibers parametrized by
`F p` and `F (-p)`. Each neck joins the same two distinct capped components.
Each such component has the standard presentation obtained by capping a cylinder. -/
theorem exists_parallel_fiber_cut
    (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)
    (F : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ≃ₘ⟮𝓡 1, 𝓡 1⟯
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    ∃ (Q : ClosedOrientedManifold.{0} 3)
      (cut : SphericalCutCapTransition sphereTwoTimesCircleLift.toClosedOrientedManifold Q)
      (edges : Bool ≃ cut.tubes.Index),
      (∀ e z, cut.tubes.tube (edges e) (z, ⟨0, by norm_num, by norm_num⟩) =
        sphereTwoTimesCircleModelCopy.equiv (z, F (if e then -p else p))) ∧
      cut.cutCapVertex (edges false) false ≠ cut.cutCapVertex (edges false) true ∧
      (∀ s, cut.cutCapVertex (edges true) (!s) = cut.cutCapVertex (edges false) s) ∧
      Surjective (fun s => cut.cutCapVertex (edges false) s) ∧
      ∀ s, isPoincareStandard
        (cut.capped.component (cut.cutCapVertex (edges false) s)).Carrier := by
  obtain ⟨Q, cut, edges, ht⟩ := pair_cut sphereTwoTimesCircleLift.toClosedOrientedManifold
    (tubeChart F p) (tubeChart_open F p) (tubeChart_disjoint F p) (tubeChart_local F p)
  have h : HasTubes F p cut edges := ht
  refine ⟨Q, cut, edges, ?_, distinct_ends h, opposite_ends h, all_vertices h, cylinder_standard h⟩
  intro e z
  rw [h]
  change sphereTwoTimesCircleModelCopy.equiv (z, F (tubeArc p e (0 : ℝ))) = _
  cases e <;> simp [tubeArc, arc_zero]

end DifferentialGeometry.Topology.ParallelFiberGeometry

end

end

section

/-!
# Restoring the two parallel sphere fibers
-/

open scoped Manifold ContDiff

namespace DifferentialGeometry.Topology.ParallelFiberCuts

/-- Cut the sphere product at two distinct points of the circle. The first pair of
cap balls lies on the two different capped spheres. Restoring that pair carries
the second pair onto one sphere, where its self-attachment adds a single handle. -/
theorem recover_two_parallel_fiber_cuts
    (p q : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) (distinct : p ≠ q) :
    ∃ (Q : ClosedOrientedManifold.{0} 3)
      (cut : SphericalCutCapTransition sphereTwoTimesCircleLift.toClosedOrientedManifold Q)
      (neck : Bool ≃ cut.tubes.Index),
      (∀ e z, cut.tubes.tube (neck e) (z, ⟨0, by norm_num, by norm_num⟩) =
        sphereTwoTimesCircleModelCopy.equiv (z, if e then q else p)) ∧
      let vertex := fun s => cut.cutCapVertex (neck false) s
      Function.Bijective vertex ∧
      (∀ s, Nonempty (ClosedOrientedManifold.OrientedDiffeomorph
        (cut.capped.component (vertex s)).toClosedOrientedManifold
        standardThreeSphereLift.{0}.toClosedOrientedManifold)) ∧
      ∃ (atLeft : cut.cutCapVertex (neck true) true = vertex false)
        (atRight : cut.cutCapVertex (neck true) false = vertex true),
        Nonempty (cut.ParallelNeckRestoration (neck false) (neck true) true atLeft atRight) := by
  obtain ⟨F, fixFirst, moveSecond⟩ := Manifold.exists_sphereDiffeomorph_fixing_pole
    (n := 1) p (-p) q (ne_neg_of_mem_unit_sphere ℝ p).symm distinct.symm
  obtain ⟨Q, cut, neck, centers, separate, crossed, exhaustive, standard⟩ :=
    ParallelFiberGeometry.exists_parallel_fiber_cut p F
  let vertex := fun s => cut.cutCapVertex (neck false) s
  have labels : Function.Bijective vertex := by
    refine ⟨?_, exhaustive⟩
    intro a b h
    cases a <;> cases b
    · rfl
    · exact (separate h).elim
    · exact (separate h.symm).elim
    · rfl
  have oneCycle : Nat.card cut.tubes.Index + 1 -
      Nat.card (ConnectedComponents cut.capped.Carrier) = 1 := by
    rw [Nat.card_congr neck.symm, Nat.card_congr (Equiv.ofBijective vertex labels).symm]
    omega
  have caps (s : Bool) : Nonempty (ClosedOrientedManifold.OrientedDiffeomorph
      (cut.capped.component (vertex s)).toClosedOrientedManifold
      standardThreeSphereLift.{0}.toClosedOrientedManifold) := by
    let := cut.simplyConnectedSpace_cap_of_product_one_cycle oneCycle (vertex s)
    exact nonempty_orientedDiffeomorph_standardThreeSphere_of_diffeomorph _
      (exists_diffeomorph_standardThreeSphere_of_isPoincareStandard (standard s))
  refine ⟨Q, cut, neck, ?_, labels, caps, crossed false, crossed true, ?_⟩
  · intro e z
    cases e
    · simpa [fixFirst] using centers false z
    · simpa [moveSecond] using centers true z
  · exact cut.restore_parallel_necks (neck false) (neck true)
      (fun h => Bool.false_ne_true (neck.injective h).symm) separate true
      (crossed false) (crossed true) caps

/-- Both orders of restoration use the same two fiber necks, capped spheres, and
four marked balls. In each order the unused pair survives on the joined sphere. -/
theorem restore_parallel_fibers_in_either_order
    (p q : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) (distinct : p ≠ q) :
    ∃ (Q : ClosedOrientedManifold.{0} 3)
      (cut : SphericalCutCapTransition sphereTwoTimesCircleLift.toClosedOrientedManifold Q)
      (neck : Bool ≃ cut.tubes.Index),
      (∀ e z, cut.tubes.tube (neck e) (z, ⟨0, by norm_num, by norm_num⟩) =
        sphereTwoTimesCircleModelCopy.equiv (z, if e then q else p)) ∧
      let vertex := fun s => cut.cutCapVertex (neck false) s
      Function.Bijective vertex ∧
      (∀ s, Nonempty (ClosedOrientedManifold.OrientedDiffeomorph
        (cut.capped.component (vertex s)).toClosedOrientedManifold
        standardThreeSphereLift.{0}.toClosedOrientedManifold)) ∧
      ∃ (atLeft : cut.cutCapVertex (neck true) true = vertex false)
        (atRight : cut.cutCapVertex (neck true) false = vertex true),
        Nonempty (cut.ParallelNeckRestoration (neck false) (neck true) true atLeft atRight) ∧
        Nonempty (cut.ParallelNeckRestoration (neck true) (neck false) true
          atRight.symm atLeft.symm) := by
  obtain ⟨Q, cut, neck, centers, vertices, spheres, atLeft, atRight, pFirst⟩ :=
    recover_two_parallel_fiber_cuts p q distinct
  refine ⟨Q, cut, neck, centers, vertices, spheres, atLeft, atRight, pFirst, ?_⟩
  -- The two q ends are on opposite capped spheres, in the reverse order of the p ends.
  have separate : cut.cutCapVertex (neck true) false ≠ cut.cutCapVertex (neck true) true := by
    rw [atRight, atLeft]
    exact fun h => Bool.false_ne_true (vertices.injective h.symm)
  -- Restoring q transports the two marked p balls into this connected sum.
  apply cut.restore_parallel_necks (neck true) (neck false)
    (fun h => Bool.false_ne_true (neck.injective h)) separate true atRight.symm atLeft.symm
  intro s
  cases s
  · rw [atRight]
    exact spheres true
  · rw [atLeft]
    exact spheres false

end DifferentialGeometry.Topology.ParallelFiberCuts

end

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
