/-
Copyright (c) 2026 The DifferentialGeometry contributors and Bennett Chow. All rights reserved.
Authors: The DifferentialGeometry contributors, Bennett Chow (Codex-assisted)

Chapter 14 of the Ricci Flow Stacks Project. Save beside lakefile.toml in
DifferentialGeometry revision bafefb7ce5ce7e40417641d67e6e95727b7bba1f.
Run: lake lean FiniteExtinction.lean

The upstream notice and Apache License, Version 2.0, are at the end.
-/
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Extinction.Existence
import DifferentialGeometry.Topology.ThreeManifold.CutCapConnectedSumTopology
import DifferentialGeometry.Topology.VanKampen.FiniteConnectedSumFreeProduct
import DifferentialGeometry.Topology.Covering.Fiber.Equivalence
import DifferentialGeometry.Topology.Covering.Smooth.Manifold
import DifferentialGeometry.Topology.Homotopy.Map

/-!
# Finite fundamental group and finite extinction

The first two theorems give an essential three-dimensional homotopy class initially
and on each surviving component of a cut-cap trace. The last extracts the terminal
slice and cut-cap trace from the metric extinction theorem for simply connected data.
The extension of the surgery-time disk comparison to all finite fundamental groups
is given in the chapter's mathematical proof.

The compact-neighborhood argument adapts `Topology/FiberBundle/Compact.lean` to
covering maps. The component argument adapts the connected-sum presentation in
`Topology/ThreeManifold/CutCapConnectedSumTopology.lean` to finite fundamental groups.
The DifferentialGeometry contributors' source is distributed under Apache 2.0.
-/

noncomputable section

open Set Manifold DifferentialGeometry DifferentialGeometry.Topology
open DifferentialGeometry.Geometry.Riemannian.Topology
open DifferentialGeometry.PDE.RicciFlow.Surgery
open DifferentialGeometry.PDE.RicciFlow.Surgery.Topology
open scoped Manifold ContDiff Topology

namespace RicciFlow.Book.FiniteExtinction

/-- A finite-sheeted surjective cover of a compact Hausdorff space is compact.
Take finitely many compact neighborhoods inside evenly covered sets. -/
private theorem compact_of_finite_cover {E B : Type*} [TopologicalSpace E]
    [TopologicalSpace B] [CompactSpace B] [T2Space B] {p : E → B}
    (hp : IsCoveringMap p) (hs : Function.Surjective p)
    (hf : ∀ b, Finite (p ⁻¹' {b})) : CompactSpace E := by
  classical
  let (b : B) : Nonempty (p ⁻¹' {b}) := ⟨⟨(hs b).choose, (hs b).choose_spec⟩⟩
  let t (b : B) := (hp b).toTrivialization
  choose K hcompact hinterior hsub using fun b : B =>
    exists_compact_subset (t b).open_baseSet (hp b).mem_toTrivialization_baseSet
  have hpre (b : B) : IsCompact (p ⁻¹' K b) := by
    let : Finite (p ⁻¹' {b}) := hf b
    let F := (p ⁻¹' {b} : Set E)
    have hin : K b ×ˢ (univ : Set F) ⊆ (t b).target :=
      fun _ h => (t b).mem_target.mpr (hsub b h.1)
    have hc := ((hcompact b).prod (isCompact_univ (X := F))).image_of_continuousOn
      ((t b).toOpenPartialHomeomorph.continuousOn_symm.mono hin)
    convert hc using 1
    ext z
    constructor
    · intro hz
      have hs' : z ∈ (t b).source := (t b).mem_source.mpr (hsub b hz)
      have hzK : ((t b).toOpenPartialHomeomorph z).1 ∈ K b := by
        rw [(t b).proj_toFun z hs']
        exact hz
      exact ⟨t b z, ⟨hzK, mem_univ _⟩,
        (t b).toOpenPartialHomeomorph.left_inv hs'⟩
    · rintro ⟨⟨y, i⟩, ⟨hy, _⟩, rfl⟩
      change p ((t b).toOpenPartialHomeomorph.symm (y, i)) ∈ K b
      rwa [(t b).proj_symm_apply' (hsub b hy)]
  obtain ⟨s, _, hcover⟩ := isCompact_univ.elim_nhds_subcover K
    (fun b _ => mem_interior_iff_mem_nhds.mp (hinterior b))
  have hc := s.isCompact_biUnion fun b _ => hpre b
  have hall : (⋃ b ∈ s, p ⁻¹' K b) = univ := by
    apply eq_univ_of_forall
    intro z
    simpa only [mem_iUnion, mem_preimage] using hcover (mem_univ (p z))
  exact ⟨hall ▸ hc⟩

/-- A covering map detects based homotopies of three-cubes. The zero vertex
provides the common point on the boundary required by homotopy lifting. -/
private theorem injective_pi_three_of_cover {E B : Type*} [TopologicalSpace E]
    [TopologicalSpace B] {p : E → B} (hp : IsCoveringMap p) (e : E) :
    Function.Injective (homotopyGroupMapHom (N := Fin 3) ⟨p, hp.continuous⟩ e) := by
  intro a b
  induction a using Quotient.inductionOn with | h f =>
    induction b using Quotient.inductionOn with | h g =>
      intro heq
      apply Quotient.sound
      have hzero : (0 : Fin 3 → unitInterval) ∈ Cube.boundary (Fin 3) := ⟨0, Or.inl rfl⟩
      exact (hp.homotopicRel_iff_comp ⟨0, hzero, (f.2 _ hzero).trans (g.2 _ hzero).symm⟩).mpr
        (Quotient.exact heq)

/-- A finite fundamental group gives an infinite-order class in `π₃(M, x)`.
Upstairs the orientation class has an infinite-order Hurewicz preimage. -/
theorem exists_infinite_order_pi_three (M : ClosedOrientedManifold 3)
    [ConnectedSpace M.Carrier] (x : M.Carrier) [Finite (FundamentalGroup M.Carrier x)] :
    ∃ a : HomotopyGroup (Fin 3) M.Carrier x, Function.Injective (fun n : ℤ => a ^ n) := by
  classical
  let : Inhabited M.Carrier := ⟨x⟩
  let : LocallyPathConnectedSpace M.Carrier := ChartedSpace.locallyPathConnectedSpace
    (EuclideanSpace ℝ (Fin 3)) M.Carrier
  let : PathConnectedSpace M.Carrier := PathConnectedSpace.of_locallyPathConnectedSpace
  let : SemilocallySimplyConnectedSpace M.Carrier := manifold_semilocallySimplyConnectedSpace
    (I := 𝓡 3)
  let p := (UniversalCover.proj : UniversalCover M.Carrier → M.Carrier)
  have hp : IsCoveringMap p := UniversalCover.proj_isCoveringMap
  have hs : Function.Surjective p := fun b =>
    ⟨⟨b, Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath x b)⟩, rfl⟩
  let : CompactSpace (UniversalCover M.Carrier) := compact_of_finite_cover hp hs fun b => by
    let : Finite (FundamentalGroup M.Carrier b) := Finite.of_equiv _
      (FundamentalGroup.fundamentalGroupMulEquivOfPathConnected x b).toEquiv
    let e : p ⁻¹' {b} := ⟨(hs b).choose, (hs b).choose_spec⟩
    exact Finite.of_equiv _ (UniversalCover.fibreEquivFundamentalGroup hp b e).symm
  obtain ⟨o⟩ :=
    DifferentialGeometry.Topology.Manifold.exists_manifoldOrientation_of_simply_connected
      (M := UniversalCover M.Carrier) (E := EuclideanSpace ℝ (Fin 3)) (n := 3) (by simp)
  let e : UniversalCover M.Carrier := UniversalCover.basePoint
  let liftedOrientation := TangentOrientationSection.ofManifoldOrientation o
  let a := positiveHomotopyClass liftedOrientation e
  let φ := homotopyGroupMapHom (N := Fin 3) ⟨p, hp.continuous⟩ e
  refine ⟨φ a, ?_⟩
  intro i j hij
  apply positiveHomotopyClass_infiniteOrder liftedOrientation e
  apply injective_pi_three_of_cover hp e
  simpa only [map_zpow] using (show φ a ^ i = φ a ^ j from hij)

private theorem finite_pi_one_of_component (M : ClosedOrientedManifold 3)
    (h : ∀ K (y : (M.component K).Carrier), Finite (FundamentalGroup (M.component K).Carrier y))
    (x : M.Carrier) : Finite (FundamentalGroup M.Carrier x) := by
  have hc := h (ConnectedComponents.mk x)
  change ∀ y : M.componentSet (ConnectedComponents.mk x), Finite (FundamentalGroup _ y) at hc
  rw [M.componentSet_mk] at hc
  let := hc ⟨x, mem_connectedComponent⟩
  exact Finite.of_surjective _ (surjective_fundamentalGroup_connectedComponent x)

private theorem finite_pi_one_on_fiber {W : Type*} (V : W → Type*) [∀ w, TopologicalSpace (V w)]
    {X : Type*} [TopologicalSpace X] (D : (Σ w, V w) ≃ₜ X)
    (h : ∀ p, Finite (FundamentalGroup X p)) (w : W) (y : V w) :
    Finite (FundamentalGroup (V w) y) := by
  let e := fundamentalGroupMulEquivOfHomotopyEquiv D.toHomotopyEquiv (⟨w, y⟩ : Σ v, V v) _ rfl
  let := h (D ⟨w, y⟩)
  exact Finite.of_injective _ (e.injective.comp (injective_fundamentalGroup_sigmaMk V w y))

/-- The capped pieces occur among the free-product factors of their incoming component. -/
private theorem finite_pi_one_after_cut {M Q : ClosedOrientedManifold 3}
    (E : SphericalCutCapTransition M Q) (h : ∀ p, Finite (FundamentalGroup M.Carrier p))
    (q : Q.Carrier) : Finite (FundamentalGroup Q.Carrier q) := by
  classical
  have hc (K : ConnectedComponents E.capped.Carrier) (y : (E.capped.component K).Carrier) :
      Finite (FundamentalGroup (E.capped.component K).Carrier y) := by
    obtain ⟨H⟩ := E.nonempty_pairedBall_homeomorph
    let := E.capped.finite_components
    obtain ⟨W, _, assign, L, k, hm, _, _, ⟨J⟩⟩ :=
      PairedBallGluing.exists_finite_connectedSum_quotient E.capped.component E.cutCapVertex
        (fun a t => E.capComponentBallChart (a, t)) E.pairwise_disjoint_capComponentBallChart_image
    let factors := fun w => (L w).map E.capped.component ++
      List.replicate (k w) (sphereTwoTimesCircleLift.ulift)
    let V := fun w => (finiteConnectedSum (factors w)).Carrier
    let w := assign K
    let p := chosenPoint (finiteConnectedSum (factors w))
    let := finite_pi_one_on_fiber V (J.symm.trans H) h w p
    let xs := fun i : Fin (factors w).length => chosenPoint ((factors w).get i)
    obtain ⟨e⟩ := fundamentalGroup_finiteConnectedSum_freeProduct (factors w) xs p
    have hf (i : Fin (factors w).length) : ∀ z : ((factors w).get i).Carrier,
        Finite (FundamentalGroup ((factors w).get i).Carrier z) := by
      intro z
      let := Finite.of_injective _ (e.symm.injective.comp (Monoid.CoprodI.of_injective i))
      exact Finite.of_equiv _
        (FundamentalGroup.fundamentalGroupMulEquivOfPathConnected (xs i) z).toEquiv
    have hmem : E.capped.component K ∈ factors w :=
      List.mem_append_left _ (List.mem_map.mpr ⟨K, (hm w K).mpr rfl, rfl⟩)
    obtain ⟨i, hi⟩ := List.mem_iff_get.mp hmem
    have hfi := hf i
    rw [hi] at hfi
    exact hfi y
  let z := E.presentation.symm (Sum.inl q)
  let := finite_pi_one_of_component E.capped hc z
  let e := fundamentalGroupMulEquivOfHomotopyEquiv E.presentation.toHomeomorph.toHomotopyEquiv
    z (Sum.inl q) (E.presentation.apply_symm_apply _)
  let inclusion : C(Q.Carrier, Q.Carrier ⊕ E.discarded.Carrier) := ⟨Sum.inl, continuous_inl⟩
  let retraction : C(Q.Carrier ⊕ E.discarded.Carrier, Q.Carrier) :=
    ⟨Sum.elim id (fun _ => q), continuous_id.sumElim continuous_const⟩
  exact Finite.of_injective _ (e.symm.injective.comp
    (injective_fundamentalGroup_map_of_leftInverse inclusion retraction (fun _ => rfl) q))

/-- Every component reached by a finite cut-cap history with connected finite-π₁ input
again has finite `π₁` and an infinite-order class in `π₃`. The trace and stage
are arbitrary. No terminal extinction assumption occurs in this statement. -/
theorem retained_component_has_essential_class (T : FiniteCutCapTrace)
    [ConnectedSpace (T.stage 0).Carrier] (x : (T.stage 0).Carrier)
    [Finite (FundamentalGroup (T.stage 0).Carrier x)] (j : Fin (T.eventCount + 1))
    (K : ConnectedComponents (T.stage j).Carrier) (y : ((T.stage j).component K).Carrier) :
    Finite (FundamentalGroup ((T.stage j).component K).Carrier y) ∧
      ∃ a : HomotopyGroup (Fin 3) ((T.stage j).component K).Carrier y,
        Function.Injective (fun n : ℤ => a ^ n) := by
  let : LocallyPathConnectedSpace (T.stage 0).Carrier := ChartedSpace.locallyPathConnectedSpace
    (EuclideanSpace ℝ (Fin 3)) (T.stage 0).Carrier
  let : PathConnectedSpace (T.stage 0).Carrier := PathConnectedSpace.of_locallyPathConnectedSpace
  have hstage (i : Fin (T.eventCount + 1)) :
      ∀ q, Finite (FundamentalGroup (T.stage i).Carrier q) := by
    induction i using Fin.induction with
    | zero =>
      intro q
      exact Finite.of_equiv _ (FundamentalGroup.fundamentalGroupMulEquivOfPathConnected x q).toEquiv
    | succ i ih => exact finite_pi_one_after_cut (T.transition i) ih
  let := finite_pi_one_on_fiber (fun K => ((T.stage j).component K).Carrier)
    (T.stage j).componentUnionHomeomorph (hstage j) K y
  exact ⟨inferInstance,
    exists_infinite_order_pi_three ((T.stage j).component K).toClosedOrientedManifold y⟩

/-- With simply connected initial metric data, there exists a controlled metric
history whose own last stage is empty. Its trace supplies Chapter 15's input. -/
theorem exists_simply_connected_empty_history (M : ClosedOrientedManifold 3)
    [SimplyConnectedSpace M.Carrier] (g : SmoothRiemannianMetric (𝓡 3) M.Carrier) :
    ∃ H : DifferentialGeometry.PDE.RicciFlow.Surgery.FiniteSurgeryHistory,
      Nonempty (H.InitialIdentification M g) ∧
      0 < H.terminalTime ∧ IsEmpty (H.stage (Fin.last H.eventCount)).Carrier ∧
      Nonempty (H.cutCapTrace.InitialIdentification M) ∧
      H.cutCapTrace.poincareControlled ∧ H.cutCapTrace.extinct := by
  obtain ⟨W⟩ := exists_poincare_controlled_extinction M g
  exact ⟨W.history, ⟨W.initial⟩, W.time_eq ▸ W.time_pos, W.terminal_isEmpty,
    ⟨W.initialCutCapIdentification⟩, W.controlled_extinct_trace⟩

end RicciFlow.Book.FiniteExtinction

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
