/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedCharacteristicDoubleRestriction
import RicciFlow.VolumeDichotomy.ClosedOriginalVaryingOpenRows
import RicciFlow.Bamler.MetricFlow.ConvergenceChart
import RicciFlow.Bamler.MetricFlow.RegularChartTimeLift

/-! # Literal original pair and correspondence identification for window atlases -/
noncomputable section
open Set Filter MeasureTheory Bamler Bamler.MetricFlow Bamler.MetricFlowPair
open Bamler.MetricFlow.SmoothConvergence
open scoped Topology ENNReal
universe u v w
namespace RicciFlow.VolumeDichotomy

private def pairOnActualTimes {I W : Set ℝ} (P : MetricFlowPair.{u} I)
    (T : {T : Set ℝ // T ⊆ W ∧ T ⊆ P.times ∧ volume (W \ T) = 0}) : MetricFlowPair.{u} W where
  times := T.val
  subset := T.property.1
  null_compl := T.property.2.2
  flow := P.flow.restrict T.property.2.1
  conjugate := P.conjugate.restrict _ T.property.2.1
  fullSupport t := P.fullSupport ⟨t, T.property.2.1 t.property⟩

/-- Nested restriction is the same actual metric-flow pair, including its
original kernels and distinguished probabilities, as direct restriction. -/
theorem closedDoubleRestriction_pair_eq {I J W : Set ℝ} (P : MetricFlowPair.{u} I)
    (hJ : J ⊆ I) (hW : W ⊆ J) :
    (P.restrict hJ).restrict hW = P.restrict (hW.trans hJ) := by
  let X := (P.restrict hJ).restrict hW
  let Y := P.restrict (hW.trans hJ)
  let S : {T : Set ℝ // T ⊆ W ∧ T ⊆ P.times ∧ volume (W \ T) = 0} :=
    ⟨X.times, X.subset, (fun _ ht => ht.2.2), X.null_compl⟩
  let T : {T : Set ℝ // T ⊆ W ∧ T ⊆ P.times ∧ volume (W \ T) = 0} :=
    ⟨Y.times, Y.subset, (fun _ ht => ht.2), Y.null_compl⟩
  have equal : S = T := by
    apply Subtype.ext
    ext t
    exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, hW h.1, h.2⟩⟩
  have left : pairOnActualTimes P S = X := rfl
  have right : pairOnActualTimes P T = Y := rfl
  exact left.symm.trans ((congrArg (pairOnActualTimes P) equal).trans right)

/-- Equal ambient subsets give the same restricted original pair. -/
theorem closedPair_restrict_heq_of_domains {I J K : Set ℝ} (P : MetricFlowPair.{u} I)
    (equal : J = K) (hJ : J ⊆ I) (hK : K ⊆ I) :
    HEq (P.restrict hJ) (P.restrict hK) := by
  subst K
  rfl

private def correspondenceOnTimes {ι : Type w} {I : ι → Set ℝ}
    {F : ∀ i, MetricFlow.{u} (I i)} {A D : Set ℝ}
    (C : Correspondence.{u, v} F A) (T : ι → Set ℝ) (hT : ∀ i, T i ⊆ I i)
    (hD : D ⊆ A) (S : {S : ι → Set ℝ // ∀ i, S i ⊆ (C.times i ∩ T i) ∩ D}) :
    Correspondence.{u, v} (fun i => (F i).restrict (hT i)) D where
  Space t := C.Space ⟨t, hD t.property⟩
  metric _ := C.metric _
  times := S.val
  subset_domain i _ ht := (S.property i ht).1.2
  subset_ambient i _ ht := (S.property i ht).2
  embedding i t x := C.embedding i ⟨t, (S.property i t.property).1.1⟩ x
  isometry_embedding i t := C.isometry_embedding i ⟨t, (S.property i t.property).1.1⟩

/-- The two truncations are the very same correspondence, with all original
ambient metrics and embeddings retained. -/
theorem closedCorrespondence_double_truncate_eq {ι : Type w}
    {I : ι → Set ℝ} {F : ∀ i, MetricFlow.{u} (I i)} {A B D : Set ℝ}
    (C : Correspondence.{u, v} F A) (S T : ι → Set ℝ)
    (hS : ∀ i, S i ⊆ I i) (hT : ∀ i, T i ⊆ S i)
    (hB : B ⊆ A) (hD : D ⊆ B) :
    (C.truncate S hS hB).truncate T hT hD =
      C.truncate T (fun i => (hT i).trans (hS i)) (hD.trans hB) := by
  let X := (C.truncate S hS hB).truncate T hT hD
  let Y := C.truncate T (fun i => (hT i).trans (hS i)) (hD.trans hB)
  let SX : {U : ι → Set ℝ // ∀ i, U i ⊆ (C.times i ∩ T i) ∩ D} :=
    ⟨X.times, fun _ _ ht => ⟨⟨ht.1.1.1.1, ht.1.2⟩, ht.2⟩⟩
  let SY : {U : ι → Set ℝ // ∀ i, U i ⊆ (C.times i ∩ T i) ∩ D} :=
    ⟨Y.times, fun _ _ ht => ht⟩
  have equal : SX = SY := Subtype.ext (funext fun i =>
    closedCorrespondence_double_truncate_times C S T hS hT hB hD i)
  let make := correspondenceOnTimes C T (fun i => (hT i).trans (hS i)) (hD.trans hB)
  have left : make SX = X := rfl
  have right : make SY = Y := rfl
  exact left.symm.trans ((congrArg make equal).trans right)

/-- Equal row and ambient domains identify truncations without changing any
original ambient embedding. -/
theorem closedCorrespondence_truncate_heq_of_domains {ι : Type w}
    {I : ι → Set ℝ} {F : ∀ i, MetricFlow.{u} (I i)} {A B D : Set ℝ}
    (C : Correspondence.{u, v} F A) (S T : ι → Set ℝ)
    (hS : ∀ i, S i ⊆ I i) (hT : ∀ i, T i ⊆ I i)
    (hB : B ⊆ A) (hD : D ⊆ A) (rows : S = T) (ambient : B = D) :
    HEq (C.truncate S hS hB) (C.truncate T hT hD) := by
  subst T
  subst D
  rfl

/-- Literal family and correspondence identification transports the entire
comparison chart, including the universal auxiliary-conjugate-flow clause. -/
def closedConvergenceChart_transport_same_rows
    {I I' : Option ℕ → Set ℝ} {P : ∀ o, MetricFlowPair.{u} (I o)}
    {P' : ∀ o, MetricFlowPair.{u} (I' o)} {A A' J : Set ℝ}
    {C : Correspondence.{u, v} (fun o => (P o).flow) A}
    {C' : Correspondence.{u, v} (fun o => (P' o).flow) A'}
    (domains : I = I') (pairs : HEq P P') (ambient : A = A') (maps : HEq C C')
    (K : ConvergenceChart P C J) : ConvergenceChart P' C' J := by
  subst I'
  have equalPairs : P = P' := eq_of_heq pairs
  subst P'
  subst A'
  have equalMaps : C = C' := eq_of_heq maps
  subst C'
  exact K

/-- The transported chart is the same data, rather than a newly chosen
comparison chart or a new subsequence. -/
theorem closedConvergenceChart_transport_same_rows_heq
    {I I' : Option ℕ → Set ℝ} {P : ∀ o, MetricFlowPair.{u} (I o)}
    {P' : ∀ o, MetricFlowPair.{u} (I' o)} {A A' J : Set ℝ}
    {C : Correspondence.{u, v} (fun o => (P o).flow) A}
    {C' : Correspondence.{u, v} (fun o => (P' o).flow) A'}
    (domains : I = I') (pairs : HEq P P') (ambient : A = A') (maps : HEq C C')
    (K : ConvergenceChart P C J) :
    HEq (closedConvergenceChart_transport_same_rows domains pairs ambient maps K) K := by
  subst I'
  have equalPairs : P = P' := eq_of_heq pairs
  subst P'
  subst A'
  have equalMaps : C = C' := eq_of_heq maps
  subst C'
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- An admitted common window erases the preliminary rowwise restriction,
with equality of ambient domains, original pairs and original correspondences. -/
theorem closedWindow_restriction_identification {I U : Option ℕ → Set ℝ}
    (P : ∀ o, MetricFlowPair.{u} (I o)) {A : Set ℝ}
    (C : Correspondence.{u, v} (fun o => (P o).flow) A)
    (hU : ∀ o, U o ⊆ I o) (hA : U none ⊆ A) (W : Set ℝ)
    (room : ∀ o, W ⊆ U o) :
    (fun o => U o ∩ W) = (fun o => I o ∩ W) ∧
    HEq (restrictFamily (fun o => (P o).restrict (hU o)) W) (restrictFamily P W) ∧
    U none ∩ W = A ∩ W ∧
    HEq (restrictCorrespondence (P := fun o => (P o).restrict (hU o))
      (originalRestrictedRowCorrespondence P C hU hA) W)
      (restrictCorrespondence (P := P) C W) := by
  have domains : (fun o => U o ∩ W) = (fun o => I o ∩ W) := by
    apply funext
    intro o
    exact (inter_eq_right.mpr (room o)).trans
      (inter_eq_right.mpr ((room o).trans (hU o))).symm
  have pairs : ∀ o, HEq (restrictFamily (fun o => (P o).restrict (hU o)) W o)
      (restrictFamily P W o) := by
    intro o
    have nested := closedDoubleRestriction_pair_eq (P o) (hU o)
      (inter_subset_left : U o ∩ W ⊆ U o)
    exact (heq_of_eq nested).trans (closedPair_restrict_heq_of_domains (P o)
      (congrFun domains o) ((inter_subset_left : U o ∩ W ⊆ U o).trans (hU o))
      (inter_subset_left : I o ∩ W ⊆ I o))
  have families : HEq (restrictFamily (fun o => (P o).restrict (hU o)) W)
      (restrictFamily P W) := by
    apply Function.hfunext rfl
    intro o o' equal
    obtain rfl := eq_of_heq equal
    exact pairs o
  have ambient : U none ∩ W = A ∩ W :=
    (inter_eq_right.mpr (room none)).trans
      (inter_eq_right.mpr ((room none).trans hA)).symm
  refine ⟨domains, families, ambient, ?_⟩
  let S o := U o ∩ (P o).times
  let T o := (U o ∩ W) ∩ ((P o).restrict (hU o)).times
  let T' o := (I o ∩ W) ∩ (P o).times
  let hT : ∀ o, T o ⊆ (P o).times := fun _ _ ht => ht.2.2
  let hT' : ∀ o, T' o ⊆ (P o).times := fun _ _ ht => ht.2
  let hD : U none ∩ W ⊆ A := fun _ ht => hA ht.1
  have rows : T = T' := by
    apply funext
    intro o
    ext t
    exact ⟨fun h => ⟨⟨hU o h.1.1, h.1.2⟩, h.2.2⟩,
      fun h => ⟨⟨room o h.1.2, h.1.2⟩, room o h.1.2, h.2⟩⟩
  have first : (C.truncate S (fun _ => inter_subset_right) hA).truncate T
      (fun _ => inter_subset_right) inter_subset_left = C.truncate T hT hD :=
    closedCorrespondence_double_truncate_eq C S T (fun _ => inter_subset_right)
      (fun _ => inter_subset_right) hA inter_subset_left
  have second : HEq (C.truncate T hT hD)
      (C.truncate T' hT' (inter_subset_left : A ∩ W ⊆ A)) :=
    closedCorrespondence_truncate_heq_of_domains C T T' hT hT' hD inter_subset_left rows ambient
  exact (heq_of_eq first).trans second

/-- The actual comparison chart on double-restricted original rows becomes
one on the direct closed-source window, with the same subsequence and data. -/
def closedWindowConvergenceChart_erase_initial_restriction {I U : Option ℕ → Set ℝ}
    (P : ∀ o, MetricFlowPair.{u} (I o)) {A J W : Set ℝ}
    (C : Correspondence.{u, v} (fun o => (P o).flow) A)
    (hU : ∀ o, U o ⊆ I o) (hA : U none ⊆ A) (room : ∀ o, W ⊆ U o)
    (K : ConvergenceChart (restrictFamily (fun o => (P o).restrict (hU o)) W)
      (restrictCorrespondence (P := fun o => (P o).restrict (hU o))
        (originalRestrictedRowCorrespondence P C hU hA) W) J) :
    ConvergenceChart (restrictFamily P W) (restrictCorrespondence (P := P) C W) J := by
  have data := closedWindow_restriction_identification P C hU hA W room
  exact closedConvergenceChart_transport_same_rows data.1 data.2.1 data.2.2.1 data.2.2.2 K

/-- The conversion retains the entire original chart data by heterogeneous
identity; it introduces no new comparison chart or sequence. -/
theorem closedWindowConvergenceChart_erase_initial_restriction_heq
    {I U : Option ℕ → Set ℝ} (P : ∀ o, MetricFlowPair.{u} (I o)) {A J W : Set ℝ}
    (C : Correspondence.{u, v} (fun o => (P o).flow) A)
    (hU : ∀ o, U o ⊆ I o) (hA : U none ⊆ A) (room : ∀ o, W ⊆ U o)
    (K : ConvergenceChart (restrictFamily (fun o => (P o).restrict (hU o)) W)
      (restrictCorrespondence (P := fun o => (P o).restrict (hU o))
        (originalRestrictedRowCorrespondence P C hU hA) W) J) :
    HEq (closedWindowConvergenceChart_erase_initial_restriction P C hU hA room K) K := by
  have data := closedWindow_restriction_identification P C hU hA W room
  exact closedConvergenceChart_transport_same_rows_heq data.1 data.2.1 data.2.2.1 data.2.2.2 K

/-- The limit regular chart retains the same data under whole-chart transport. -/
theorem closedConvergenceChart_transport_same_rows_lim_heq
    {I I' : Option ℕ → Set ℝ} {P : ∀ o, MetricFlowPair.{u} (I o)}
    {P' : ∀ o, MetricFlowPair.{u} (I' o)} {A A' J : Set ℝ}
    {C : Correspondence.{u, v} (fun o => (P o).flow) A}
    {C' : Correspondence.{u, v} (fun o => (P' o).flow) A'}
    (domains : I = I') (pairs : HEq P P') (ambient : A = A') (maps : HEq C C')
    (K : ConvergenceChart P C J) :
    HEq (closedConvergenceChart_transport_same_rows domains pairs ambient maps K).lim K.lim := by
  subst I'
  have equalPairs : P = P' := eq_of_heq pairs
  subst P'
  subst A'
  have equalMaps : C = C' := eq_of_heq maps
  subst C'
  rfl

/-- The direct closed-window limit chart is the same original limit chart data. -/
theorem closedWindowConvergenceChart_erase_initial_restriction_lim_heq
    {I U : Option ℕ → Set ℝ} (P : ∀ o, MetricFlowPair.{u} (I o)) {A J W : Set ℝ}
    (C : Correspondence.{u, v} (fun o => (P o).flow) A)
    (hU : ∀ o, U o ⊆ I o) (hA : U none ⊆ A) (room : ∀ o, W ⊆ U o)
    (K : ConvergenceChart (restrictFamily (fun o => (P o).restrict (hU o)) W)
      (restrictCorrespondence (P := fun o => (P o).restrict (hU o))
        (originalRestrictedRowCorrespondence P C hU hA) W) J) :
    HEq (closedWindowConvergenceChart_erase_initial_restriction P C hU hA room K).lim K.lim := by
  have data := closedWindow_restriction_identification P C hU hA W room
  exact closedConvergenceChart_transport_same_rows_lim_heq data.1 data.2.1 data.2.2.1 data.2.2.2 K


/-- Equal actual time restrictions and the same restricted chart give the
same lifted native chart of the fixed original flow. -/
theorem closedRegularChart_lift_eq_of_domain_eq {I S T : Set ℝ}
    (F : MetricFlow.{u} I) (hS : S ⊆ I) (hT : T ⊆ I) (equal : S = T)
    (openS : IsOpen (Subtype.val ⁻¹' S : Set I))
    (openT : IsOpen (Subtype.val ⁻¹' T : Set I))
    (leftS : ∀ t : S, IsLeftAccumulationTime S t)
    (leftT : ∀ t : T, IsLeftAccumulationTime T t)
    (C : (F.restrict hS).RegularChart) (D : (F.restrict hT).RegularChart)
    (same : HEq C D) :
    C.liftTimeRestrictionOfLeftAccumulation openS leftS =
      D.liftTimeRestrictionOfLeftAccumulation openT leftT := by
  subst T
  have charts : C = D := eq_of_heq same
  subst D
  rfl

end RicciFlow.VolumeDichotomy
