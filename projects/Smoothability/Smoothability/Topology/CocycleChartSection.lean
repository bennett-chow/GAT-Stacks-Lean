/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.CocycleBundleDivision
public import Smoothability.Topology.CechRefinementGauge

/-!
# Actual chart-unit sections and the gauge of an equivariant bundle map

Chart sections use the inverse original local trivialization at the identity.
The extracted continuous gauge uses division in the original target bundle.
The transition convention is `sigma_i = sigma_j * g_ij` for the right action.
-/

public section
noncomputable section

open Bundle Set TopologicalSpace

universe u

namespace Smoothability

variable {X ι G : Type u} [TopologicalSpace X] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] (U : ι → Opens X) (hU : ⋃ i, (U i : Set X) = univ)
  (g : CechContinuousCochain (fun i => (U i : Set X)) G 1)
  (hg : IsCechOneCocycle (fun i => (U i : Set X)) g)

local notation "Z" => cechCocycleBundleCore U g hg hU

/-- The unit-coordinate section in an original cocycle chart, with continuity
proved for the actual glued total-space topology. -/
@[expose] def cechCocycleBundleChartSection (i : ι) : C(U i, (Z).TotalSpace) where
  toFun x := ((Z).localTriv i).toOpenPartialHomeomorph.symm (x.val, (1 : G))
  continuous_toFun :=
    (((Z).localTriv i).continuousOn_symm_prodMk_left (v := (1 : G))).domRestrict

/-- The chart-unit section lies over its original base point. -/
@[simp]
theorem cechCocycleBundleChartSection_proj (i : ι) (x : U i) :
    (cechCocycleBundleChartSection U hU g hg i x).proj = x.val :=
  ((Z).localTriv i).proj_symm_apply' x.property

/-- The actual original transition takes the target chart's unit section to
the source chart's unit section by the principal right action. -/
theorem cechCocycleBundleChartSection_transition
    (i j : ι) (x : X) (hi : x ∈ U i) (hj : x ∈ U j) :
    cechCocycleBundleChartSection U hU g hg i ⟨x, hi⟩ =
      cechCocycleBundleRightTranslation U hU g hg
        (cechTransitionAt U g i j x hi hj)
        (cechCocycleBundleChartSection U hU g hg j ⟨x, hj⟩) := by
  change (⟨x, cechExtendedTransition U g i (cechCoverIndex U hU x) x * 1⟩ :
      (Z).TotalSpace) =
    ⟨x, (cechExtendedTransition U g j (cechCoverIndex U hU x) x * 1) *
      cechTransitionAt U g i j x hi hj⟩
  have hm := cechExtendedTransition_mul U g hg i j (cechCoverIndex U hU x)
    x hi hj (cechCoverIndex_mem U hU x)
  rw [cechExtendedTransition_eq U g i j x hi hj] at hm
  have hc : cechExtendedTransition U g i (cechCoverIndex U hU x) x * (1 : G) =
      (cechExtendedTransition U g j (cechCoverIndex U hU x) x * (1 : G)) *
        cechTransitionAt U g i j x hi hj := by
    simpa only [mul_one] using hm.symm
  exact congrArg (fun a : G => (⟨x, a⟩ : (Z).TotalSpace)) hc

variable (h : CechContinuousCochain (fun i => (U i : Set X)) G 1)
  (hh : IsCechOneCocycle (fun i => (U i : Set X)) h)

local notation "W" => cechCocycleBundleCore U h hh hU
local notation "σ" => cechCocycleBundleChartSection U hU g hg
local notation "τ" => cechCocycleBundleChartSection U hU h hh
local notation "ρg" => cechCocycleBundleRightTranslation U hU g hg
local notation "ρh" => cechCocycleBundleRightTranslation U hU h hh

variable (F : C((cechCocycleBundleCore U g hg hU).TotalSpace,
    (cechCocycleBundleCore U h hh hU).TotalSpace))
  (hproj : ∀ p : (cechCocycleBundleCore U g hg hU).TotalSpace, (F p).proj = p.proj)

/-- A map over the original base has a continuous gauge in each original chart.
No pointwise choice of a group element is needed. -/
@[expose] def cechCocycleBundleMapChartGauge (i : ι) : C(U i, G) :=
  cechCocycleBundleDivisionOfMaps U hU h hh (τ i) (F.comp (σ i)) (by
    intro x
    change (τ i x).proj = (F (σ i x)).proj
    rw [cechCocycleBundleChartSection_proj, hproj, cechCocycleBundleChartSection_proj])

/-- The extracted gauge gives the image of the original source chart section. -/
theorem cechCocycleBundleMapChartGauge_action (i : ι) (x : U i) :
    ρh (cechCocycleBundleMapChartGauge U hU g hg h hh F hproj i x) (τ i x) =
      F (σ i x) := by
  unfold cechCocycleBundleMapChartGauge
  exact cechCocycleBundleRightTranslation_divisionOfMaps U hU h hh _ _ _ x

/-- Package the actual chart gauges as a continuous degree-zero Cech cochain. -/
@[expose] def cechCocycleBundleMapGauge :
    CechContinuousCochain (fun i => (U i : Set X)) G 0 :=
  fun a => (cechCocycleBundleMapChartGauge U hU g hg h hh F hproj (a 0)).comp
    ⟨fun x => ⟨x.val, x.property 0⟩, continuous_subtype_val.subtype_mk _⟩

/-- A continuous map over the base intertwining the original right actions
relates the original transition cocycles by its actual extracted gauge. -/
theorem cechCocycleBundleMapGauge_transform
    (hact : ∀ (p : (Z).TotalSpace) (a : G), F (ρg a p) = ρh a (F p)) :
    h = cechGaugeTransform (fun i => (U i : Set X))
      (cechCocycleBundleMapGauge U hU g hg h hh F hproj) g := by
  funext a
  apply ContinuousMap.ext
  intro x
  rw [cechGaugeTransform_apply]
  let xi : U (a 0) := ⟨x.val, x.property 0⟩
  let xj : U (a 1) := ⟨x.val, x.property 1⟩
  let si := σ (a 0) xi
  let sj := σ (a 1) xj
  let ti := τ (a 0) xi
  let tj := τ (a 1) xj
  let bi := cechCocycleBundleMapChartGauge U hU g hg h hh F hproj (a 0) xi
  let bj := cechCocycleBundleMapChartGauge U hU g hg h hh F hproj (a 1) xj
  have hsi : si = ρg (g a x) sj := by
    have he := cechCocycleBundleChartSection_transition U hU g hg
      (a 0) (a 1) x.val (x.property 0) (x.property 1)
    rw [cechTransitionAt_eq_cochain U g a x] at he
    exact he
  have hti : ti = ρh (h a x) tj := by
    have he := cechCocycleBundleChartSection_transition U hU h hh
      (a 0) (a 1) x.val (x.property 0) (x.property 1)
    rw [cechTransitionAt_eq_cochain U h a x] at he
    exact he
  have hbi : ρh bi ti = F si :=
    cechCocycleBundleMapChartGauge_action U hU g hg h hh F hproj (a 0) xi
  have hbj : ρh bj tj = F sj :=
    cechCocycleBundleMapChartGauge_action U hU g hg h hh F hproj (a 1) xj
  change h a x = bj * g a x * bi⁻¹
  apply (eq_mul_inv_iff_mul_eq).mpr
  apply cechCocycleBundleRightTranslation_free U hU h hh tj
  calc
    ρh (h a x * bi) tj = ρh bi (ρh (h a x) tj) :=
      (cechCocycleBundleRightTranslation_mul U hU h hh (h a x) bi tj).symm
    _ = ρh bi ti := congrArg (ρh bi) hti.symm
    _ = F si := hbi
    _ = F (ρg (g a x) sj) := congrArg F hsi
    _ = ρh (g a x) (F sj) := hact sj (g a x)
    _ = ρh (g a x) (ρh bj tj) := congrArg (ρh (g a x)) hbj.symm
    _ = ρh (bj * g a x) tj :=
      cechCocycleBundleRightTranslation_mul U hU h hh bj (g a x) tj

end Smoothability
