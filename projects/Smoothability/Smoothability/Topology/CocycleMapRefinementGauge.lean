/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.CocycleChartSection

/-!
# Gauges extracted from original bundle maps on a common refinement

The chart sections on the refined domains still take values in the two original
total spaces. Their gauge is continuous division in the original target bundle.
No total space for a pulled-back cocycle, or isomorphism to one, is constructed.
-/

public section
noncomputable section

open Bundle Set TopologicalSpace

universe u

namespace Smoothability

variable {X ι κ Λ G : Type u} [TopologicalSpace X] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G]
  (U : ι → Opens X) (hU : ⋃ i, (U i : Set X) = univ)
  (g : CechContinuousCochain (fun i => (U i : Set X)) G 1)
  (hg : IsCechOneCocycle (fun i => (U i : Set X)) g)
  (V : κ → Opens X) (hV : ⋃ j, (V j : Set X) = univ)
  (h : CechContinuousCochain (fun j => (V j : Set X)) G 1)
  (hh : IsCechOneCocycle (fun j => (V j : Set X)) h)
  (W : Λ → Opens X) (r : Λ → ι) (s : Λ → κ)
  (hr : ∀ a, (W a : Set X) ⊆ U (r a))
  (hs : ∀ a, (W a : Set X) ⊆ V (s a))
  (F : C((cechCocycleBundleCore U g hg hU).TotalSpace,
    (cechCocycleBundleCore V h hh hV).TotalSpace))
  (hproj : ∀ p : (cechCocycleBundleCore U g hg hU).TotalSpace, (F p).proj = p.proj)

local notation "σ" => cechCocycleBundleChartSection U hU g hg
local notation "τ" => cechCocycleBundleChartSection V hV h hh
local notation "ρg" => cechCocycleBundleRightTranslation U hU g hg
local notation "ρh" => cechCocycleBundleRightTranslation V hV h hh

/-- The original source and target chart sections restricted to a refined
domain give a continuous gauge for the original map over the base. -/
@[expose] def cechCocycleBundleMapRefinementChartGauge (i : Λ) : C(W i, G) :=
  cechCocycleBundleDivisionOfMaps V hV h hh
    ((τ (s i)).comp (ContinuousMap.inclusion (hs i)))
    (F.comp ((σ (r i)).comp (ContinuousMap.inclusion (hr i)))) (by
      intro x
      change (τ (s i) (Set.inclusion (hs i) x)).proj =
        (F (σ (r i) (Set.inclusion (hr i) x))).proj
      rw [cechCocycleBundleChartSection_proj, hproj, cechCocycleBundleChartSection_proj])

local notation "β" =>
  cechCocycleBundleMapRefinementChartGauge U hU g hg V hV h hh W r s hr hs F hproj

/-- The refined gauge carries the restricted original target section to the
image of the restricted original source section. -/
theorem cechCocycleBundleMapRefinementChartGauge_action (i : Λ) (x : W i) :
    ρh (β i x) (τ (s i) (Set.inclusion (hs i) x)) =
      F (σ (r i) (Set.inclusion (hr i) x)) := by
  unfold cechCocycleBundleMapRefinementChartGauge
  exact cechCocycleBundleRightTranslation_divisionOfMaps V hV h hh _ _ _ x

/-- The actual refined chart gauges form a continuous degree-zero cochain. -/
@[expose] def cechCocycleBundleMapRefinementGauge :
    CechContinuousCochain (fun a => (W a : Set X)) G 0 :=
  fun a => (β (a 0)).comp
    ⟨fun x => ⟨x.val, x.property 0⟩, continuous_subtype_val.subtype_mk _⟩

local notation "gW" => cechCoveredPullback (fun a => (W a : Set X))
  (fun i => (U i : Set X)) (ContinuousMap.id X) r hr 1 g
local notation "hW" => cechCoveredPullback (fun a => (W a : Set X))
  (fun j => (V j : Set X)) (ContinuousMap.id X) s hs 1 h

/-- An equivariant map over the identity relates the restrictions of the two
original cocycles by its constructed continuous gauge. Coverage of the
refined family is not needed for this local cochain equation. -/
theorem cechCocycleBundleMapRefinementGauge_transform
    (hact : ∀ (p : (cechCocycleBundleCore U g hg hU).TotalSpace) (a : G),
      F (ρg a p) = ρh a (F p)) :
    cechCoveredPullback (fun a => (W a : Set X)) (fun j => (V j : Set X))
        (ContinuousMap.id X) s hs 1 h =
      cechGaugeTransform (fun a => (W a : Set X))
        (cechCocycleBundleMapRefinementGauge U hU g hg V hV h hh W r s hr hs F hproj)
        (cechCoveredPullback (fun a => (W a : Set X)) (fun i => (U i : Set X))
          (ContinuousMap.id X) r hr 1 g) := by
  funext a
  apply ContinuousMap.ext
  intro x
  rw [cechGaugeTransform_apply]
  let xi : W (a 0) := ⟨x.val, x.property 0⟩
  let xj : W (a 1) := ⟨x.val, x.property 1⟩
  let si := σ (r (a 0)) (Set.inclusion (hr (a 0)) xi)
  let sj := σ (r (a 1)) (Set.inclusion (hr (a 1)) xj)
  let ti := τ (s (a 0)) (Set.inclusion (hs (a 0)) xi)
  let tj := τ (s (a 1)) (Set.inclusion (hs (a 1)) xj)
  let bi := β (a 0) xi
  let bj := β (a 1) xj
  let gij := gW a x
  let hij := hW a x
  have hsi : si = ρg gij sj := by
    have he := cechCocycleBundleChartSection_transition U hU g hg
      (r (a 0)) (r (a 1)) x.val (hr _ (x.property 0)) (hr _ (x.property 1))
    have hv := cechTransitionAt_eq_cochain U g (r ∘ a)
      (cechCoveredOverlapMap (fun b => (W b : Set X)) (fun i => (U i : Set X))
        (ContinuousMap.id X) r hr a x)
    change cechTransitionAt U g (r (a 0)) (r (a 1)) x.val
      (hr _ (x.property 0)) (hr _ (x.property 1)) = gij at hv
    rw [hv] at he
    exact he
  have hti : ti = ρh hij tj := by
    have he := cechCocycleBundleChartSection_transition V hV h hh
      (s (a 0)) (s (a 1)) x.val (hs _ (x.property 0)) (hs _ (x.property 1))
    have hv := cechTransitionAt_eq_cochain V h (s ∘ a)
      (cechCoveredOverlapMap (fun b => (W b : Set X)) (fun j => (V j : Set X))
        (ContinuousMap.id X) s hs a x)
    change cechTransitionAt V h (s (a 0)) (s (a 1)) x.val
      (hs _ (x.property 0)) (hs _ (x.property 1)) = hij at hv
    rw [hv] at he
    exact he
  have hbi : ρh bi ti = F si :=
    cechCocycleBundleMapRefinementChartGauge_action U hU g hg V hV h hh
      W r s hr hs F hproj (a 0) xi
  have hbj : ρh bj tj = F sj :=
    cechCocycleBundleMapRefinementChartGauge_action U hU g hg V hV h hh
      W r s hr hs F hproj (a 1) xj
  change hij = bj * gij * bi⁻¹
  apply (eq_mul_inv_iff_mul_eq).mpr
  apply cechCocycleBundleRightTranslation_free V hV h hh tj
  calc
    ρh (hij * bi) tj = ρh bi (ρh hij tj) :=
      (cechCocycleBundleRightTranslation_mul V hV h hh hij bi tj).symm
    _ = ρh bi ti := congrArg (ρh bi) hti.symm
    _ = F si := hbi
    _ = F (ρg gij sj) := congrArg F hsi
    _ = ρh gij (F sj) := hact sj gij
    _ = ρh gij (ρh bj tj) := congrArg (ρh gij) hbj.symm
    _ = ρh (bj * gij) tj :=
      cechCocycleBundleRightTranslation_mul V hV h hh bj gij tj

end Smoothability
