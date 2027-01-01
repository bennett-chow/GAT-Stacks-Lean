/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.SpinFrameEvaluation

/-! # The actual Spin double cover of all intrinsic metric frames

A genuine lifted cocycle of original normalized charts supplies a principal Spin
bundle and an equivariant double cover of the entire intrinsic oriented metric
frame space. The frame space retains its original evaluation topology. The base
and Spin total space need not be compact, Hausdorff, or simply connected.
-/

public section
noncomputable section

open Bundle TopologicalSpace TauCeti
open scoped Bundle

namespace Smoothability.OrientedMetricBundleChart

variable {B : Type} [TopologicalSpace B]
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : B → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [∀ x, TopologicalSpace (E x)] [TopologicalSpace (TotalSpace F E)] [FiberBundle F E]
  {P : ∀ x, QuadraticForm ℝ (E x)} {oE : ∀ x, Orientation ℝ (E x) (Fin 4)}
  {ι : Type} (U : ι → Opens B) (hU : ⋃ i, (U i : Set B) = Set.univ)
  (e : ι → OrientedMetricBundleChart F E P oE)
  (he : ∀ i, (U i : Set B) ⊆ (e i).chart.baseSet)
  (l : CechContinuousCochain (fun i => (U i : Set B)) (spinGroup (realCliffordForm 4 0)) 1)
  (hl : IsCechOneCocycle (fun i => (U i : Set B)) l)
  (hp : ∀ (a : Fin 2 → ι) (x : cechOverlap (fun i => (U i : Set B)) a),
    (CliffordAlgebra.realCliffordSpinDoubleCoverZero 4).rightHom (l a x) =
      transitionCochain U e he a x)

local notation "V₄" => Fin 4 → ℝ
local notation "Q" => realCliffordForm 4 0
local notation "SpinFour" => spinGroup Q
local notation "o₀" => Module.Basis.orientation (Pi.basisFun ℝ (Fin 4))
local notation "Frames" => OrientedMetricFrame F E Q P o₀ oE
local notation "L" => cechCocycleBundleCore U l hl hU
local notation "g" => transitionCochain U e he
local notation "hg" => transitionCochain_isCocycle U e he
local notation "q" => spinCechBundleProjection U hU 4 g hg l hl hp

/-- The actual lifted cocycle bundle maps to every intrinsic oriented metric frame
through the original Clifford projection and the full frame-bundle homeomorphism. -/
@[expose] def spinFrameProjection : C((L).TotalSpace, Frames) :=
  ⟨fun p => frameBundleHomeomorph U hU e he (q p),
    (frameBundleHomeomorph U hU e he).continuous.comp (q).continuous⟩

/-- The intrinsic frame covering retains the original base point. -/
theorem spinFrameProjection_proj (p : (L).TotalSpace) :
    (spinFrameProjection U hU e he l hl hp p).proj = p.proj := rfl

/-- The intrinsic fibre isometry has exactly the already constructed linear frame. -/
theorem spinFrameProjection_frame (p : (L).TotalSpace) :
    (spinFrameProjection U hU e he l hl hp p).frame.toLinearEquiv =
      spinFrame U hU e he l hl hp p := rfl

/-- The map to all original intrinsic oriented metric frames is a genuine covering map. -/
theorem spinFrameProjection_isCoveringMap :
    IsCoveringMap (spinFrameProjection U hU e he l hl hp) :=
  (spinCechBundleProjection_isCoveringMap U hU 4 g hg l hl hp).homeomorph_comp
    (frameBundleHomeomorph U hU e he)

/-- Every original intrinsic oriented metric frame has a Spin lift. -/
theorem spinFrameProjection_surjective :
    Function.Surjective (spinFrameProjection U hU e he l hl hp) :=
  (frameBundleHomeomorph U hU e he).surjective.comp
    (spinCechBundleProjection_surjective U hU 4 g hg l hl hp)

/-- Every original intrinsic oriented metric frame has exactly two Spin lifts. -/
theorem spinFrameProjection_card_fiber (f : Frames) :
    Nat.card {p : (L).TotalSpace // spinFrameProjection U hU e he l hl hp p = f} = 2 := by
  let k : {p : (L).TotalSpace // spinFrameProjection U hU e he l hl hp p = f} ≃
      {p : (L).TotalSpace // q p = (frameBundleHomeomorph U hU e he).symm f} :=
    Equiv.subtypeEquivRight fun _ =>
      (frameBundleHomeomorph U hU e he).toEquiv.eq_symm_apply.symm
  exact (Nat.card_congr k).trans
    (spinCechBundleProjection_card_fiber U hU 4 g hg l hl hp _)

/-- In every original normalized chart, the intrinsic frame covering evaluates
by precisely the actual Spin action read from that principal chart. -/
theorem spinFrameProjection_coordinates (i : ι) (p : (L).TotalSpace)
    (hi : p.proj ∈ U i) (v : V₄) :
    (e i).coordinates p.proj (he i hi)
        ((spinFrameProjection U hU e he l hl hp p).frame v) =
      ((L).localTriv i p).2 • v :=
  spinFrame_coordinates U hU e he l hl hp i p hi v

/-- Principal right translation intertwines the intrinsic frame covering with
the actual Clifford action on every vector of the original fibre. -/
theorem spinFrameProjection_rightTranslation (p : (L).TotalSpace)
    (s : SpinFour) (v : V₄) :
    (spinFrameProjection U hU e he l hl hp
        (cechCocycleBundleRightTranslation U hU l hl s p)).frame v =
      (spinFrameProjection U hU e he l hl hp p).frame (s • v) :=
  spinFrame_rightTranslation U hU e he l hl hp p s v

/-- The points over one original base point form a torsor for the actual Spin group. -/
theorem spinFrameProjection_existsUnique_rightTranslation (p p' : (L).TotalSpace)
    (h : (spinFrameProjection U hU e he l hl hp p).proj =
      (spinFrameProjection U hU e he l hl hp p').proj) :
    ∃! s : SpinFour, cechCocycleBundleRightTranslation U hU l hl s p = p' := by
  rw [spinFrameProjection_proj, spinFrameProjection_proj] at h
  exact cechCocycleBundleRightTranslation_existsUnique U hU l hl p p' h

end Smoothability.OrientedMetricBundleChart
