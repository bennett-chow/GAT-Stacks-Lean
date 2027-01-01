/-
Copyright (c) 2027 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu volume comparison.
-/
import CoveredLabels
import CartierRealization
import NegativeStep
import RestartInputs
import CommonRegularOpen

/-! # One pair of lifts and one volume comparison for the marked restart -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open AlgebraicGeometry.ProjectiveComplexPoints AlgebraicGeometry.AffineComplexCoordinates
open Manifold ComplexManifold ComplexManifold.PotentialCurrent Set MeasureTheory Filter
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.Integral.Measure DifferentialGeometry.PDE.RicciFlow
open scoped Manifold ContDiff _root_.Topology ENNReal

namespace MMPCheck.Projective

attribute [local instance] ComplexManifold.realIsManifold MvPolynomial.gradedAlgebra

local notation "Sℂ" => Spec (CommRingCat.of ℂ)
open DifferentialGeometry.DifferentialForm (pullback)

variable (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    (W V N : Type) [TopologicalSpace W] [ChartedSpace E W] [IsManifold 𝓘(ℂ, E) ∞ W]
    [T2Space W] [SigmaCompactSpace W]
    [TopologicalSpace V] [ChartedSpace E V] [IsManifold 𝓘(ℂ, E) ∞ V]
    [T2Space V] [SigmaCompactSpace V] [ConnectedSpace V]
    [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℂ, E) ∞ N]
    [T2Space N] [SigmaCompactSpace N]
local notation "II" => 𝓘(ℝ, E)
local notation "IC" => 𝓘(ℂ, E)
private local instance : MeasurableSpace W := borel W
private local instance : BorelSpace W := ⟨rfl⟩
private local instance : MeasurableSpace V := borel V
private local instance : BorelSpace V := ⟨rfl⟩
private local instance : MeasurableSpace N := borel N
private local instance : BorelSpace N := ⟨rfl⟩
private local instance (D : TopologicalSpace.Opens N) : MeasurableSpace D := borel D
private local instance (D : TopologicalSpace.Opens N) : BorelSpace D := ⟨rfl⟩

open private regular_above_target from CommonRegularOpen

omit [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) ∞ V] [T2Space V]
    [SigmaCompactSpace V] [ConnectedSpace V] in
private theorem forward_identity : nativeDiscPointForward E (id : V → V) := by
  let D : TopologicalSpace.Opens V := ⊤
  let e : V ≃ D :=
    ⟨fun x => ⟨x, trivial⟩, Subtype.val, fun _ => rfl, fun _ => rfl⟩
  have he : ContMDiff IC IC ∞ e :=
    (ContMDiff.subtypeVal_comp_iff D _).mp contMDiff_id
  exact ⟨contMDiff_id, D, ⟨e, he, contMDiff_subtype_val⟩, Set.range_id.symm, fun _ => rfl⟩

omit [TopologicalSpace V] [T2Space V] [SigmaCompactSpace V] [ConnectedSpace V] in
private theorem regular_coverage {X Y : Scheme.{0}} [IsIntegral X] [IsIntegral Y]
    (r : X ⟶ Y) (s : Y ⟶ Sℂ) (sX : X ⟶ Sℂ) (hr : r ≫ s = sX)
    {m n : ℕ} (i : X ⟶ Proj (grading m)) (j : Y ⟶ Proj (grading n))
    [IsClosedImmersion i] [IsClosedImmersion j]
    (hi : i ≫ projectiveBase m = sX) (hj : j ≫ projectiveBase n = s)
    (O : Y.Opens) [Nonempty O] [IsIso (r ∣_ O)]
    (ho : ∀ y : OverPoint s, underlyingPoint s y ∈ O →
      IsRegularLocalRing (Y.presheaf.stalk (underlyingPoint s y)))
    (lab : V → OverPoint sX)
    (hl : range lab = {x | IsRegularLocalRing (X.presheaf.stalk (underlyingPoint sX x))}) :
    ∀ y : OverPoint s, underlyingPoint s y ∈ O →
      ∃ v, complexPointMap sX s r hr (lab v) = y := by
  subst sX
  intro y hy
  obtain ⟨x, hx⟩ := (outgoing_morph r s i j hi hj ⟨O, inferInstance, inferInstance⟩).2 y
  have hmem : x ∈ range lab := by
    rw [hl]
    apply regular_above_target r s (r ≫ s) rfl O ho
    rw [← hx] at hy
    exact hy
  obtain ⟨v, hv⟩ := hmem
  exact ⟨v, hv.symm ▸ hx⟩

set_option maxHeartbeats 4800000 in
-- Combine the two original frame systems and the chosen maps on three regular manifolds.
/-- Marked trace and finite volume domination with one pair of holomorphic
lifts on all outgoing proper intervals. -/
theorem marked_restart : MarkedRestart E W V N := by
  intro R R' X Y Z _ _ _ _ _ _ _ _ _ _ ρ _ p p' r sR sN sX s _ _
    hp hp' hr a b m n iR iN i j _ _ _ _ hiR hiN hi hj l iZ _ hiZ small ny nz nx O _ _ _ _ _
  let := ordinaryTopology sR
  let := ordinaryTopology sN
  let := ordinaryTopology (ρ ≫ s)
  let : Algebra ℂ Z.functionField := modelScalars (ρ ≫ s)
  let : Algebra ℂ X.functionField := modelScalars sX
  let := ordinaryTopology sX
  let := ordinaryTopology s
  let : MeasurableSpace (OverPoint sN) := borel _
  let : BorelSpace (OverPoint sN) := ⟨rfl⟩
  let : T2Space (OverPoint sN) := ordinary_projective_hausdorff sN iN hiN
  let : CompactSpace (OverPoint sN) := (ordinary_compact_embedding sN b iN hiN).1
  intro q' rC S _ _ _ _ _ _ _ hR hN hS h hh ho hdX hdZ lab emb ran
    f g hX hY hga ι κ P Q A₀ B₀ χ ha hb T L hT ht hf hclass μ φ metric sol U hU h₀ G he trace
    B hg z ν ez rz fZ hfZ hZ hgz κ₀ κ₁ M A HM HA hM hA hs ample π Bminus hB i₀ hi₀ B₁ res
    h₁ k₀ m₀ σ a₀ c C hin hν cov
  have reg (v : V) :
      IsRegularLocalRing (X.presheaf.stalk ((lab v).val (IsLocalRing.closedPoint ℂ))) := by
    have hv : lab v ∈ range lab := ⟨v, rfl⟩
    rw [ran] at hv
    exact hv
  obtain ⟨⟨AX, _⟩, slope⟩ :=
    (cartier_realization sX nx i hi f hf hX hdX lab hga reg B A).2.2 μ hA
  obtain ⟨⟨MZ, hD, _⟩, _⟩ :=
    (cartier_realization (ρ ≫ s) nz iZ hiZ fZ hfZ hZ hdZ z hgz rz B M).2.2 ν hM
  have ample' : RelativelyAmpleNegative ρ (fun y => MZ.D y) := by rw [hD]; exact ample
  have sur := regular_coverage V r s sX hr i j hi hj O ho lab ran
  obtain ⟨D₀, d₀, _, _, hk, hpr, mark, uniq⟩ :=
    covered_labels r s sX hr i j hi hj O hS lab emb AX.compat id (forward_identity E V) sur
  let k := (Subtype.val : D₀ → V) ∘ d₀.symm
  obtain ⟨D, d, hpre, hq, _⟩ :=
    covered_labels ρ s (ρ ≫ s) rfl iZ j hiZ hj O hS z ez MZ.compat i₀ hi₀ cov
  refine ⟨k, D, d, hk, hpr, mark, uniq, hpre, hq, ?_⟩
  have hmatch (t : ℝ) (ht' : t ∈ Ioo 0 T) (x : S) (w : OverPoint sN)
      (hw : q' w = lab (k x)) : φ t (k x) = G t w := by
    apply he t ht' (k x) _ w hw
    rw [show rC (lab (k x)) = x.val from mark x]
    exact x.property
  let : SigmaCompactSpace D := isSigmaCompact_iff_sigmaCompactSpace.mp
    (Geometry.isSigmaCompact_of_isOpen II D.isOpen)
  exact step_determinant E W V N ρ p p' r sR sN sX s hp hp' hr iR iN i j hiR hiN hi hj
    iZ hiZ small ny nz nx O hR hN hS h hh lab k hk hpr mark f g hX hY ha hb hT ht hf
    hclass sol hU h₀ hmatch trace B ((slope χ).mp hs) hg z ν MZ AX ample' Bminus hB i₀ hi₀
    B₁ res h₁ k₀ m₀ σ hin hν D d hq

end MMPCheck.Projective
end
