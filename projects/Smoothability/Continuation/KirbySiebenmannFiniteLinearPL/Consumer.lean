import Continuation.KirbySiebenmannFiniteLinearPL.All

/-! For atlas changes given geometrically by either v or −v, test the original stable class. -/
noncomputable section
open CategoryTheory Set TopologicalSpace Smoothability IndexTheory.Donaldson
open Smoothability.TopologicalHomeomorphismFamily
local notation "F₂" => ZMod 2
local notation "R₂" => ModuleCat.of (ZMod 2) (ZMod 2)

example {M ι : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ChartedSpace Model4 M]
    (N : Opens (M × M)) (a : ι → TopologicalMicrobundleChart Model4
      (topologicalDiagonalSection (M := M)) (topologicalDiagonalProjection (M := M)))
    (ha : ∀ i, (a i).FillsOverBase N) (hA : ∀ x, ∃ i, x ∈ (a i).baseSet)
    (h : ∀ i j (y : M), y ∈ (a i).baseSet → y ∈ (a j).baseSet →
      (∀ v : Model4, ((a j).chart ((a i).chart.symm (y, v))).2 = v) ∨
      (∀ v : Model4, ((a j).chart ((a i).chart.symm (y, v))).2 = -v))
    (b : (SSet.toTop.obj (stableTopBar Model4)).singularCohomology R₂ F₂ R₂ 4)
    (c : (stableCylinderPair Model4).singularCohomology R₂ F₂ R₂ 4)
    (hc : (stableCylinderPair Model4).singularCohomologyπ R₂ F₂ R₂ 4 c =
      TopCat.singularCohomologyMap (stableCylinderProjection Model4) 4 b) :
    tangentClassifierPullback M 4 (stableBarRestriction Model4 0 4 b) = 0 := by
  refine tangentClassifierPullback_stable_relative_zero_of_basis_signs
    (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis N a ha hA ?_ b ⟨c, hc⟩
  intro i j y hi hj
  rcases h i j y hi hj with he | he
  · exact ⟨ContinuousLinearEquiv.refl ℝ Model4, he, fun _ => Or.inl rfl⟩
  · exact ⟨(LinearIsometryEquiv.neg ℝ (E := Model4)).toContinuousLinearEquiv, he,
      fun _ => Or.inr rfl⟩
