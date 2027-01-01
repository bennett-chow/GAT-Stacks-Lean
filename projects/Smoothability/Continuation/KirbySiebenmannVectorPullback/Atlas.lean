import Continuation.KirbySiebenmannIntrinsicClassifier.Neighborhood
import Smoothability.Topology.VectorBundleMicrobundle
import Mathlib.Topology.VectorBundle.Constructions

/-! The characteristic pullback for the actual full total space of a real vector bundle. -/
noncomputable section
open CategoryTheory Bundle TopologicalSpace Set
namespace Smoothability
open TopologicalHomeomorphismFamily
variable {B : TopCat.{0}} (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F]
  (E : B → Type) [∀ b, AddCommMonoid (E b)] [∀ b, Module ℝ (E b)] [∀ b, TopologicalSpace (E b)]
  [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] [VectorBundle ℝ F E]
local notation "F₂" => ZMod 2
local notation "R₂" => ModuleCat.of (ZMod 2) (ZMod 2)

theorem vectorBundleMicrobundleChart_fills_top (e : Trivialization F (π F E)) [e.IsLinear ℝ] :
    (vectorBundleMicrobundleChart F E e).FillsOverBase ⊤ := by
  unfold TopologicalMicrobundleChart.FillsOverBase
  rw [vectorBundleMicrobundleChart_source, Opens.coe_top, univ_inter]
  rfl

/-- The canonical full-bundle pullback uses the actual fiber coordinates of the zero-section
microbundle on its original total space. -/
def vectorBundleClassifierPullback [CompactSpace B] [T2Space B] (d : ℕ) :
    (SSet.toTop.obj (topBar F)).singularCohomology R₂ F₂ R₂ d ⟶ B.singularCohomology R₂ F₂ R₂ d :=
  chartClassifierPullback (M := B) (E := F)
    (fun i => (vectorBundleMicrobundleChartAt F E i).baseSet)
    (fun x => ⟨x, mem_vectorBundleMicrobundleChartAt_baseSet F E x⟩)
    (chartCechBarMap (B := B) (E := F) (s := vectorBundleZeroSectionMap F E)
      («π» := vectorBundleProjectionMap F E) ⊤ (vectorBundleMicrobundleChartAt F E)
      (fun i => vectorBundleMicrobundleChart_fills_top F E (trivializationAt F E i))) d

/-- Any covering collection of genuine linear trivializations computes the same operation. -/
theorem vectorBundleClassifierPullback_eq [CompactSpace B] [T2Space B] {ι : Type}
    (a : ι → Trivialization F (π F E)) [∀ i, (a i).IsLinear ℝ]
    (hA : ∀ b, ∃ i, b ∈ (a i).baseSet) (d : ℕ) :
    vectorBundleClassifierPullback F E d =
      chartClassifierPullback (M := B) (E := F) (fun i => (vectorBundleMicrobundleChart F E
        (a i)).baseSet) hA (chartCechBarMap (B := B) (E := F) (s := vectorBundleZeroSectionMap F E)
          («π» := vectorBundleProjectionMap F E) ⊤ (fun i => vectorBundleMicrobundleChart F E (a i))
          (fun i => vectorBundleMicrobundleChart_fills_top F E (a i))) d :=
  chartClassifierPullback_eq_of_neighborhood_homeomorph (M := B)
    (s := vectorBundleZeroSectionMap F E) («π» := vectorBundleProjectionMap F E) ⊤ ⊤
    (Homeomorph.refl _) (fun _ => rfl) (fun _ _ => rfl) (vectorBundleMicrobundleChartAt F E)
    (fun i => vectorBundleMicrobundleChart F E (a i)) _ _ _ hA d

end Smoothability
