/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedSelectedRegularPathGerms

/-! # The actual start and endpoint embeddings identify precisely the same chart points -/
noncomputable section
open Set Filter TopologicalSpace DifferentialGeometry
open Bamler Bamler.MetricFlow Bamler.MetricFlowPair Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff Topology NNReal
universe u
namespace RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]
  {L : ℝ} {Q : MetricFlowPair.{u} (Iic (0 : ℝ))}
  (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) (le_refl 0) L Q)

/-- On any connected band covered by genuine negative-gradient trajectory germs,
different charts have the same overlap relation at its two ends. Thus one can
partition the endpoint images without making separate choices on the two slices. -/
theorem actual_characteristic_endpoint_identifications {a b : ℝ} (hb : b ≤ 0)
    (htimes : ∀ o, (restrictFamily P.poleRows (Ioo a b) o).times = Ioo a b)
    (σ : ℕ → ℕ) (hσ : StrictMono σ) (W : ℝ) {H : ℝ≥0} (conc : Q.flow.IsHConcentrated H)
    {J : Set ℝ} (connected : IsPreconnected J) (s t : J) {ι : Type*} {U : ι → Type*} :
    let R := restrictFamily P.poleRows (Ioo a b) none
    ∀ (hs : (s : ℝ) ∈ R.times) (ht : (t : ℝ) ∈ R.times)
      (e : (i : ι) → U i → R.flow.Slice ⟨s,hs⟩) (k : (i : ι) → U i → R.flow.Slice ⟨t,ht⟩)
      (c : (i : ι) → U i → J → R.flow.regularPart),
      (∀ i x q, P.HasCalibratedCharacteristicGerm htimes σ W (c i x) q) →
      (∀ i x, (c i x s).val = ⟨⟨s,hs⟩,e i x⟩) →
      (∀ i x, (c i x t).val = ⟨⟨t,ht⟩,k i x⟩) →
      ∀ i j x y, e i x = e j y ↔ k i x = k j y := by
  intro R hs ht e k c path start finish i j x y
  have same (q : R.times) (p r : R.flow.regularPart) (u v : R.flow.Slice q)
      (pu : p.val = ⟨q,u⟩) (rv : r.val = ⟨q,v⟩) : p = r ↔ u = v := by
    rw [Subtype.ext_iff, pu, rv, SpaceTime.mk.injEq]
    simp
  rw [← same _ _ _ _ _ (start i x) (start j y), ← same _ _ _ _ _ (finish i x) (finish j y)]
  exact P.calibrated_regular_paths_equal_at_iff htimes σ W hb hσ conc connected
    (c i x) (c j y) (path i x) (path j y) s t

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
