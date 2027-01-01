import Smoothability.Topology.TopologicalHomeomorphismFamily
import TauCeti.Topology.PL.Product
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps

/-! Joint piecewise linearity of the original total family in ambient parameter coordinates. -/
noncomputable section
open Set TauCeti
namespace Smoothability.TopologicalHomeomorphismFamily

variable {P Q A B F : Type*} [TopologicalSpace P] [TopologicalSpace Q]
  [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup B] [NormedSpace ℝ B]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The original fiber evaluation has PL ambient formulas on the actual parameter
image times the entire fiber. No condition is imposed off this image. -/
def HasPLFiberEvaluation (i : P → A) (e : TopologicalHomeomorphismFamily P F) : Prop :=
  ∃ k : A × F → F, IsPLOn k (range i ×ˢ univ) ∧
    ∀ p v, k (i p, v) = (e.homeomorph (p, v)).2

private theorem hasPLFiberEvaluation_one (i : P → A) :
    HasPLFiberEvaluation i (1 : TopologicalHomeomorphismFamily P F) :=
  ⟨Prod.snd, isPLOn_continuousAffineMap
    (ContinuousLinearMap.snd ℝ A F).toContinuousAffineMap _, fun _ _ => rfl⟩

private theorem HasPLFiberEvaluation.mul {i : P → A} {e d : TopologicalHomeomorphismFamily P F}
    (he : HasPLFiberEvaluation i e) (hd : HasPLFiberEvaluation i d) :
    HasPLFiberEvaluation i (e * d) := by
  obtain ⟨k, hk, heq⟩ := he
  obtain ⟨l, hl, hdq⟩ := hd
  let u (z : A × F) := (z.1, l z)
  have hu : IsPLOn u (range i ×ˢ univ) :=
    (isPLOn_continuousAffineMap (ContinuousLinearMap.fst ℝ A F).toContinuousAffineMap _).prodMk hl
  refine ⟨k ∘ u, hk.comp hu (fun _ hz => ⟨hz.1, trivial⟩), ?_⟩
  intro p v
  change k (i p, l (i p, v)) = (e.homeomorph (d.homeomorph (p, v))).2
  rw [hdq, heq]
  exact congrArg (fun t => (e.homeomorph t).2) (Prod.ext (d.projection (p, v)).symm rfl)

/-- The subgroup of original homeomorphism families whose forward and inverse total
maps are jointly PL in the original parameter and fiber coordinates. -/
def plSubgroup (i : P → A) : Subgroup (TopologicalHomeomorphismFamily P F) where
  carrier := {e | HasPLFiberEvaluation i e ∧ HasPLFiberEvaluation i e⁻¹}
  one_mem' := ⟨hasPLFiberEvaluation_one _, by simpa only [inv_one] using hasPLFiberEvaluation_one i⟩
  mul_mem' := by
    intro e d he hd
    refine ⟨he.1.mul hd.1, ?_⟩
    rw [mul_inv_rev]
    exact hd.2.mul he.2
  inv_mem' := by
    intro e he
    exact ⟨he.2, by simpa only [inv_inv] using he.1⟩

private theorem HasPLFiberEvaluation.pullback {i : P → A} {j : Q → B} {f : C(Q, P)}
    (L : B →L[ℝ] A) (hL : ∀ q, L (j q) = i (f q)) {e : TopologicalHomeomorphismFamily P F}
    (he : HasPLFiberEvaluation i e) : HasPLFiberEvaluation j (pullback f e) := by
  obtain ⟨k, hk, heq⟩ := he
  let A' : (B × F) →L[ℝ] (A × F) := L.prodMap (ContinuousLinearMap.id ℝ F)
  refine ⟨k ∘ A', hk.comp (isPLOn_continuousAffineMap A'.toContinuousAffineMap _) ?_, ?_⟩
  · rintro ⟨b, v⟩ ⟨⟨q, rfl⟩, _⟩
    exact ⟨⟨f q, (hL q).symm⟩, trivial⟩
  · intro q v
    change k (L (j q), v) = (e.homeomorph (f q, v)).2
    rw [hL, heq]

/-- The actual parameter pullback preserves the joint PL subgroup whenever the
parameter map is induced on the two images by this linear map. -/
theorem pullback_mem_plSubgroup {i : P → A} {j : Q → B} {f : C(Q, P)}
    (L : B →L[ℝ] A) (hL : ∀ q, L (j q) = i (f q)) {e : TopologicalHomeomorphismFamily P F}
    (he : e ∈ plSubgroup i) : pullback f e ∈ plSubgroup j := by
  refine ⟨he.1.pullback L hL, ?_⟩
  rw [← pullback_inv]
  exact he.2.pullback L hL

end Smoothability.TopologicalHomeomorphismFamily
